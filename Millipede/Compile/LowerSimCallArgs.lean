module

public import Millipede.Compile.LowerSimAbi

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

/-! ## What argument words represent -/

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

/-- An argument's words are as many as its class takes. -/
private theorem argHolds_length {env : ArgWordsEnv} {cls : ParamClass} {ty : Ty} {val : Val}
    (h : ArgHolds env.width env.homeOf env.cCall cls ty val env.words) :
    env.words.length = cls.wordCount := by
  cases cls with
  | none => exact congrArg List.length h.2
  | word size =>
    obtain ⟨_, wv⟩ := argHolds_word_view h
    rw [wv.wordsEq]
    rfl
  | wide =>
    obtain ⟨_, wv⟩ := argHolds_wide_view h
    rw [wv.wordsEq]
    rfl
  | ref =>
    cases ty <;> cases val <;> try exact h.elim
    obtain ⟨home, hProps⟩ := h
    have hw : env.words = [home.addr % 2 ^ env.width.bits] := by grind
    rw [hw]
    rfl
  | slice =>
    cases ty <;> cases val <;> try exact h.elim
    rename_i ex elem array start len
    obtain ⟨home, count, hProps⟩ := h
    have hw :
      env.words = [(home.addr + start * elem.size env.width) % 2 ^ env.width.bits, len] := by grind
    rw [hw]
    rfl

/-- A call's arguments' words take as many words as their classes. -/
private theorem argsHold_length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {ws : List Nat},
      ArgsHold width homeOf cCall classes tys vals ws → ws.length = (classes.map (·.wordCount)).sum
  | [], [], [], _, h => by
    cases h
    rfl
  | c :: _, _ :: _, _ :: _, ws, ⟨here, rest⟩ => by
    have hHere := argHolds_length (env := ⟨width, homeOf, cCall, ws.take c.wordCount⟩) here
    have hRest := argsHold_length rest
    simp at hHere hRest ⊢
    omega
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h =>
    by simp [ArgsHold] at h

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

/-! ## Lowering one argument and all arguments -/

/-- Context and lowering result for a single call argument atom. This is data. -/
private structure ArgStep where
  /-- target machine width -/
  width : Width
  /-- state invariant context before lowering the argument -/
  invCtx : InvStateCtx width
  /-- argument atom -/
  atom : Atom
  /-- checked type of the argument -/
  ty : Ty
  /-- evaluated Core value of the argument -/
  val : Val
  /-- C calling convention flag -/
  cCall : Bool
  /-- parameter class -/
  cls : ParamClass
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- lowered operands -/
  ops : List Flat.Operand
  /-- allocator after lowering -/
  after : Alloc

/-- Pre-state for lowering one call argument, relating Core and Flat states and giving the atom's
checked type and evaluated value. Proof-only evidence. -/
private structure ArgStart (l : ArgStep) : Prop where
  /-- the states are related -/
  inv : Inv l.invCtx.run l.invCtx.scope l.invCtx.alloc l.invCtx.state l.invCtx.flatState
  /-- the checker's context describes the scope -/
  agrees : ∃ checkCtx, Agrees l.invCtx.scope checkCtx ∧ Check.atomTy checkCtx l.atom = .ok l.ty
  /-- the atom's value -/
  value : l.atom.eval l.width l.invCtx.state.cells = some l.val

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

/-- State and proof invariants after `atomSrc` found a source for a `.word`-classified argument.
This is a mix of data and proof-only evidence. -/
private structure WordSrc where
  /-- enclosing argument lowering step -/
  step : ArgStep
  /-- byte size of the `.word` parameter -/
  size : Nat
  /-- lowered `atomSrc` code -/
  srcCode : Flat.Stmt
  /-- source returned by `atomSrc` -/
  src : Src
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- Flat state after `atomSrc` -/
  fstMid : Flat.State step.width.bits
  /-- argument start invariants hold -/
  start : ArgStart step
  /-- parameter classification as `.word size` -/
  clsWord : ParamClassWord step.width step.ty (.word size) size
  /-- `atomSrc` succeeded with `fstMid` -/
  found :
    AtomFound step.invCtx.run step.invCtx.scope step.invCtx.alloc mid srcCode step.invCtx.flatState
      fstMid step.ty step.val src
  /-- `atomSrc` grew the allocator slots -/
  growsSlots : step.invCtx.alloc.nextSlot ≤ mid.nextSlot

/-- A singleton operand list `[op]` satisfies the slot-bound obligation whenever `op` does. -/
private theorem below_singleton {a : Alloc} {op : Flat.Operand} {ops : List Flat.Operand}
    (hOps : [op] = ops) (h : ∀ n, op = .slot n → n < a.nextSlot) :
    ∀ op' ∈ ops, ∀ n, op' = .slot n → n < a.nextSlot := by
  intro op' hMem n hSlot
  rw [← hOps, List.mem_singleton] at hMem
  rw [hMem] at hSlot
  exact h n hSlot

/-- Advancing `nextSlot` by one grows the allocator. -/
private theorem Alloc.Grows.succSlot (a : Alloc) : a.Grows { a with nextSlot := a.nextSlot + 1 } :=
  ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

/-- A width of 64 bits is `.w64`. -/
private theorem width_eq_w64 {w : Width} (h : w.bits = 64) : w = .w64 := by
  cases w
  subst h
  rfl

/-- The operand `atomOperand` gives a word-held atom holds the atom's word after its code, which
changes only temporaries, and a slot it names was allocated. -/
private theorem atomOperand_holds {l : ArgStep} {op : Flat.Operand} (start : ArgStart l)
    (isWord : Ty.isWord l.width l.ty = true)
    (lowered : atomOperand l.invCtx.scope l.atom l.invCtx.alloc = .ok ((l.code, op), l.after)) :
    FreshPhase l.invCtx.run.flat l.invCtx.alloc l.after l.code l.invCtx.flatState fun fst' =>
      (∀ n, op = .slot n → n < l.after.nextSlot) ∧
        ∃ w,
          wordOf l.width (homeIn l.invCtx.run l.invCtx.scope) l.ty l.val = some w ∧
            op.eval fst'.frame = BitVec.ofNat l.width.bits w := by
  unfold atomOperand at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain ⟨_, agrees, typed⟩ := start.agrees
  obtain rfl : ty' = l.ty :=
    atomSrc_typed agrees ⟨l.atom, l.ty, l.invCtx.alloc, mid, srcCode, src, ty'⟩ typed hBind.1
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have grows := simGrows_atomSrc hBind.1
  cases src with
  | word
    op' =>
    obtain ⟨⟨hCode, hOp⟩, hAfter⟩ := by simpa only [Prod.mk.injEq] using M.pure_ok.1 hBind.2
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env := ⟨homeIn l.invCtx.run l.invCtx.scope, fst₁, l.ty, l.val⟩) (op := op')
        found.holds
    refine
      ⟨fst₁, by
        rw [← hCode]
        exact found.reach, found.fresh, by simpa [← hAfter] using grows, fun n h => by
        simpa [← hAfter] using found.below n (by simp [hOp.trans h, srcSlots]),
        ⟨w, sv.wordVal, by simpa [← hOp] using sv.opWord⟩⟩
  | mem t o =>
    obtain ⟨_, a₁, h1⟩ := simBind_ok hBind.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨load, a₂, h2⟩ := simBind_ok h1.2
    obtain ⟨⟨hCode, hOp⟩, hAfter⟩ := by simpa only [Prod.mk.injEq] using M.pure_ok.1 h2.2
    let mid1 : Alloc := { mid with nextSlot := mid.nextSlot + 1 }
    have grows₂ :=
      grows_copy l.invCtx.scope.width l.ty (.mem t o) (.slot mid.nextSlot) _ load a₂ h2.1
    obtain ⟨fst₂, cOut⟩ :=
      copy_stored_flat_view
        ⟨l.invCtx.run.flat, homeIn l.invCtx.run l.invCtx.scope, mid1, a₂, l.ty, l.val, .mem t o,
          .slot mid.nextSlot, load, fst₁⟩
        (pre := mid1)
        { grows := Nat.le_refl _, holds := found.holds,
          srcBelow := fun n h => Nat.lt_succ_of_lt (found.below n h),
          destBelow := by simp [destReads], fits := by simpa [destFits] using isWord, room := nofun,
          pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun }
        (by simpa [start.inv.scopeWidth] using h2.1) (by simp)
    obtain ⟨w, fresh, hHolds⟩ := cOut.stored
    obtain ⟨w', sv⟩ :=
      srcAt_word_view (env := ⟨homeIn l.invCtx.run l.invCtx.scope, fst₂, l.ty, l.val⟩) (op :=
        .slot mid.nextSlot) hHolds
    have gMid : l.invCtx.alloc.Grows l.after := by
      rw [← hAfter]
      exact grows.trans ((Alloc.Grows.succSlot mid).trans grows₂)
    refine
      ⟨fst₂, by
        rw [← hCode]
        exact found.reach.seq cOut.reach,
        found.fresh.trans
          ((OnlyFresh.set grows.slots w).trans
            (fresh.mono (Nat.le_trans grows.slots (Nat.le_succ _)))),
        gMid, fun n h => by
        simpa [← hAfter, Flat.Operand.slot.inj (hOp.trans h)] using
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grows₂.slots,
        ⟨w', sv.wordVal, by simpa [← hOp] using sv.opWord⟩⟩
  | none
  | pair _
  | wide _ _ => cases hBind.2

/-- `atomSrc` finds an atom in memory at offset `0`. -/
private theorem atomSrc_mem_zero {l : ArgStep} {after : Alloc} {code : Flat.Stmt} {slot off : Nat}
    (h : atomSrc l.invCtx.scope l.atom l.invCtx.alloc = .ok ((code, .mem slot off, l.ty), after)) :
    off = 0 := by
  cases ha : l.atom with
  | unit => simp [ha, atomSrc, M.pure_ok] at h
  | lit s n =>
    simp only [ha, atomSrc] at h
    split at h <;> simp [M.pure_ok] at h
  | var idx =>
    simp only [ha, atomSrc, varSrc] at h
    cases hv : l.invCtx.scope.vars[idx]? <;> simp only [hv, M.refuse_ok] at h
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
      exact (Src.mem.inj (Prod.mk.inj (Prod.mk.inj hPair).2).1).2.symm

/-- An argument of type `Unit` evaluates to `()`. -/
private theorem ArgStart.unit {l : ArgStep} (start : ArgStart l) (isUnit : l.ty = .unit) :
    l.val = .unit := by
  obtain ⟨checkCtx, agrees, typed⟩ := start.agrees
  have value := start.value
  cases hAtom : l.atom with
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
    cases hv : l.invCtx.scope.vars[idx]? <;> cases hc : checkCtx.vars[idx]? <;>
      simp only [hv, hc, reduceCtorEq, List.getElem?_map, Option.map_none, Option.map_some,
        Option.some.injEq] at typed same
    rename_i var _
    have hHolds := start.inv.cells.2 idx _ l.val (cellsOf_var hv) value
    have hvar : var.ty = .unit := (same.symm.trans (Except.ok.inj typed)).trans isUnit
    have hCellTy : (varCell l.width l.invCtx.run.dataAddr var).ty = .unit := by
      cases hh : var.home <;> simp [varCell, hh, hvar, Lower.Ty.isWide]
    unfold Holds at hHolds
    split at hHolds
    · exact hHolds.2
    · obtain ⟨_, w, hW⟩ := hHolds
      have hw := hW.1
      cases hVal : l.val <;> simp only [hVal, hCellTy, wordOf, reduceCtorEq] at hw
    · rw [hCellTy] at hHolds
      split at hHolds
      · contradiction
      · contradiction
      · cases hHolds
    · obtain ⟨_, enc, -⟩ := hHolds
      cases hVal : l.val <;> simp only [hVal, Ty.encodeIn, hCellTy, reduceCtorEq] at enc
      rfl

/-- Decoded word-held scalar argument context and proof facts for `argWords_word_scalar`. This
is a mix of data and proof-only evidence. -/
private structure WordScalar where
  /-- base word-source bundle -/
  ws : WordSrc
  /-- scalar kind -/
  scalar : Scalar
  /-- numeric scalar value -/
  num : Nat
  /-- operand holding the scalar -/
  op : Flat.Operand
  /-- source is `.word op` -/
  srcEq : ws.src = .word op
  /-- type is `.scalar scalar` -/
  tyEq : ws.step.ty = .scalar scalar
  /-- value is `.scalar scalar num` -/
  valEq : ws.step.val = .scalar scalar num
  /-- scalar fits in one word -/
  small : scalar.bytes ws.step.width ≤ ws.step.width.bytes
  /-- `num` fits in `scalar` -/
  numLt : num < scalar.size ws.step.width
  /-- `op` holds `scalar.word width num` -/
  opWord : op.eval ws.fstMid.frame = BitVec.ofNat ws.step.width.bits (scalar.word ws.step.width num)

/-- Completes a 64-bit word-held `i32`/`u32` scalar argument passed to a C callee via `sext32`. -/
private theorem argWords_word_scalar_sext (p : WordScalar)
    (h64 : p.ws.step.width.bits = 64 ∧ p.ws.step.cCall = true)
    (w32 : p.scalar = .i32 ∨ p.scalar = .u32)
    (rest :
      (do
            let t ← freshSlot
            pure (Flat.Stmt.seq p.ws.srcCode (sext32 t p.op), [Flat.Operand.slot t]))
          p.ws.mid =
        .ok ((p.ws.step.code, p.ws.step.ops), p.ws.step.after)) :
    ∃ fst',
      ArgsWordsOut p.ws.step.invCtx.run p.ws.step.invCtx.alloc p.ws.step.after p.ws.step.code
        p.ws.step.ops p.ws.step.invCtx.flatState fst'
        (ArgHolds p.ws.step.width (homeIn p.ws.step.invCtx.run p.ws.step.invCtx.scope)
          p.ws.step.cCall (.word p.ws.size) p.ws.step.ty p.ws.step.val) := by
  obtain ⟨bits, hCCall⟩ := h64
  obtain ⟨_, a₁, hBind⟩ := simBind_ok rest
  obtain ⟨hT, hA₁⟩ := freshSlot_ok.1 hBind.1
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have sBytes : p.scalar.bytes p.ws.step.width = 4 := by
    rcases w32 with h | h <;> simp [h, Scalar.bytes]
  have hSize : p.ws.size = 4 := by
    simpa [p.tyEq, Ty.size, Ty.shape, sBytes] using p.ws.clsWord.sizeEq.symm
  have nLt : p.num < 2 ^ 32 := by rcases w32 with h | h <;> simpa [h, Scalar.size] using p.numLt
  have hOpMod :
    (p.op.eval p.ws.fstMid.frame).toNat % 2 ^ 32 = Layout.bytesToNat (Memory.natBytes p.num 4) := by
    rw [p.opWord, BitVec.toNat_ofNat, bits, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact word_mod32 bits w32 nLt
  obtain ⟨fst₂, out₂⟩ :=
    FreshPhase.of_sext32 (ctx := p.ws.step.invCtx.run.flat) (a := p.ws.mid) (b := p.ws.mid) (fst :=
      p.ws.fstMid) (dst := p.ws.mid.nextSlot) (op := p.op) bits (Nat.le_refl _) (Alloc.Grows.refl _)
  refine
    ⟨fst₂, by
      rw [← hCode, hT]
      exact p.ws.found.reach.seq out₂.reaches,
      p.ws.found.fresh.trans (out₂.fresh.mono p.ws.growsSlots),
      below_singleton hOps fun k hSlot => by
        cases hSlot
        rw [← hAfter, hA₁, hT]
        exact Nat.lt_succ_self _,
      ?_⟩
  rw [p.tyEq, p.valEq, hCCall, hSize, ← hOps]
  refine ⟨Memory.natBytes p.num 4, by simp [Ty.encode, p.numLt, sBytes], rfl, ?_⟩
  have hW64 : p.ws.step.width = .w64 := by
    cases h : p.ws.step.width
    simp [h] at bits
    subst bits
    rfl
  simp only [List.map_cons, List.map_nil, Operand.eval_slot, hT, out₂.post, hOpMod, and_true,
    Ty.scalar.injEq, w32, hW64, show Width.w64.bits = 64 from rfl, ↓reduceIte]

/-- Completes a 64-bit word-held `i32` scalar argument passed to a Millipede callee via masking. -/
private theorem argWords_word_scalar_i32 (p : WordScalar)
    (h64 : p.ws.step.width.bits = 64 ∧ p.ws.step.cCall = false) (hI32 : p.scalar = .i32)
    (rest :
      (do
            let t ← freshSlot
            pure
                (Flat.Stmt.seq p.ws.srcCode (.bin t .band p.op (.imm u32Mask)),
                  [Flat.Operand.slot t]))
          p.ws.mid =
        .ok ((p.ws.step.code, p.ws.step.ops), p.ws.step.after)) :
    ∃ fst',
      ArgsWordsOut p.ws.step.invCtx.run p.ws.step.invCtx.alloc p.ws.step.after p.ws.step.code
        p.ws.step.ops p.ws.step.invCtx.flatState fst'
        (ArgHolds p.ws.step.width (homeIn p.ws.step.invCtx.run p.ws.step.invCtx.scope)
          p.ws.step.cCall (.word p.ws.size) p.ws.step.ty p.ws.step.val) := by
  obtain ⟨bits, hCCallF⟩ := h64
  obtain ⟨_, a₁, hBind⟩ := simBind_ok rest
  obtain ⟨hT, hA₁⟩ := freshSlot_ok.1 hBind.1
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have nLt : p.num < 2 ^ 32 := by simpa [hI32, Scalar.size] using p.numLt
  let fst₂ : Flat.State p.ws.step.width.bits :=
    { p.ws.fstMid with
      frame :=
        p.ws.fstMid.frame.set p.ws.mid.nextSlot
          (Flat.BinOp.eval .band (p.op.eval p.ws.fstMid.frame)
            (BitVec.ofNat p.ws.step.width.bits u32Mask)) }
  refine
    ⟨fst₂, by
      rw [← hCode, hT]
      exact p.ws.found.reach.seq (Reaches.bin p.ws.fstMid p.ws.mid.nextSlot .band p.op _),
      p.ws.found.fresh.trans (OnlyFresh.set p.ws.growsSlots _),
      below_singleton hOps fun k hSlot => by
        cases hSlot
        rw [← hAfter, hA₁, hT]
        exact Nat.lt_succ_self _,
      ?_⟩
  rw [p.tyEq, p.valEq, hCCallF, hI32, ← hOps]
  refine
    ⟨Memory.natBytes p.num 4, by
      have hNum : p.num < Scalar.i32.size p.ws.step.width := by simpa [hI32] using p.numLt
      simp [Ty.encode, hNum, Scalar.bytes], by
      simpa [p.tyEq, hI32, Ty.size, Ty.shape, Scalar.bytes] using p.ws.clsWord.sizeEq, ?_⟩
  simp only [fst₂, List.map_cons, List.map_nil, Operand.eval_slot, Frame.set_slots, ↓reduceIte,
    Flat.BinOp.eval, p.opWord, List.cons.injEq, and_true, Layout.bytesToNat_natBytes,
    BitVec.toNat_and, BitVec.toNat_ofNat, bits, u32Mask, hT, hI32]
  rw [Nat.mod_eq_of_lt (a := 2 ^ 32 - 1) (by decide), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), word_mod32 bits (.inl rfl) nLt]
  simp [show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt]

/-- Completes a word-held scalar argument passed unchanged without sign extension or masking. -/
private theorem argWords_word_scalar_keep (p : WordScalar)
    (pureOk :
      (pure (p.ws.srcCode, [p.op]) : M _) p.ws.mid =
        .ok ((p.ws.step.code, p.ws.step.ops), p.ws.step.after))
    (wordEq :
      (p.op.eval p.ws.fstMid.frame).toNat =
        Layout.bytesToNat (Memory.natBytes p.num (p.scalar.bytes p.ws.step.width)))
    (noSext :
      ¬(p.ws.step.width.bits = 64 ∧ p.ws.step.cCall = true ∧ (p.scalar = .i32 ∨ p.scalar = .u32))) :
    ∃ fst',
      ArgsWordsOut p.ws.step.invCtx.run p.ws.step.invCtx.alloc p.ws.step.after p.ws.step.code
        p.ws.step.ops p.ws.step.invCtx.flatState fst'
        (ArgHolds p.ws.step.width (homeIn p.ws.step.invCtx.run p.ws.step.invCtx.scope)
          p.ws.step.cCall (.word p.ws.size) p.ws.step.ty p.ws.step.val) := by
  obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by simpa only [M.pure_ok, Prod.mk.injEq] using pureOk
  refine
    ⟨p.ws.fstMid, by simpa [← hCode] using p.ws.found.reach, p.ws.found.fresh,
      below_singleton hOps fun k hSlot => by
        rw [← hAfter]
        exact p.ws.found.below k (by simp [p.srcEq, hSlot, srcSlots]),
      ?_⟩
  rw [p.tyEq, p.valEq, ← hOps]
  refine
    ⟨Memory.natBytes p.num (p.scalar.bytes p.ws.step.width), by simp [Ty.encode, p.numLt], by
      simpa [p.tyEq, Ty.size, Ty.shape] using p.ws.clsWord.sizeEq, ?_⟩
  simp only [List.map_cons, List.map_nil, wordEq, List.cons.injEq, and_true]
  split
  · next hc => exact absurd ⟨hc.1, hc.2.1, by simpa using hc.2.2⟩ noSext
  · rfl

/-- Completes a word-held scalar argument on both 32-bit and 64-bit targets. -/
private theorem argWords_word_scalar (p : WordScalar)
    (rest :
      (if p.ws.step.invCtx.scope.width.bits = 64 then
            if p.ws.step.cCall && isWord32 (.scalar p.scalar) then do
              let t ← freshSlot
              pure (Flat.Stmt.seq p.ws.srcCode (sext32 t p.op), [Flat.Operand.slot t])
            else
              if Ty.scalar p.scalar = Ty.scalar .i32 then do
                let t ← freshSlot
                pure
                    (Flat.Stmt.seq p.ws.srcCode (.bin t .band p.op (.imm u32Mask)),
                      [Flat.Operand.slot t])
              else pure (p.ws.srcCode, [p.op])
          else pure (p.ws.srcCode, [p.op]))
          p.ws.mid =
        .ok ((p.ws.step.code, p.ws.step.ops), p.ws.step.after)) :
    ∃ fst',
      ArgsWordsOut p.ws.step.invCtx.run p.ws.step.invCtx.alloc p.ws.step.after p.ws.step.code
        p.ws.step.ops p.ws.step.invCtx.flatState fst'
        (ArgHolds p.ws.step.width (homeIn p.ws.step.invCtx.run p.ws.step.invCtx.scope)
          p.ws.step.cCall (.word p.ws.size) p.ws.step.ty p.ws.step.val) := by
  have hNumLtBytes : p.num < 256 ^ p.scalar.bytes p.ws.step.width :=
    Nat.lt_of_lt_of_le p.numLt (Layout.scalar_size_le p.ws.step.width p.scalar)
  rcases p.ws.step.width.valid with bits | bits
  · have not64 : p.ws.step.invCtx.scope.width.bits ≠ 64 := by
      rw [p.ws.start.inv.scopeWidth, bits]
      omega
    have nLtW : p.num < 2 ^ p.ws.step.width.bits := by
      have small := p.small
      have numLt := p.numLt
      rw [show p.ws.step.width.bytes = 4 by simp [Width.bytes, bits]] at small
      rw [bits]
      cases hS : p.scalar <;> simp [hS, Scalar.size, Scalar.bytes, bits] at small numLt ⊢ <;> omega
    have sw : p.scalar.word p.ws.step.width p.num = p.num := by
      cases p.scalar <;> simp [Scalar.word, bits]
    exact
      argWords_word_scalar_keep p (by simpa only [not64, ↓reduceIte] using rest)
        (by
          simp [p.opWord, sw, Nat.mod_eq_of_lt nLtW, Layout.bytesToNat_natBytes,
            Nat.mod_eq_of_lt hNumLtBytes])
        (by omega)
  · by_cases wc : p.ws.step.cCall = true ∧ (p.scalar = .i32 ∨ p.scalar = .u32)
    · have isW : isWord32 (.scalar p.scalar) = true := isWord32_iff.2 (wc.2.imp (by simp) (by simp))
      simp only [p.ws.start.inv.scopeWidth, bits, wc.1, isW, Bool.and_self, ↓reduceIte] at rest
      exact argWords_word_scalar_sext p ⟨bits, wc.1⟩ wc.2 rest
    · have condF : (p.ws.step.cCall && isWord32 (.scalar p.scalar)) = false :=
        isWord32_and_false (by simpa [Ty.scalar.injEq] using wc)
      by_cases i32 : p.scalar = .i32
      · have hCCallF : p.ws.step.cCall = false := by
          cases hcc : p.ws.step.cCall
          · rfl
          · exact absurd ⟨hcc, .inl i32⟩ wc
        simp only [p.ws.start.inv.scopeWidth, bits, hCCallF, i32, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at rest
        exact argWords_word_scalar_i32 p ⟨bits, hCCallF⟩ i32 rest
      · have nLt64 : p.num < 2 ^ 64 := Nat.lt_of_lt_of_le p.numLt (Scalar.size_le_64 bits p.scalar)
        exact
          argWords_word_scalar_keep p
            (by
              simpa only [p.ws.start.inv.scopeWidth, bits, condF, Bool.false_eq_true,
                show ¬(Ty.scalar p.scalar = .scalar .i32) by simpa using i32, ↓reduceIte] using
                rest)
            (by
              simp [p.opWord, bits, Scalar.word_of_ne p.ws.step.width i32, Nat.mod_eq_of_lt nLt64,
                Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hNumLtBytes])
            (fun h => wc h.2)

/-- Executes `bytesToWord` on a memory-backed `.word` argument as a `FreshPhaseRun`. -/
private theorem argWords_word_mem_read {ws : WordSrc} {slot : Nat} {readStmt : Flat.Stmt}
    {a₂ : Alloc} (hSrc : ws.src = .mem slot 0)
    (readOk :
      bytesToWord ws.step.invCtx.scope.width.bytes ws.size slot 0 ws.mid.nextSlot
          { ws.mid with nextSlot := ws.mid.nextSlot + 1 } =
        .ok (readStmt, a₂)) :
    ∃ fst₂ bytes,
      ws.step.ty.encode ws.step.width ws.step.val = some bytes ∧
        FreshPhaseRun ws.step.invCtx.run.flat ws.mid a₂ readStmt
          (fun fst₂ =>
            ws.mid.nextSlot < a₂.nextSlot ∧
              fst₂.frame.slots ws.mid.nextSlot =
                BitVec.ofNat ws.step.width.bits (Layout.bytesToNat bytes))
          ws.fstMid fst₂ := by
  have hHolds := ws.found.holds
  rw [hSrc] at hHolds
  obtain ⟨bytes, mv⟩ :=
    srcAt_mem_view (env :=
      ⟨homeIn ws.step.invCtx.run ws.step.invCtx.scope, ws.fstMid, ws.step.ty, ws.step.val⟩) (slot :=
      slot) (off := 0) hHolds
  have encIn := mv.encoded
  have len : bytes.length = ws.size := by
    rw [← ws.clsWord.sizeEq]
    exact Ty.encodeIn_length ws.step.width _ _ _ bytes encIn
  have enc : ws.step.ty.encode ws.step.width ws.step.val = some bytes := by
    rwa [Ty.encodeIn_eq ws.step.width _ _ ws.clsWord.noRef] at encIn
  have fits := mv.fits
  have readable := mv.readable
  have readM := mv.readMem
  simp only [len, Nat.add_zero] at fits readable readM
  have tBelow : slot < ws.mid.nextSlot := ws.found.below slot (by simp [hSrc, srcSlots])
  have wb := width_bytes_eq ws.step.width
  obtain ⟨fst₂, rRead⟩ :=
    FreshPhase.of_bytesToWord (ctx := ws.step.invCtx.run.flat) (stF := ws.fstMid)
      (by simpa [ws.start.inv.scopeWidth, wb] using readOk)
      { bits := ws.step.width.valid, srcBelow := Nat.lt_succ_of_lt tBelow,
        dstBelow := Nat.lt_succ_self ws.mid.nextSlot, apart := by omega, small := ws.clsWord.small,
        fits := by
          rcases Nat.eq_zero_or_pos ws.size with zero | pos
          · have hLt := (ws.fstMid.frame.slots slot).isLt
            omega
          · have hFit := fits pos
            omega
        readable }
  have hNext : ws.mid.nextSlot < a₂.nextSlot := by
    have := rRead.post.1
    omega
  refine
    ⟨fst₂, bytes, enc, rRead.reaches, rRead.fresh, rRead.grows, hNext, by
      simpa only [Nat.add_zero, readM] using rRead.post.2⟩

/-- Completes a memory-backed `.word size` argument loaded via `bytesToWord`, with optional
64-bit C-call sign extension. -/
private theorem argWords_word_mem {ws : WordSrc} {slot : Nat} (hSrc : ws.src = .mem slot 0)
    (rest :
      (do
            let t ← freshSlot
            let read ← bytesToWord ws.step.invCtx.scope.width.bytes ws.size slot 0 t
            if ws.step.invCtx.scope.width.bits = 64 && ws.step.cCall && isWord32 ws.step.ty then
              pure
                  (Flat.Stmt.seq ws.srcCode (Flat.Stmt.seq read (sext32 t (.slot t))),
                    [Flat.Operand.slot t])
            else
              pure (Flat.Stmt.seq ws.srcCode read, [Flat.Operand.slot t]))
          ws.mid =
        .ok ((ws.step.code, ws.step.ops), ws.step.after)) :
    ∃ fst',
      ArgsWordsOut ws.step.invCtx.run ws.step.invCtx.alloc ws.step.after ws.step.code ws.step.ops
        ws.step.invCtx.flatState fst'
        (ArgHolds ws.step.width (homeIn ws.step.invCtx.run ws.step.invCtx.scope) ws.step.cCall
          (.word ws.size) ws.step.ty ws.step.val) := by
  obtain ⟨_, a₁, h1⟩ := simBind_ok rest
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨readStmt, a₂, h2⟩ := simBind_ok h1.2
  obtain ⟨fst₂, bytes, hRead⟩ := argWords_word_mem_read hSrc h2.1
  have ro := hRead.2
  have roLen : bytes.length = ws.size :=
    (Layout.roundTrip ws.step.width _ _ _ hRead.1).1.trans ws.clsWord.sizeEq
  by_cases wc :
    ws.step.width.bits = 64 ∧
      ws.step.cCall = true ∧ (ws.step.ty = .scalar .i32 ∨ ws.step.ty = .scalar .u32)
  · obtain ⟨bits, hCCall, w32⟩ := wc
    have isW : isWord32 ws.step.ty = true := isWord32_iff.2 w32
    obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
      simpa only [ws.start.inv.scopeWidth, bits, hCCall, isW, decide_true, Bool.and_self,
        ↓reduceIte, M.pure_ok, Prod.mk.injEq] using h2.2
    have hSize : ws.size = 4 := by
      rcases w32 with h | h <;>
        simpa [h, Ty.size, Ty.shape, Scalar.bytes, bits] using ws.clsWord.sizeEq.symm
    have lt32 : Layout.bytesToNat bytes < 2 ^ 32 := by
      simpa [roLen, hSize, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt bytes
    obtain ⟨fst₃, out₃⟩ :=
      FreshPhase.of_sext32 (ctx := ws.step.invCtx.run.flat) (a := ws.mid) (b := ws.mid) (fst :=
        fst₂) (dst := ws.mid.nextSlot) (op := .slot ws.mid.nextSlot) bits (Nat.le_refl _)
        (Alloc.Grows.refl _)
    have hW64 : ws.step.width = .w64 := width_eq_w64 bits
    refine
      ⟨fst₃, by simpa [← hCode] using ws.found.reach.seq (Reaches.seq ro.reaches out₃.reaches),
        ws.found.fresh.trans ((ro.fresh.trans out₃.fresh).mono ws.growsSlots),
        below_singleton hOps fun _ hSlot => by
          simpa [Flat.Operand.slot.inj hSlot, ← hAfter] using ro.post.1,
        ?_⟩
    rw [hCCall, hSize, ← hOps]
    refine ⟨bytes, hRead.1, by rw [roLen, hSize], ?_⟩
    simp [Operand.eval_slot, out₃.post, ro.post.2, w32, hW64, show Width.w64.bits = 64 from rfl,
      Nat.mod_eq_of_lt (show Layout.bytesToNat bytes < 2 ^ 64 by omega), Nat.mod_eq_of_lt lt32]
  · have condF :
      (ws.step.invCtx.scope.width.bits = 64 && ws.step.cCall && isWord32 ws.step.ty) = false := by
      rw [ws.start.inv.scopeWidth]
      by_cases b64 : ws.step.width.bits = 64
      · simpa [b64] using isWord32_and_false fun h => wc ⟨b64, h⟩
      · simp [b64]
    obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
      simpa only [condF, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] using h2.2
    have ltW : Layout.bytesToNat bytes < 2 ^ ws.step.width.bits := by
      have hlt := bytesToNat_lt bytes
      have wbBits := abi_width_bits ws.step.width
      have hSmall := ws.clsWord.small
      rw [roLen, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    refine
      ⟨fst₂, by simpa [← hCode] using ws.found.reach.seq ro.reaches,
        ws.found.fresh.trans (ro.fresh.mono ws.growsSlots),
        below_singleton hOps fun _ hSlot => by
          simpa [Flat.Operand.slot.inj hSlot, ← hAfter] using ro.post.1,
        ?_⟩
    rw [← hOps]
    refine ⟨bytes, hRead.1, roLen, ?_⟩
    simp [wc, ro.post.2, Nat.mod_eq_of_lt ltW]

/-- A `.word size` argument produces `ArgsWordsOut`. -/
private theorem argWords_word {l : ArgStep} {size : Nat} (start : ArgStart l)
    (clsWord : ParamClassWord l.width l.ty l.cls size)
    (lowered :
      argWords l.invCtx.scope l.cCall l.cls l.atom l.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.invCtx.run l.invCtx.alloc l.after l.code l.ops l.invCtx.flatState fst'
        (ArgHolds l.width (homeIn l.invCtx.run l.invCtx.scope) l.cCall l.cls l.ty l.val) := by
  rw [clsWord.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain ⟨_, agrees, typed⟩ := start.agrees
  have hTy : ty' = l.ty :=
    atomSrc_typed agrees ⟨l.atom, l.ty, l.invCtx.alloc, mid, srcCode, src, ty'⟩ typed hBind.1
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have grows := simGrows_atomSrc hBind.1
  let ws : WordSrc :=
    ⟨l, size, srcCode, src, mid, fst₁, start,
      ⟨rfl, clsWord.noRef, clsWord.sizeEq, clsWord.small, clsWord.byVal⟩, found, grows.slots⟩
  cases src with
  | word
    op =>
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env := ⟨homeIn l.invCtx.run l.invCtx.scope, fst₁, l.ty, l.val⟩) (op := op)
        found.holds
    have word := sv.wordVal
    cases hTyC : l.ty with
    | scalar s =>
      rw [hTyC] at word
      cases hValC : l.val with
      | scalar s' n =>
        have hAdmits := sv.admits
        rw [hTyC, hValC] at hAdmits
        simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAdmits
        obtain ⟨rfl, numLt⟩ := hAdmits
        have small : s.bytes l.width ≤ l.width.bytes := by
          have h1 := clsWord.sizeEq
          have h2 := clsWord.small
          simp [hTyC, Ty.size, Ty.shape] at h1
          omega
        have hwEq : s.word l.width n = w := by simpa [hValC, wordOf, small] using word
        have opWord := sv.opWord
        rw [← hwEq] at opWord
        simpa only [ws, hTyC, hValC] using
          argWords_word_scalar ⟨ws, s, n, op, rfl, hTyC, hValC, small, numLt, opWord⟩
            (by simpa only [ws, hTyC] using hBind.2)
      | _ =>
        rw [hValC] at word
        simp [wordOf] at word
    | ref _ _ =>
      have hByVal := clsWord.byVal
      simp [hTyC, Ty.isByRef] at hByVal
    | _ =>
      rw [hTyC] at word
      cases l.val <;> simp [wordOf] at word
  | mem t o =>
    have hZero : o = 0 := atomSrc_mem_zero (l := l) hBind.1
    subst hZero
    exact argWords_word_mem (ws := ws) rfl hBind.2
  | none
  | pair _
  | wide _ _ => cases hBind.2

/-- An argument typed as a wide scalar evaluates to a valid scalar value of that type. -/
private theorem argWords_wide_val {l : ArgStep} {s : Scalar} (start : ArgStart l)
    (wide : ParamClassWide l.width l.ty s) : ∃ n, l.val = .scalar s n ∧ n < s.size l.width := by
  have hTyEq := wide.tyEq
  cases hAtom : l.atom with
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
    cases hv : l.invCtx.scope.vars[idx]? <;> cases hc : checkCtx.vars[idx]? <;>
      simp only [hv, hc, List.getElem?_map, Option.map_none, Option.map_some,
        reduceCtorEq] at typed same
    rename_i var cvar
    have hvty : var.ty = .scalar s := (Option.some.inj same.symm).trans (Except.ok.inj typed)
    have hholds :=
      start.inv.cells.2 idx _ l.val (cellsOf_var hv) (by simpa [hAtom, Atom.eval] using start.value)
    cases hv_home : var.home with
    | none => simp [varCell, hv_home, hvty, Holds] at hholds
    | slot
      _ =>
      cases hVal : l.val <;>
        simp [varCell, hv_home, hvty, hVal, Lower.Ty.isWide, wide.wide, Holds, Ty.admits] at hholds
      obtain ⟨rfl, hLt, -⟩ := hholds
      exact ⟨_, rfl, hLt.2⟩
    | frame _ =>
      cases hVal : l.val with
      | scalar s' val =>
        simp [varCell, hv_home, hvty, hVal, Holds] at hholds
        obtain ⟨_, enc, -⟩ := hholds
        rw [Ty.encodeIn_eq l.width _ (.scalar s) rfl] at enc
        simp only [Ty.encode, Option.ite_none_right_eq_some] at enc
        obtain ⟨⟨rfl, nLt⟩, _⟩ := enc
        exact ⟨val, rfl, nLt⟩
      | _ =>
        simp [varCell, hv_home, hvty, hVal, Holds] at hholds
        obtain ⟨_, enc, -⟩ := hholds
        simp [Ty.encodeIn, Ty.encode] at enc

/-- A `.wide` argument produces `ArgsWordsOut` on 32-bit targets. -/
private theorem argWords_wide {l : ArgStep} {s : Scalar} (start : ArgStart l)
    (clsEq : l.cls = .wide) (wide : ParamClassWide l.width l.ty s)
    (lowered :
      argWords l.invCtx.scope l.cCall l.cls l.atom l.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.invCtx.run l.invCtx.alloc l.after l.code l.ops l.invCtx.flatState fst'
        (ArgHolds l.width (homeIn l.invCtx.run l.invCtx.scope) l.cCall l.cls l.ty l.val) := by
  cases l with
  | mk w invCtx atom ty val cCall cls code ops
    after =>
    dsimp only at start clsEq wide lowered ⊢
    rw [clsEq] at lowered ⊢
    unfold argWords at lowered
    obtain ⟨wideRes, mid, hBind⟩ := simBind_ok lowered
    obtain ⟨c, lo, hi⟩ := wideRes
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    obtain ⟨n, hvEq, nLt⟩ := argWords_wide_val start wide
    dsimp only at hvEq nLt
    obtain ⟨hw32, hs64⟩ := abi_width_w32_of_wide wide.wide
    subst hw32
    have nLt64 : n < 2 ^ 64 := by rcases hs64 with rfl | rfl <;> simpa [Scalar.size] using nLt
    have valEq : atom.eval .w32 invCtx.state.cells = some (.scalar s n) := by
      rw [← hvEq]
      exact start.value
    obtain ⟨(fst₁ : Flat.State Width.w32.bits), wOut⟩ :=
      atomWide_word_out (query := ⟨invCtx, mid, atom, c, lo, hi, s, n⟩) start.inv hBind.1 valEq
        wide.wide
    have below := atomWide_below start.inv valEq hBind.1
    refine
      ⟨fst₁, by
        rw [← hCode]
        exact wOut.reach, wOut.fresh, ?_, ?_⟩
    · intro op hMem n' hSlot
      rw [← hOps] at hMem
      rw [← hAfter]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;> exact below _ (by simp [hSlot, operandSlots])
    · rw [wide.tyEq, hvEq, ← hOps]
      refine
        ⟨Memory.natBytes n 8, by simp [Ty.encode, wide.scalarBytes, nLt], by
          simp [Memory.natBytes_length], by decide, ?_⟩
      rw [natBytes_split64 n]
      simp only [List.take_left', List.drop_left', Memory.natBytes_length,
        Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, List.map_cons,
        List.map_nil, List.cons.injEq, and_true]
      have hLo : Flat.Operand.eval fst₁.frame lo = BitVec.ofNat Width.w32.bits (n % 2 ^ 32) :=
        wOut.lo
      have hHi : Flat.Operand.eval fst₁.frame hi = BitVec.ofNat Width.w32.bits (n / 2 ^ 32) :=
        wOut.hi
      have hLoNat : (lo.eval fst₁.frame).toNat = n % 2 ^ 32 := by
        rw [hLo, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      have hHiNat : (hi.eval fst₁.frame).toNat = n / 2 ^ 32 := by
        rw [hHi, BitVec.toNat_ofNat]
        exact
          Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show n < 2 ^ Width.w32.bits * 2 ^ 32 from nLt64))
      exact
        ⟨by rw [hLoNat, Nat.mod_mod], by
          rw [hHiNat, Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)]⟩

/-- A `.ref` argument produces `ArgsWordsOut`. -/
private theorem argWords_ref {l : ArgStep} {ex : Bool} {target : Ty} (start : ArgStart l)
    (clsRef : ParamClassRef l.ty l.cls ex target)
    (lowered :
      argWords l.invCtx.scope l.cCall l.cls l.atom l.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.invCtx.run l.invCtx.alloc l.after l.code l.ops l.invCtx.flatState fst'
        (ArgHolds l.width (homeIn l.invCtx.run l.invCtx.scope) l.cCall l.cls l.ty l.val) := by
  rw [clsRef.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨opPair, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨c, op⟩ := opPair
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  obtain ⟨fst₁, opOut⟩ :=
    atomOperand_holds (l :=
      { l with
        code := c, after := mid })
      ⟨start.inv, start.agrees, start.value⟩ (by simp [clsRef.tyEq, Ty.isWord]) hBind.1
  obtain ⟨w, word, opWord⟩ := opOut.post.2
  refine
    ⟨fst₁, by
      rw [← hCode]
      exact opOut.reaches, opOut.fresh, ?_, ?_⟩
  · intro op' hMem n hSlot
    rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    rw [← hAfter]
    exact opOut.post.1 n hSlot
  · rw [clsRef.tyEq] at word ⊢
    rw [← hOps]
    cases hVal : l.val with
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
private theorem argWords_slice {l : ArgStep} {ex : Bool} {elem : Ty} (start : ArgStart l)
    (clsSlice : ParamClassSlice l.ty l.cls ex elem)
    (lowered :
      argWords l.invCtx.scope l.cCall l.cls l.atom l.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.invCtx.run l.invCtx.alloc l.after l.code l.ops l.invCtx.flatState fst'
        (ArgHolds l.width (homeIn l.invCtx.run l.invCtx.scope) l.cCall l.cls l.ty l.val) := by
  rw [clsSlice.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain ⟨_, agrees, typed⟩ := start.agrees
  have hTy : ty' = l.ty :=
    atomSrc_typed agrees ⟨l.atom, l.ty, l.invCtx.alloc, mid, srcCode, src, ty'⟩ typed hBind.1
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  cases src with
  | pair f =>
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    have holds := found.holds
    rw [clsSlice.tyEq] at holds
    cases hVal : l.val with
    | slice array startIdx len =>
      rw [hVal] at holds
      simp only [SrcAt, Holds] at holds
      obtain ⟨home, count, hSlice⟩ := holds
      refine
        ⟨fst₁, by
          rw [← hCode]
          exact found.reach, found.fresh, ?_, ?_⟩
      · intro op hMem n hSlot
        rw [← hOps] at hMem
        rw [← hAfter]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> cases hSlot <;> exact found.below _ (by simp [srcSlots])
      · rw [clsSlice.tyEq, ← hOps]
        have hSmall : len < 2 ^ l.width.bits := by grind
        have hLo :
          fst₁.frame.slots f =
            BitVec.ofNat l.width.bits (home.addr + startIdx * elem.size l.width) := by
          grind
        have hHi : fst₁.frame.slots (f + 1) = BitVec.ofNat l.width.bits len := by grind
        exact
          ⟨home, count, by grind, by grind, by grind, by grind, hSmall, by
            simp [hLo, hHi, Nat.mod_eq_of_lt hSmall]⟩
    | _ =>
      rw [hVal] at holds
      simp only [SrcAt, Holds] at holds
  | none
  | word _
  | mem _ _
  | wide _ _ => simp at hBind

/-- The words `argWords` gives one argument show its value as `ArgHolds` says, after code that
changes only temporaries, and a slot they name was allocated. -/
private theorem argWords_holds {l : ArgStep} {i : Nat} (start : ArgStart l)
    (classOk : ParamClass.ofTy l.width i l.ty = .ok l.cls)
    (lowered :
      argWords l.invCtx.scope l.cCall l.cls l.atom l.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.invCtx.run l.invCtx.alloc l.after l.code l.ops l.invCtx.flatState fst'
        (ArgHolds l.width (homeIn l.invCtx.run l.invCtx.scope) l.cCall l.cls l.ty l.val) := by
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · rw [hCls] at lowered ⊢
    obtain ⟨hPair, _⟩ := M.pure_ok.1 lowered
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    refine
      ⟨l.invCtx.flatState, by
        rw [← hCode]
        exact Reaches.skip _, OnlyFresh.refl _ _, ?_, start.unit hUnit, by simp [← hOps]⟩
    intro op hMem
    rw [← hOps] at hMem
    cases hMem
  · exact argWords_word start clsWord lowered
  · exact argWords_wide start hCls clsWide lowered
  · exact argWords_ref start clsRef lowered
  · exact argWords_slice start clsSlice lowered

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

/-- Unpacks `Check.checkArgs` on a cons argument list. -/
private theorem checkArgs_cons {ctx : Check.Ctx} {t : Ty} {ts : List Ty} {a : Atom} {as : List Atom}
    (h : Check.checkArgs ctx (t :: ts) (a :: as) = .ok ()) :
    Check.atomTy ctx a = .ok t ∧ Check.checkArgs ctx ts as = .ok () := by
  simp only [Check.checkArgs, Check.expectAtom] at h
  obtain ⟨_, hExpect, rest⟩ := simExBind_ok h
  obtain ⟨t', typed, same⟩ := simExBind_ok hExpect
  obtain rfl : t' = t := by
    cases hb : (t' == t) <;>
      simp [hb, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at same
    exact beq_iff_eq.1 hb
  exact ⟨typed, rest⟩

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
    obtain ⟨hPair, rfl⟩ := M.pure_ok.1 lowered
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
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
    obtain ⟨headRes, a₁, hBind₁⟩ := simBind_ok lowered
    obtain ⟨c₁, ws⟩ := headRes
    obtain ⟨tailRes, a₂, hBind₂⟩ := simBind_ok hBind₁.2
    obtain ⟨c₂, wss⟩ := tailRes
    obtain ⟨hPair, rfl⟩ := M.pure_ok.1 hBind₂.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    obtain ⟨i, hCls⟩ := start.classes
    obtain ⟨ctx, agrees, checked⟩ := start.checked
    cases tys with
    | nil => simp [paramClasses] at hCls
    | cons t ts =>
      obtain ⟨_, _, pc⟩ := paramClasses_cons_view hCls
      obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
      obtain ⟨typed, checkedRest⟩ := checkArgs_cons checked
      have hVals := start.values
      simp only [List.mapM_cons, bind, pure] at hVals
      obtain ⟨v, hv, hVals⟩ := Option.bind_eq_some_iff.1 hVals
      obtain ⟨vs, hvs, hEq⟩ := Option.bind_eq_some_iff.1 hVals
      obtain rfl := Option.some.inj hEq
      obtain ⟨fst₁, out₁⟩ :=
        argWords_holds (l := ⟨width, ⟨run, scope, alloc, st, fst⟩, a, t, v, cCall, c, c₁, ws, a₁⟩)
          ⟨start.inv, ⟨ctx, agrees, typed⟩, hv⟩ pc.headOk hBind₁.1
      have grows₁ := grows_argWords scope cCall c a alloc (c₁, ws) a₁ hBind₁.1
      obtain ⟨fst₂, out₂⟩ :=
        argsWords_holds
          ⟨(out₁.fresh.inv start.inv).realloc (start.inv.allocated.grow grows₁),
            ⟨ctx, agrees, checkedRest⟩, ⟨_, pc.tailOk⟩, hvs⟩
          hBind₂.1
      have grows₂ := grows_argsWords scope cCall cs as a₁ (c₂, wss) a₂ hBind₂.1
      have len : ws.length = c.wordCount := by
        simpa using argHolds_length (env := ⟨width, homeIn run scope, cCall, _⟩) out₁.holds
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

/-- Query for splitting an encoded array around a slice run. This is data. -/
private structure EncodeRunQuery where
  /-- target machine width -/
  width : Width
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
private structure EncodeRunOut (q : EncodeRunQuery) (p : EncodeRunParts) : Prop where
  /-- the value is an aggregate of `p.elems` -/
  oldEq : q.old = .agg p.elems
  /-- `p.elems` has `q.count` elements -/
  elemsLen : p.elems.length = q.count
  /-- the slice elements encode to `p.bMid` -/
  encMid :
    Ty.encode q.width (.arr q.elem q.len) (.agg ((p.elems.drop q.start).take q.len)) = some p.bMid
  /-- the full bytes split into prefix, slice, and suffix -/
  bytesEq : q.bytes = p.bLeft ++ p.bMid ++ p.bRight
  /-- prefix byte length -/
  lenLeft : p.bLeft.length = q.start * q.elem.size q.width
  /-- slice byte length -/
  lenMid : p.bMid.length = q.len * q.elem.size q.width
  /-- replacing the slice elements replaces only `p.bMid` -/
  replace :
    ∀ new nb,
      new.length = q.len →
        Ty.encode q.width (.arr q.elem new.length) (.agg new) = some nb →
        Ty.encode q.width (.arr q.elem q.count)
            (.agg (p.elems.take q.start ++ new ++ p.elems.drop (q.start + q.len))) =
          some (p.bLeft ++ nb ++ p.bRight)

/-- Concatenating two encoded element lists yields the concatenation of their encodings. -/
private theorem encode_arr_append_of {width : Width} {elem : Ty} {xs ys : List Val}
    {bx by_ : List UInt8} (hx : Ty.encode width (.arr elem xs.length) (.agg xs) = some bx)
    (hy : Ty.encode width (.arr elem ys.length) (.agg ys) = some by_) :
    Ty.encode width (.arr elem (xs ++ ys).length) (.agg (xs ++ ys)) = some (bx ++ by_) := by
  simp only [Ty.encode, List.length_append, List.mapM_append, ↓reduceIte] at hx hy ⊢
  obtain ⟨vx, hvx, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨vy, hvy, rfl⟩ := Option.map_eq_some_iff.1 hy
  simp [hvx, hvy, List.flatten_append]

/-- An array's encoding splits into prefix, slice run, and suffix encodings, and replacing the
run's elements by as many others replaces the run's bytes. -/
private theorem Ty.encode_run {q : EncodeRunQuery}
    (enc : Ty.encode q.width (.arr q.elem q.count) q.old = some q.bytes)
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
  have split :
    elems =
      elems.take q.start ++ (elems.drop q.start).take q.len ++ elems.drop (q.start + q.len) := by
    have s := List.take_append_drop q.start elems
    rw [← List.take_append_drop q.len (elems.drop q.start), List.drop_drop, ←
      List.append_assoc] at s
    exact s.symm
  simp only [Ty.encode, hCount, ↓reduceIte] at enc
  obtain ⟨vs, hmap, hflat⟩ := Option.map_eq_some_iff.1 enc
  rw [split, List.mapM_append, List.mapM_append] at hmap
  cases hA : (elems.take q.start).mapM (Ty.encode q.width q.elem) <;> simp [hA] at hmap
  rename_i vsA
  cases hB : ((elems.drop q.start).take q.len).mapM (Ty.encode q.width q.elem) <;> simp [hB] at hmap
  rename_i vsB
  cases hC : (elems.drop (q.start + q.len)).mapM (Ty.encode q.width q.elem) <;> simp [hC] at hmap
  rename_i vsC
  have eA :
    Ty.encode q.width (.arr q.elem (elems.take q.start).length) (.agg (elems.take q.start)) =
      some vsA.flatten := by
    simp [Ty.encode, hA]
  have eB :
    Ty.encode q.width (.arr q.elem ((elems.drop q.start).take q.len).length)
        (.agg ((elems.drop q.start).take q.len)) =
      some vsB.flatten := by
    simp [Ty.encode, hB]
  have eC :
    Ty.encode q.width (.arr q.elem (elems.drop (q.start + q.len)).length)
        (.agg (elems.drop (q.start + q.len))) =
      some vsC.flatten := by
    simp [Ty.encode, hC]
  have takeLen : (elems.take q.start).length = q.start := by
    simp
    omega
  have subLen : ((elems.drop q.start).take q.len).length = q.len := by
    simp
    omega
  have lenA := (Layout.roundTrip q.width _ _ _ eA).1
  have lenB := (Layout.roundTrip q.width _ _ _ eB).1
  simp only [takeLen, subLen, Ty.size, Ty.shape] at lenA lenB eB
  refine ⟨⟨elems, vsA.flatten, vsB.flatten, vsC.flatten⟩, hOld, hCount, eB, ?_, lenA, lenB, ?_⟩
  · rw [← hflat, ← hmap]
    simp [List.flatten_append, List.append_assoc]
  · intro new nb newLen encN
    have hRep := encode_arr_append_of (encode_arr_append_of eA encN) eC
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

/-- A resolved path and optional slice run inside a state invariant context. This is data. -/
private structure PathRun where
  /-- target machine width -/
  width : Width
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

/-- Memory-access and enclosing-cell properties of a path run. This is proof-only evidence. -/
private structure RunAccessOut (q : PathRun) : Prop where
  /-- the run ends within the target address space -/
  fits : q.addr + q.len ≤ 2 ^ q.width.bits
  /-- the run is readable in Flat memory -/
  readable : q.invCtx.flatState.mem.readable q.addr q.len = true
  /-- when writable, the run is writable in Flat memory and allowed by `run.mayWrite` -/
  writable :
    q.home.writable = true →
      q.invCtx.flatState.mem.writable q.addr q.len = true ∧
        ∀ a, q.addr ≤ a → a < q.addr + q.len → q.invCtx.run.mayWrite a
  /-- an enclosing cell in `cellsOf` contains the run -/
  inCell :
    ∃ cell cellSpan,
      SpanInCell q.invCtx.run q.invCtx.scope cell cellSpan ⟨q.addr, q.len, q.home.writable⟩

/-- A run of a place's bytes lies inside a cell, ends below `2 ^ bits` and is readable, and
writable where the run may write when the place may be written. -/
private theorem runAccess {q : PathRun}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (h : homeIn q.invCtx.run q.invCtx.scope q.path = some q.home)
    (hr : runIn q.width q.home.ty q.home.addr q.runRange = some (q.addr, q.len)) :
    RunAccessOut q := by
  obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell h
  have cell := (cellAt_index cellAndSel.1).2
  obtain ⟨lo₀, hi₀⟩ := selAddr_within q.width q.path.sel ty₀ base q.home.addr q.home.ty cellAndSel.2
  obtain ⟨lo₁, hi₁⟩ := runIn_within hr
  obtain ⟨fits, readable, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size q.width, q.home.writable⟩ rfl
  simp only at fits readable writable
  have within : q.addr - base + q.len ≤ ty₀.size q.width := by omega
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
      ⟨_, _, List.mem_of_getElem? cell, rfl, show base ≤ q.addr by omega,
        show q.addr + q.len ≤ base + ty₀.size q.width by omega⟩⟩

/-- Memory holds bytes read from a run of a place's bytes at its word-wrapped address, and they
may be accessed as the place may. -/
private theorem RunAccessOut.holds {q : PathRun} {bytes : List UInt8} {ex : Bool}
    (acc : RunAccessOut q) (read : q.invCtx.flatState.mem.readBytes q.addr q.len = bytes)
    (wr : (!ex || q.home.writable) = true) :
    holdsBytes q.invCtx.flatState.mem (q.addr % 2 ^ q.width.bits) bytes ex = true := by
  have hLen : q.len = bytes.length := by rw [← read, readBytes_length]
  rcases Nat.eq_zero_or_pos bytes.length with hZero | pos
  · have hNil := List.eq_nil_of_length_eq_zero hZero
    simp [hNil, holdsBytes, Memory.readBytes, Memory.readable, Memory.writable]
  have hFits := acc.fits
  rw [hLen] at hFits read
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [holdsBytes, read, beq_self_eq_true, Bool.true_and]
  cases hEx : ex
  · simpa [hLen] using acc.readable
  · simpa [hLen] using (acc.writable (by simpa [hEx] using wr)).1

/-- Single-parameter ABI step context shared by `paramView_holds`, `sliceTarget_view`, and
`writeBack_inv`. This is data. -/
private structure AbiParamStep where
  /-- target machine width -/
  width : Width
  /-- state invariant context -/
  invCtx : InvStateCtx width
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

/-- A reference argument passes its target value and satisfies `paramView`. -/
private theorem paramView_ref {q : AbiParamStep} {ex : Bool} {target : Ty}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (clsRef : ParamClassRef q.ty q.cls ex target)
    (h : ArgHolds q.width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView q.width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  rw [clsRef.clsEq, clsRef.tyEq] at h ⊢
  cases hVal : q.val with
  | ref path =>
    rw [hVal] at h
    obtain ⟨home, hh, hRest⟩ := h
    have hty : home.ty = target := hRest.1
    have w : (!ex || home.writable) = true := hRest.2.1
    rw [hRest.2.2]
    obtain ⟨old, bytes, pv⟩ := Inv.pathValue_view (ctx := q.invCtx) inv hh
    have fits := pv.fits
    have enc := pv.enc
    have read := pv.read
    simp only [hty] at fits enc read
    rw [Ty.encodeIn_eq q.width _ _ clsRef.noRef] at enc
    have blen := (Layout.roundTrip q.width _ _ _ enc).1
    have hr : runIn q.width home.ty home.addr none = some (home.addr, target.size q.width) := by
      simp [runIn, hty]
    have acc :=
      runAccess (q := ⟨q.width, q.invCtx, path, home, none, home.addr, target.size q.width⟩) inv hh
        hr
    have span :
      argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) (.ref ex target) (.ref path) =
        some ⟨home.addr % 2 ^ q.width.bits, target.size q.width, ex⟩ := by
      simp only [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr, w,
        ↓reduceIte, Option.bind_some, Option.map_some]
    refine ⟨old, by simp [State.passArg, Ty.isByRef, pv.get], ?_⟩
    simp only [paramView, enc, span, ParamView.mk.injEq, blen, and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨acc.holds (by simpa [blen] using read) w, mod_add_le fits⟩
  | _ =>
    rw [hVal] at h
    exact h.elim

/-- Resolved target array data for a slice parameter. This is data. -/
private structure SliceTargetData where
  /-- path to the backing array -/
  array : Path
  /-- slice starting index -/
  start : Nat
  /-- slice element count -/
  len : Nat
  /-- resolved array home -/
  home : PathHome
  /-- total element count of the backing array -/
  count : Nat
  /-- current array value -/
  old : Val
  /-- current encoded array bytes -/
  oldBytes : List UInt8
  /-- prefix, slice, and suffix byte split -/
  parts : EncodeRunParts

/-- Resolved target array and run decomposition for a slice parameter. This is proof-only
evidence. -/
private structure SliceTargetView (q : AbiParamStep) (ex : Bool) (elem : Ty) (d : SliceTargetData) :
    Prop where
  /-- value is `.slice d.array d.start d.len` -/
  valEq : q.val = .slice d.array d.start d.len
  /-- path home lookup -/
  homeOk : homeIn q.invCtx.run q.invCtx.scope d.array = some d.home
  /-- home holds an array of `d.count` elements -/
  tyEq : d.home.ty = .arr elem d.count
  /-- slice fits within the array -/
  fit : d.start + d.len ≤ d.count
  /-- exclusivity matches writability -/
  writable : (!ex || d.home.writable) = true
  /-- argument words match the slice pointer and length -/
  wordsEq : q.words = [(d.home.addr + d.start * elem.size q.width) % 2 ^ q.width.bits, d.len]
  /-- `argSpan` resolves the slice Flat span -/
  spanOk :
    argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) (.slice ex elem)
        (.slice d.array d.start d.len) =
      some
        ⟨(d.home.addr + d.start * elem.size q.width) % 2 ^ q.width.bits, d.len * elem.size q.width,
          ex⟩
  /-- path value view in `Inv` -/
  pv :
    PathHoldsView q.invCtx.run q.invCtx.scope q.invCtx.state q.invCtx.flatState d.array d.home d.old
      d.oldBytes
  /-- reference-free encoding of the enclosing array -/
  oldEnc : Ty.encode q.width (.arr elem d.count) d.old = some d.oldBytes
  /-- run decomposition around `[d.start, d.start + d.len)` -/
  runOut : EncodeRunOut ⟨q.width, elem, d.count, d.start, d.len, d.old, d.oldBytes⟩ d.parts
  /-- memory access witness for the slice byte range -/
  acc :
    RunAccessOut
      ⟨q.width, q.invCtx, d.array, d.home, some (d.start, d.len),
        d.home.addr + d.start * elem.size q.width, d.len * elem.size q.width⟩

/-- Unpacks a slice parameter's `ArgHolds` witness together with its enclosing array encoding and
byte-range access properties. -/
private theorem sliceTarget_view {q : AbiParamStep} {ex : Bool} {elem : Ty}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (clsSlice : ParamClassSlice q.ty q.cls ex elem)
    (h : ArgHolds q.width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ d : SliceTargetData, SliceTargetView q ex elem d := by
  rw [clsSlice.clsEq, clsSlice.tyEq] at h
  cases hVal : q.val with
  | slice array start len =>
    rw [hVal] at h
    obtain ⟨home, count, hSlice⟩ := h
    have hh : homeIn q.invCtx.run q.invCtx.scope array = some home := by grind
    have hty : home.ty = .arr elem count := by grind
    have fit : start + len ≤ count := by grind
    have w : (!ex || home.writable) = true := by grind
    have hWords : q.words = [(home.addr + start * elem.size q.width) % 2 ^ q.width.bits, len] := by
      grind
    obtain ⟨old, oldBytes, pv⟩ := Inv.pathValue_view (ctx := q.invCtx) inv hh
    have oldEnc : Ty.encode q.width (.arr elem count) old = some oldBytes := by
      rw [←
        Ty.encodeIn_eq q.width (homeIn q.invCtx.run q.invCtx.scope) (.arr elem count)
          (by simpa [Lower.Ty.holdsRef] using clsSlice.noRef),
        ← hty]
      exact pv.enc
    obtain ⟨parts, runOut⟩ :=
      Ty.encode_run (q := ⟨q.width, elem, count, start, len, old, oldBytes⟩) oldEnc fit
    have hr :
      runIn q.width home.ty home.addr (some (start, len)) =
        some (home.addr + start * elem.size q.width, len * elem.size q.width) := by
      simp [runIn, hty, fit]
    have acc :=
      runAccess (q :=
        ⟨q.width, q.invCtx, array, home, some (start, len), home.addr + start * elem.size q.width,
          len * elem.size q.width⟩)
        inv hh hr
    have span :
      argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) (.slice ex elem)
          (.slice array start len) =
        some
          ⟨(home.addr + start * elem.size q.width) % 2 ^ q.width.bits, len * elem.size q.width,
            ex⟩ := by
      simp only [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr, w,
        ↓reduceIte, Option.bind_some, Option.map_some]
    exact
      ⟨⟨array, start, len, home, count, old, oldBytes, parts⟩, hVal, hh, hty, fit, w, hWords, span,
        pv, oldEnc, runOut, acc⟩
  | _ =>
    rw [hVal] at h
    exact h.elim

/-- A slice argument passes its element subrange and satisfies `paramView`. -/
private theorem paramView_slice {q : AbiParamStep} {ex : Bool} {elem : Ty}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (clsSlice : ParamClassSlice q.ty q.cls ex elem)
    (h : ArgHolds q.width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView q.width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  obtain ⟨d, sv⟩ := sliceTarget_view inv clsSlice h
  rw [clsSlice.clsEq, clsSlice.tyEq, sv.valEq, sv.wordsEq]
  have hOld : d.old = .agg d.parts.elems := sv.runOut.oldEq
  have hBytes : d.oldBytes = d.parts.bLeft ++ d.parts.bMid ++ d.parts.bRight := sv.runOut.bytesEq
  refine
    ⟨.agg ((d.parts.elems.drop d.start).take d.len), by
      simp [State.passArg, Ty.isByRef, sv.pv.get, hOld], ?_⟩
  have hLen : ((d.parts.elems.drop d.start).take d.len).length = d.len := by
    have hFit := sv.fit
    simp only [List.length_take, List.length_drop, sv.runOut.elemsLen]
    omega
  simp only [paramView, hLen, sv.runOut.encMid, sv.spanOk, ParamView.mk.injEq, sv.runOut.lenMid,
    beq_self_eq_true, Bool.true_and, and_true, Bool.and_eq_true, decide_eq_true_eq]
  have fits := sv.pv.fits
  simp only [sv.tyEq, Ty.size, Ty.shape] at fits
  have hMul := Nat.mul_le_mul_right (Ty.size q.width elem) sv.fit
  have hReadPart :=
    readBytes_part (mem := q.invCtx.flatState.mem) (addr := d.home.addr) (pre := d.parts.bLeft)
      (part := d.parts.bMid) (post := d.parts.bRight) (by simpa only [hBytes] using sv.pv.read)
  rw [sv.runOut.lenLeft, sv.runOut.lenMid] at hReadPart
  exact
    ⟨sv.acc.holds hReadPart sv.writable,
      mod_add_le
        (by
          rw [Nat.add_mul] at hMul
          simp only [Ty.size] at hMul ⊢
          omega)⟩

/-- Words that show an argument's value as `ArgHolds` says represent the value the call passes
for it, and the span they pass is the one `argSpan` finds. -/
private theorem paramView_holds {q : AbiParamStep} {i : Nat}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (classOk : ParamClass.ofTy q.width i q.ty = .ok q.cls)
    (h : ArgHolds q.width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView q.width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · rw [hCls, hUnit] at h ⊢
    rw [h.1, h.2]
    exact ⟨_, rfl, by simp [paramView, argSpan, Ty.isByRef]⟩
  · rw [clsWord.clsEq] at h ⊢
    obtain ⟨bytes, wv⟩ :=
      argHolds_word_view (env := ⟨q.width, homeIn q.invCtx.run q.invCtx.scope, q.cCall, q.words⟩) h
    dsimp only at wv
    rw [wv.wordsEq]
    refine ⟨q.val, by simp [State.passArg, clsWord.byVal], ?_⟩
    have lt := bytesToNat_lt bytes
    rw [wv.len, show (256 : Nat) ^ size = 2 ^ (8 * size) by rw [Nat.pow_mul]] at lt
    by_cases hc : q.width.bits = 64 ∧ q.cCall ∧ (q.ty = .scalar .i32 ∨ q.ty = .scalar .u32)
    · have sz4 : size = 4 := by
        rcases hc.2.2 with hTy | hTy <;>
          simpa [hTy, Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hc.1] using clsWord.sizeEq.symm
      rw [sz4] at lt ⊢
      simp [paramView, wv.enc, hc, word_mod32 hc.1 (.inl rfl) (by omega), argSpan, clsWord.byVal]
    · simp [paramView, wv.enc, hc, Nat.mod_eq_of_lt lt, argSpan, clsWord.byVal]
  · cases q with
    | mk w invCtx cCall cls ty val
      words =>
      dsimp only at hCls clsWide h ⊢
      rw [hCls] at h ⊢
      obtain ⟨bytes, wv⟩ :=
        argHolds_wide_view (env := ⟨w, homeIn invCtx.run invCtx.scope, cCall, words⟩) h
      dsimp only at wv
      rw [wv.wordsEq]
      refine ⟨val, by simp [State.passArg, clsWide.byVal], ?_⟩
      obtain ⟨hw32, _⟩ := abi_width_w32_of_wide clsWide.wide
      subst hw32
      have ltLo : Layout.bytesToNat (bytes.take 4) < 2 ^ 32 := by
        simpa [wv.len, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt (bytes.take 4)
      have ltHi : Layout.bytesToNat (bytes.drop 4) < 2 ^ 32 := by
        simpa [wv.len, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt (bytes.drop 4)
      simp [paramView, wv.enc, argSpan, clsWide.byVal, show Width.w32.bytes = 4 from rfl, wv.len,
        Nat.mod_eq_of_lt ltLo, Nat.mod_eq_of_lt ltHi]
  · exact paramView_ref inv clsRef h
  · exact paramView_slice inv clsSlice h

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
    obtain ⟨_, _, pc⟩ := paramClasses_cons_view classes
    obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
    obtain ⟨p, hp, view⟩ :=
      paramView_holds (q := ⟨width, invCtx, cCall, c, t, v, ws.take c.wordCount⟩) inv pc.headOk here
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

/-- Pair of Core spans and their resolved Flat spans for `spanIn_apart`. This is data. -/
private structure SpanPair where
  /-- target machine width -/
  width : Width
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- first Core span -/
  spanA : Borrow.NoAlias.Span
  /-- exclusivity of `spanA` -/
  exA : Bool
  /-- second Core span -/
  spanB : Borrow.NoAlias.Span
  /-- exclusivity of `spanB` -/
  exB : Bool
  /-- resolved Flat span for `spanA` -/
  flatA : Span
  /-- resolved Flat span for `spanB` -/
  flatB : Span

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
private theorem spanIn_apart {s : SpanPair}
    (inv : Inv s.invCtx.run s.invCtx.scope s.invCtx.alloc s.invCtx.state s.invCtx.flatState)
    (mapA : spanIn s.width (homeIn s.invCtx.run s.invCtx.scope) s.exA s.spanA = some s.flatA)
    (mapB : spanIn s.width (homeIn s.invCtx.run s.invCtx.scope) s.exB s.spanB = some s.flatB)
    (apart : s.spanA.overlaps s.spanB = false ∧ (s.exA || s.exB) = true) :
    s.flatA.disjoint s.flatB = true := by
  obtain ⟨homeA, hA, ha⟩ := Option.bind_eq_some_iff.1 mapA
  obtain ⟨homeB, hB, hb⟩ := Option.bind_eq_some_iff.1 mapB
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  next wa wb =>
    obtain ⟨pairA, ra, hFlatA⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨la, na⟩ := pairA
    obtain ⟨pairB, rb, hFlatB⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨lb, nb⟩ := pairB
    rw [← hFlatA, ← hFlatB]
    have fa : la + na ≤ 2 ^ s.width.bits :=
      (runAccess (q := ⟨s.width, s.invCtx, s.spanA.path, homeA, s.spanA.run, la, na⟩) inv hA
          ra).fits
    have fb : lb + nb ≤ 2 ^ s.width.bits :=
      (runAccess (q := ⟨s.width, s.invCtx, s.spanB.path, homeB, s.spanB.run, lb, nb⟩) inv hB
          rb).fits
    rcases Nat.eq_zero_or_pos na with rfl | pa
    · simp [Span.disjoint]
    rcases Nat.eq_zero_or_pos nb with rfl | pb
    · simp [Span.disjoint]
    simp only [Span.disjoint, Nat.mod_eq_of_lt (show la < 2 ^ s.width.bits by omega),
      Nat.mod_eq_of_lt (show lb < 2 ^ s.width.bits by omega), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    obtain ⟨tya, basa, cellSelA⟩ := homeIn_cell hA
    obtain ⟨tyb, basb, cellSelB⟩ := homeIn_cell hB
    by_cases same : s.spanA.path.root = s.spanB.path.root
    · have cellA := cellSelA.1
      rw [same, cellSelB.1] at cellA
      obtain ⟨rfl, rfl, -⟩ := by
        simpa only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] using cellA
      have noOverlap := apart.1
      simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at noOverlap
      have hDisj :=
        SpanAt.apart (locA := ⟨s.spanA, la, na⟩) (locB := ⟨s.spanB, lb, nb⟩)
          ⟨⟨⟨_, _, cellSelA.2, ra⟩⟩, ⟨⟨_, _, cellSelB.2, rb⟩⟩, noOverlap⟩
      dsimp only at hDisj
      omega
    · obtain ⟨_, ia⟩ := cellAt_index cellSelA.1
      obtain ⟨_, ib⟩ := cellAt_index cellSelB.1
      have hSelA := selAddr_within s.width s.spanA.path.sel tya basa homeA.addr homeA.ty cellSelA.2
      have hSelB := selAddr_within s.width s.spanB.path.sel tyb basb homeB.addr homeB.ty cellSelB.2
      have hRunA := runIn_within ra
      have hRunB := runIn_within rb
      have exHome : (homeA.writable || homeB.writable) = true := by
        have hEx := apart.2
        cases hEA : s.exA <;> cases hEB : s.exB <;> simp_all
      have hApart :=
        inv.apart ((cellsOf s.invCtx.run s.invCtx.scope).length - 1 - s.spanA.path.root)
          ((cellsOf s.invCtx.run s.invCtx.scope).length - 1 - s.spanB.path.root) (by omega)
          ⟨basa, tya.size s.width, homeA.writable⟩ ⟨basb, tyb.size s.width, homeB.writable⟩
          (by simp [ia, Cell.span]) (by simp [ib, Cell.span]) exHome
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hApart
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
  have acc :=
    runAccess (q := ⟨width, q.invCtx, q.coreSpan.path, home, q.coreSpan.run, lo, len⟩) inv hh hr
  obtain ⟨cell, cellSpan, sc⟩ := acc.inCell
  rw [← hFlat]
  refine ⟨rfl, fun pos => ⟨cell, cellSpan, sc.mem, sc.spanEq, ?_, ?_⟩⟩
  · have hFits : lo + len ≤ 2 ^ width.bits := acc.fits
    have hLo : cellSpan.addr ≤ lo := sc.loLe
    have hPos : 0 < len := pos
    show cellSpan.addr ≤ lo % 2 ^ width.bits
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hLo
  · have hFits : lo + len ≤ 2 ^ width.bits := acc.fits
    have hHi : lo + len ≤ cellSpan.addr + cellSpan.len := sc.hiLe
    have hPos : 0 < len := pos
    show lo % 2 ^ width.bits + len ≤ cellSpan.addr + cellSpan.len
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hHi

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
    have eS := (spanIn_cell (q := ⟨c, p.2, p.1, S⟩) inv hS).1
    have eT := (spanIn_cell (q := ⟨c, q.2, q.1, T⟩) inv hT).1
    have hEx : (p.2 || q.2) = true := by rwa [eS, eT] at ex
    have hNo : p.1.overlaps q.1 = false := by simpa [hEx] using no
    exact spanIn_apart (s := ⟨width, c, p.1, p.2, q.1, q.2, S, T⟩) inv hS hT ⟨hNo, hEx⟩
  refine ⟨passed, hp, ?_⟩
  simp only [callView, CallView.mk.injEq]
  have hidden := req.hidden
  unfold HiddenWords at hidden
  cases hRes : call.conv.result with
  | hidden bytes =>
    rw [hRes] at hidden
    obtain ⟨h, hBuf⟩ := hidden
    have hWordsEq : call.hiddenWords = [h] := by grind
    have hFits : h + bytes ≤ 2 ^ width.bits := by grind
    have hWr : c.flatState.mem.writable h bytes = true := by grind
    have hApartCells :
      ∀ cell ∈ cellsOf c.run c.scope,
        ∀ s, cell.span width = some s → s.disjoint ⟨h, bytes, true⟩ = true := by
      grind
    rw [hWordsEq]
    simp only [paramWords, hiddenSpan, hRes, List.singleton_append, List.drop_succ_cons,
      List.drop_zero, view, Option.toList_some, hWr, List.length_cons, Convention.argWords, len,
      Bool.and_true, beq_iff_eq, Bool.and_eq_true] at len ⊢
    refine
      ⟨⟨⟨by omega, trivial, by simpa using hFits⟩,
          exclusiveApart_of_pairwise
            (List.pairwise_append.2 ⟨pairs, by simp, fun S hS T hT _ => ?_⟩)⟩,
        trivial⟩
    simp only [List.mem_singleton] at hT
    subst hT
    rw [argSpans_filterMap] at hS
    obtain ⟨p, -, hpS⟩ := List.mem_filterMap.1 hS
    rcases Nat.eq_zero_or_pos S.len with zero | pos
    · simp [Span.disjoint, zero]
    obtain ⟨cell, cs, cellOut⟩ := (spanIn_cell (q := ⟨c, p.2, p.1, S⟩) inv hpS).2 pos
    have hDisj := hApartCells cell cellOut.mem cs cellOut.spanEq
    have hLo : cs.addr ≤ S.addr := cellOut.loLe
    have hHi : S.addr + S.len ≤ cs.addr + cs.len := cellOut.hiLe
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj ⊢
    omega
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
private theorem RunAccessOut.copyBack_write {q : PathRun} {calleeMem : Memory} {bytes : List UInt8}
    {spans : List Span} (acc : RunAccessOut q)
    (read : calleeMem.readBytes (q.addr % 2 ^ q.width.bits) q.len = bytes) :
    copyBack calleeMem (⟨q.addr % 2 ^ q.width.bits, q.len, true⟩ :: spans) q.invCtx.flatState.mem =
      copyBack calleeMem spans (q.invCtx.flatState.mem.writeBytes q.addr bytes) := by
  have blen : bytes.length = q.len := by rw [← read, readBytes_length]
  rw [copyBack, List.foldl_cons, ← copyBack]
  dsimp only
  rw [ite_eq_left rfl, read, writeBytes_mod blen acc.fits]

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

/-- Single-parameter write-back step combining an `AbiParamStep`, callee memory, updated Core
value and state, and pre-step invariants. This is a mix of data and proof-only evidence. -/
private structure WriteBackStep where
  /-- single-parameter ABI step context -/
  param : AbiParamStep
  /-- parameter index in the signature for `ParamClass.ofTy` -/
  classIdx : Nat
  /-- callee memory after the call -/
  calleeMem : Memory
  /-- final value written back for this exclusive parameter -/
  final : Val
  /-- Core state after writing back `final` -/
  stNext : State
  /-- state invariant before this write-back step -/
  inv :
    Inv param.invCtx.run param.invCtx.scope param.invCtx.alloc param.invCtx.state
      param.invCtx.flatState
  /-- `param.cls` is the ABI class of `param.ty` -/
  classOk : ParamClass.ofTy param.width classIdx param.ty = .ok param.cls
  /-- argument words satisfy `ArgHolds` -/
  here :
    ArgHolds param.width (homeIn param.invCtx.run param.invCtx.scope) param.cCall param.cls param.ty
      param.val param.words
  /-- Core `writeArg` succeeded with `stNext` -/
  writeOk : param.invCtx.state.writeArg param.val final = some stNext

/-- Any non-exclusive parameter leaves `copyBack` memory unchanged and steps `finalsRepresent` and
`State.writeBack` to the tail. -/
private theorem writeBack_nonEx_copy {width : Width} {homeOf : Path → Option PathHome} {ty : Ty}
    {v : Val} {calleeMem mem : Memory} (nonEx : ty.isExclusive = false) :
    copyBack calleeMem (argSpan width homeOf ty v).toList mem = mem := by
  cases hSp : argSpan width homeOf ty v with
  | none => rfl
  | some
    sp =>
    have hEx : sp.exclusive = false := by
      simp only [argSpan] at hSp
      split at hSp
      · obtain ⟨cs, _, hMap⟩ := Option.bind_eq_some_iff.1 hSp
        obtain ⟨home, _, hRest⟩ := Option.bind_eq_some_iff.1 hMap
        split at hRest
        · obtain ⟨_, _, hEq⟩ := Option.map_eq_some_iff.1 hRest
          rw [← hEq]
          exact nonEx
        · cases hRest
      · cases hSp
    simp [copyBack, hEx]

/-- Single-parameter write-back for an exclusive reference updates `Inv` across `copyBack` of its
single span. -/
private theorem writeBack_head_ref (w : WriteBackStep) {target : Ty}
    (clsRef : ParamClassRef w.param.ty w.param.cls true target)
    (reps :
      finalsRepresent w.param.width w.calleeMem [w.param.ty]
          (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
              w.param.val).toList
          [w.final] =
        true) :
    Inv w.param.invCtx.run w.param.invCtx.scope w.param.invCtx.alloc w.stNext
      { w.param.invCtx.flatState with
        mem :=
          copyBack w.calleeMem
            (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
                w.param.val).toList
            w.param.invCtx.flatState.mem } := by
  have here := w.here
  have writeOk := w.writeOk
  rw [clsRef.clsEq, clsRef.tyEq] at here
  rw [clsRef.tyEq] at reps ⊢
  cases hVal : w.param.val with
  | ref path =>
    rw [hVal] at here reps writeOk
    obtain ⟨home, hh, hRest⟩ := here
    have htyEq : home.ty = target := hRest.1
    have hWr : home.writable = true := by simpa using hRest.2.1
    have hr :
      runIn w.param.width home.ty home.addr none = some (home.addr, target.size w.param.width) := by
      simp [runIn, htyEq]
    have span :
      argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) (.ref true target)
          (.ref path) =
        some ⟨home.addr % 2 ^ w.param.width.bits, target.size w.param.width, true⟩ := by
      simp only [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr,
        hWr, Bool.or_true, ↓reduceIte, Option.bind_some, Option.map_some]
    simp only [span, Option.toList_some, finalsRepresent, ↓reduceIte] at reps ⊢
    cases hEnc : Ty.encode w.param.width target w.final <;> simp [hEnc] at reps
    rename_i bytes
    obtain ⟨old, oldBytes, pv⟩ := Inv.pathValue_view (ctx := w.param.invCtx) w.inv hh
    have oldEnc : Ty.encode w.param.width target old = some oldBytes := by
      simpa [htyEq, Ty.encodeIn_eq w.param.width _ _ clsRef.noRef] using pv.enc
    have lenNew := (Layout.roundTrip w.param.width _ _ _ hEnc).1
    have lenOld := (Layout.roundTrip w.param.width _ _ _ oldEnc).1
    obtain ⟨st₂, set₂, inv₂⟩ :=
      w.inv.writePath (w := ⟨home.addr, old, w.final, [], oldBytes, bytes, []⟩)
        ⟨by simpa only [← htyEq, ← hWr] using hh, clsRef.noRef, pv.get, by simpa using oldEnc, by
          simpa using hEnc, show bytes.length = oldBytes.length by omega⟩
    simp only [State.writeArg] at writeOk
    rw [writeOk] at set₂
    cases set₂
    have acc :=
      runAccess (q :=
        ⟨w.param.width, w.param.invCtx, path, home, none, home.addr, target.size w.param.width⟩)
        w.inv hh hr
    rw [acc.copyBack_write (spans := []) (by simpa [lenNew] using reps)]
    simpa only [copyBack, List.foldl_nil, List.length_nil, Nat.add_zero] using inv₂
  | _ =>
    rw [hVal] at here
    exact here.elim

/-- Single-parameter write-back for an exclusive slice updates `Inv` across `copyBack` of its
single span. -/
private theorem writeBack_head_slice (w : WriteBackStep) {elem : Ty}
    (clsSlice : ParamClassSlice w.param.ty w.param.cls true elem)
    (reps :
      finalsRepresent w.param.width w.calleeMem [w.param.ty]
          (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
              w.param.val).toList
          [w.final] =
        true) :
    Inv w.param.invCtx.run w.param.invCtx.scope w.param.invCtx.alloc w.stNext
      { w.param.invCtx.flatState with
        mem :=
          copyBack w.calleeMem
            (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
                w.param.val).toList
            w.param.invCtx.flatState.mem } := by
  obtain ⟨d, sv⟩ := sliceTarget_view (q := w.param) w.inv clsSlice w.here
  have writeOk := w.writeOk
  have hVal : w.param.val = .slice d.array d.start d.len := sv.valEq
  rw [clsSlice.tyEq] at reps ⊢
  rw [hVal] at reps writeOk ⊢
  simp only [sv.spanOk, Option.toList_some, finalsRepresent, ↓reduceIte] at reps ⊢
  have hWr : d.home.writable = true := by simpa using sv.writable
  cases hFinal : w.final <;> rw [hFinal] at reps writeOk <;> simp only [Bool.false_eq_true] at reps
  rename_i new
  cases hEnc : Ty.encode w.param.width (.arr elem new.length) (.agg new) <;> simp [hEnc] at reps
  rename_i bytes
  have noRefArr : Lower.Ty.holdsRef (.arr elem d.count) = false := by
    simpa [Lower.Ty.holdsRef] using clsSlice.noRef
  have hOld : d.old = .agg d.parts.elems := sv.runOut.oldEq
  have hBytes : d.oldBytes = d.parts.bLeft ++ d.parts.bMid ++ d.parts.bRight := sv.runOut.bytesEq
  have get := sv.pv.get
  have oldEnc := sv.oldEnc
  rw [hOld] at get oldEnc
  rw [hBytes] at oldEnc
  simp only [State.writeArg, get] at writeOk
  split at writeOk <;> try cases writeOk
  next
    newLen =>
    have lenNew : bytes.length = d.len * elem.size w.param.width := by
      simpa [Ty.size, Ty.shape, newLen] using (Layout.roundTrip w.param.width _ _ _ hEnc).1
    obtain ⟨st₂, set₂, inv₂⟩ :=
      w.inv.writePath (w :=
        ⟨d.home.addr, .agg d.parts.elems, _, d.parts.bLeft, d.parts.bMid, bytes, d.parts.bRight⟩)
        ⟨by simpa only [← sv.tyEq, ← hWr] using sv.homeOk, noRefArr, get, oldEnc,
          sv.runOut.replace new bytes newLen hEnc, by rw [lenNew, sv.runOut.lenMid]⟩
    rw [writeOk] at set₂
    cases set₂
    rw [sv.acc.copyBack_write (spans := []) (by simpa [lenNew] using reps)]
    rw [sv.runOut.lenLeft] at inv₂
    simpa only [copyBack, List.foldl_nil, List.length_nil, Nat.add_zero] using inv₂

/-- A valid by-reference argument always resolves to a Flat span via `argSpan`. -/
private theorem argSpan_some_of_holds {q : AbiParamStep} {i : Nat}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (classOk : ParamClass.ofTy q.width i q.ty = .ok q.cls)
    (h : ArgHolds q.width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words)
    (byRef : q.ty.isByRef = true) :
    ∃ sp, argSpan q.width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val = some sp := by
  rcases ofTy_class classOk with ⟨-, hU⟩ | ⟨_, cw⟩ | ⟨-, _, cw⟩ | ⟨ex, target, cr⟩ | ⟨ex, elem, cs⟩
  · simp [hU, Ty.isByRef] at byRef
  · simp [cw.byVal] at byRef
  · simp [cw.byVal] at byRef
  · rw [cr.clsEq, cr.tyEq] at h
    cases hVal : q.val with
    | ref path =>
      rw [hVal] at h
      obtain ⟨home, hh, hRest⟩ := h
      have hW := hRest.2.1
      exact
        ⟨⟨home.addr % 2 ^ q.width.bits, target.size q.width, ex⟩, by
          simp only [cr.tyEq, argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal,
            spanIn, hh, runIn, hRest.1, hW, ↓reduceIte, Option.bind_some, Option.map_some]⟩
    | _ =>
      rw [hVal] at h
      exact h.elim
  · obtain ⟨d, sv⟩ := sliceTarget_view inv cs h
    exact ⟨_, by simpa [cs.tyEq, sv.valEq] using sv.spanOk⟩

/-- Splits `finalsRepresent` on an exclusive head parameter into its single-parameter obligation
and the tail obligation, and advances `Inv` across `copyBack` of that parameter's span. -/
private theorem writeBack_head_ex (w : WriteBackStep) (hExT : w.param.ty.isExclusive = true)
    (reps :
      finalsRepresent w.param.width w.calleeMem [w.param.ty]
          (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
              w.param.val).toList
          [w.final] =
        true) :
    Inv w.param.invCtx.run w.param.invCtx.scope w.param.invCtx.alloc w.stNext
      { w.param.invCtx.flatState with
        mem :=
          copyBack w.calleeMem
            (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
                w.param.val).toList
            w.param.invCtx.flatState.mem } := by
  rcases ofTy_class w.classOk with ⟨-, hU⟩ | ⟨_, cw⟩ | ⟨-, _, cw⟩ | ⟨ex, target, cr⟩ |
    ⟨ex, elem, cs⟩
  · simp [hU, Ty.isExclusive] at hExT
  · have hBy := cw.byVal
    cases hTy : w.param.ty <;> simp [hTy, Ty.isByRef, Ty.isExclusive] at hBy hExT
  · simp [cw.tyEq, Ty.isExclusive] at hExT
  · have rflEx : ex = true := by simpa [cr.tyEq, Ty.isExclusive] using hExT
    subst rflEx
    exact writeBack_head_ref w cr reps
  · have rflEx : ex = true := by simpa [cs.tyEq, Ty.isExclusive] using hExT
    subst rflEx
    exact writeBack_head_slice w cs reps

/-- Splits `finalsRepresent` on an exclusive head parameter into its single-parameter obligation
and the remaining tail obligation. -/
private theorem writeBack_split_ex (w : WriteBackStep) {tys : List Ty} {rest : List Span}
    {finals' : List Val} (hExT : w.param.ty.isExclusive = true)
    (reps :
      finalsRepresent w.param.width w.calleeMem (w.param.ty :: tys)
          ((argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
                w.param.val).toList ++
            rest)
          (w.final :: finals') =
        true) :
    finalsRepresent w.param.width w.calleeMem [w.param.ty]
          (argSpan w.param.width (homeIn w.param.invCtx.run w.param.invCtx.scope) w.param.ty
              w.param.val).toList
          [w.final] =
        true ∧
      finalsRepresent w.param.width w.calleeMem tys rest finals' = true := by
  have hByRef : w.param.ty.isByRef = true := by
    cases h : w.param.ty <;> simp_all [Ty.isExclusive, Ty.isByRef]
  obtain ⟨sp, hSp⟩ := argSpan_some_of_holds w.inv w.classOk w.here hByRef
  simp only [hSp, Option.toList_some, List.cons_append, List.nil_append] at reps ⊢
  cases hTy : w.param.ty with
  | ref _ _ =>
    rw [hTy] at hExT reps
    simp only [Ty.isExclusive] at hExT
    simpa [hExT, finalsRepresent] using reps
  | slice _ _ =>
    rw [hTy] at hExT reps
    simp only [Ty.isExclusive] at hExT
    cases hFin : w.final with
    | agg _ =>
      rw [hFin] at reps
      simpa [hExT, finalsRepresent] using reps
    | _ =>
      rw [hFin] at reps
      simp [hExT, finalsRepresent] at reps
  | _ =>
    rw [hTy] at hExT
    cases hExT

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
    subst hClsCons
    obtain ⟨here, rest⟩ := holds
    have restOk : ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vs := .mk pc.tailOk rest
    let q : AbiParamStep :=
      ⟨width, ⟨ctx.run, ctx.scope, ctx.alloc, st, F⟩, ctx.cCall, c, ty, v, ws.take c.wordCount⟩
    rw [argSpans, copyBack, List.foldl_append, ← copyBack, ← copyBack]
    by_cases hEx : ty.isExclusive = false
    · rw [writeBack_nonEx_copy hEx]
      simp only [State.writeBack, hEx, Bool.false_eq_true, ↓reduceIte] at back
      have reps' :
        finalsRepresent width ctx.calleeMem tys
            (argSpans width (homeIn ctx.run ctx.scope) tys vs ++ ctx.extra) finals =
          true := by
        cases ty with
        | ref _ _
        | slice _ _ =>
          simp only [Ty.isExclusive] at hEx
          obtain ⟨sp, hSp⟩ := argSpan_some_of_holds (q := q) inv pc.headOk here rfl
          dsimp only [q] at hSp
          rw [hEx] at hSp
          simpa [hEx, argSpans, hSp, finalsRepresent] using reps
        | _ => simpa [argSpans, argSpan, Ty.isByRef, finalsRepresent] using reps
      exact writeBack_inv tys vs finals inv restOk reps' back
    · have hExT : ty.isExclusive = true := by cases h : ty.isExclusive <;> simp_all
      cases finals with
      | nil => simp [State.writeBack, hExT] at back
      | cons final finals' =>
        cases hSet : st.writeArg v final with
        | none => simp [State.writeBack, hExT, hSet] at back
        | some st₁ =>
          simp only [State.writeBack, hExT, ↓reduceIte, hSet] at back
          let w : WriteBackStep := ⟨q, _, ctx.calleeMem, final, st₁, inv, pc.headOk, here, hSet⟩
          have hSplit :=
            writeBack_split_ex w hExT (by simpa [w, q, argSpans, List.append_assoc] using reps)
          exact
            writeBack_inv tys vs finals' (writeBack_head_ex w hExT hSplit.1) restOk hSplit.2 back
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim
