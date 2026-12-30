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

/-- Context for lowering a single call argument atom. This is data. -/
private structure ArgCtx where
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

/-- Pre-state for lowering one call argument, relating Core and Flat states and giving the atom's
checked type and evaluated value. Proof-only evidence. -/
private structure ArgStart (ctx : ArgCtx) : Prop where
  /-- the states are related -/
  inv : Inv ctx.invCtx.run ctx.invCtx.scope ctx.invCtx.alloc ctx.invCtx.state ctx.invCtx.flatState
  /-- the checker's context describes the scope -/
  agrees :
    ∃ checkCtx, Agrees ctx.invCtx.scope checkCtx ∧ Check.atomTy checkCtx ctx.atom = .ok ctx.ty
  /-- the atom's value -/
  value : ctx.atom.eval ctx.width ctx.invCtx.state.cells = some ctx.val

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

/-- Bundled lowering context and result for one call argument. This is data. -/
private structure ArgLowerCtx where
  /-- argument context -/
  arg : ArgCtx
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

/-- Postcondition of `atomOperand_holds` on a word-held atom. This is proof-only evidence. -/
private structure AtomOperandOut (ctx : ArgCtx) (code : Flat.Stmt) (op : Flat.Operand)
    (after : Alloc) (fst' : Flat.State ctx.width.bits) : Prop where
  /-- execution reaches `fst'` -/
  reach : Reaches ctx.invCtx.run.flat code ctx.invCtx.flatState fst'
  /-- only temporaries above `ctx.invCtx.alloc` change -/
  fresh : OnlyFresh ctx.invCtx.alloc ctx.invCtx.flatState fst'
  /-- any slot named by the operand was allocated before `after` -/
  below : ∀ n, op = .slot n → n < after.nextSlot
  /-- the value is admitted by its type -/
  admits : ctx.ty.admits ctx.width ctx.val = true
  /-- the operand holds the atom's word -/
  word :
    ∃ w,
      wordOf ctx.width (homeIn ctx.invCtx.run ctx.invCtx.scope) ctx.ty ctx.val = some w ∧
        op.eval fst'.frame = BitVec.ofNat ctx.width.bits w

/-- State after `atomSrc` found a source for an argument. This is data. -/
private structure WordSrcState where
  /-- enclosing argument lowering context -/
  lower : ArgLowerCtx
  /-- byte size of a `.word` parameter (unused for `atomOperand`) -/
  size : Nat
  /-- lowered `atomSrc` code -/
  srcCode : Flat.Stmt
  /-- source returned by `atomSrc` -/
  src : Src
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- Flat state after `atomSrc` -/
  fstMid : Flat.State lower.arg.width.bits

/-- Preconditions after `atomSrc` for a word-sized argument. This is proof-only evidence. -/
private structure WordSrcIn (ws : WordSrcState) : Prop where
  /-- argument start invariants hold -/
  start : ArgStart ws.lower.arg
  /-- parameter classification as `.word ws.size` -/
  clsWord : ParamClassWord ws.lower.arg.width ws.lower.arg.ty (.word ws.size) ws.size
  /-- `atomSrc` succeeded with `ws.fstMid` -/
  found :
    AtomFound ws.lower.arg.invCtx.run ws.lower.arg.invCtx.scope ws.lower.arg.invCtx.alloc ws.mid
      ws.srcCode ws.lower.arg.invCtx.flatState ws.fstMid ws.lower.arg.ty ws.lower.arg.val ws.src
  /-- `atomSrc` grew the allocator slots -/
  growsSlots : ws.lower.arg.invCtx.alloc.nextSlot ≤ ws.mid.nextSlot

/-- A singleton operand list `[op]` satisfies the slot-bound obligation whenever `op` does. -/
private theorem below_singleton {a : Alloc} {op : Flat.Operand} {ops : List Flat.Operand}
    (hOps : [op] = ops) (h : ∀ n, op = .slot n → n < a.nextSlot) :
    ∀ op' ∈ ops, ∀ n, op' = .slot n → n < a.nextSlot := by
  intro op' hMem n hSlot
  rw [← hOps, List.mem_singleton] at hMem
  rw [hMem] at hSlot
  exact h n hSlot

/-- The operand `atomOperand` gives a word-held atom holds the atom's word after its code, which
changes only temporaries, and a slot it names was allocated. -/
private theorem atomOperand_holds {l : ArgLowerCtx} {op : Flat.Operand} (start : ArgStart l.arg)
    (isWord : Ty.isWord l.arg.width l.arg.ty = true)
    (lowered :
      atomOperand l.arg.invCtx.scope l.arg.atom l.arg.invCtx.alloc = .ok ((l.code, op), l.after)) :
    ∃ fst', AtomOperandOut l.arg l.code op l.after fst' := by
  unfold atomOperand at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain ⟨_, agrees, typed⟩ := start.agrees
  obtain rfl : ty' = l.arg.ty :=
    atomSrc_typed agrees ⟨l.arg.atom, l.arg.ty, l.arg.invCtx.alloc, mid, srcCode, src, ty'⟩ typed
      hBind.1
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have grows := simGrows_atomSrc hBind.1
  cases src with
  | word
    op' =>
    obtain ⟨⟨hCode, hOp⟩, hAfter⟩ := by simpa only [Prod.mk.injEq] using M.pure_ok.1 hBind.2
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env :=
        ⟨homeIn l.arg.invCtx.run l.arg.invCtx.scope, fst₁, l.arg.ty, l.arg.val⟩) (op := op')
        found.holds
    refine
      ⟨fst₁, by simpa [← hCode] using found.reach, found.fresh, fun n h => by
        simpa [← hAfter] using found.below n (by simp [hOp.trans h, srcSlots]), sv.admits,
        ⟨w, sv.wordVal, by simpa [← hOp] using sv.opWord⟩⟩
  | mem t o =>
    obtain ⟨_, a₁, h1⟩ := simBind_ok hBind.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨load, a₂, h2⟩ := simBind_ok h1.2
    obtain ⟨⟨hCode, hOp⟩, hAfter⟩ := by simpa only [Prod.mk.injEq] using M.pure_ok.1 h2.2
    have grows₂ :=
      (grows_copy l.arg.invCtx.scope.width l.arg.ty (.mem t o) (.slot mid.nextSlot) _ load a₂
          h2.1).slots
    obtain ⟨fst₂, cOut⟩ :=
      copy_stored_flat_view
        ⟨l.arg.invCtx.run.flat, homeIn l.arg.invCtx.run l.arg.invCtx.scope,
          { mid with nextSlot := mid.nextSlot + 1 }, a₂, l.arg.ty, l.arg.val, .mem t o,
          .slot mid.nextSlot, load, fst₁⟩
        (pre := { mid with nextSlot := mid.nextSlot + 1 })
        { grows := Nat.le_refl _, holds := found.holds,
          srcBelow := fun n h => Nat.lt_succ_of_lt (found.below n h),
          destBelow := by simp [destReads], fits := by simpa [destFits] using isWord, room := nofun,
          pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun }
        (by simpa [start.inv.scopeWidth] using h2.1) (by simp)
    obtain ⟨w, fresh, hHolds⟩ := cOut.stored
    obtain ⟨w', sv⟩ :=
      srcAt_word_view (env :=
        ⟨homeIn l.arg.invCtx.run l.arg.invCtx.scope, fst₂, l.arg.ty, l.arg.val⟩) (op :=
        .slot mid.nextSlot) hHolds
    refine
      ⟨fst₂, by simpa [← hCode] using found.reach.seq cOut.reach,
        found.fresh.trans
          ((OnlyFresh.set grows.slots w).trans
            (fresh.mono (Nat.le_trans grows.slots (Nat.le_succ _)))),
        fun n h => by
        simpa [← hAfter, Flat.Operand.slot.inj (hOp.trans h)] using
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grows₂,
        sv.admits, ⟨w', sv.wordVal, by simpa [← hOp] using sv.opWord⟩⟩
  | none
  | pair _
  | wide _ _ => cases hBind.2

/-- `atomSrc` finds an atom in memory at offset `0`. -/
private theorem atomSrc_mem_zero {ctx : ArgCtx} {after : Alloc} {code : Flat.Stmt} {slot off : Nat}
    (h :
      atomSrc ctx.invCtx.scope ctx.atom ctx.invCtx.alloc =
        .ok ((code, .mem slot off, ctx.ty), after)) :
    off = 0 := by
  cases ha : ctx.atom with
  | unit => simp [ha, atomSrc, M.pure_ok] at h
  | lit s n =>
    simp only [ha, atomSrc] at h
    split at h <;> simp [M.pure_ok] at h
  | var idx =>
    simp only [ha, atomSrc, varSrc] at h
    cases hv : ctx.invCtx.scope.vars[idx]? <;> simp only [hv, M.refuse_ok] at h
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
private theorem ArgStart.unit {ctx : ArgCtx} (start : ArgStart ctx) (isUnit : ctx.ty = .unit) :
    ctx.val = .unit := by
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
    have hHolds := start.inv.cells.2 idx _ ctx.val (cellsOf_var hv) value
    have hvar : var.ty = .unit := (same.symm.trans (Except.ok.inj typed)).trans isUnit
    have hCellTy : (varCell ctx.width ctx.invCtx.run.dataAddr var).ty = .unit := by
      cases hh : var.home <;> simp [varCell, hh, hvar, Lower.Ty.isWide]
    unfold Holds at hHolds
    split at hHolds
    · exact hHolds.2
    · obtain ⟨_, hW⟩ := hHolds
      obtain ⟨_, hw, _⟩ := hW
      cases hVal : ctx.val <;> simp only [hVal, hCellTy, wordOf, reduceCtorEq] at hw
    · rw [hCellTy] at hHolds
      split at hHolds <;>
        first
        | contradiction
        | cases hHolds
    · obtain ⟨_, enc, -⟩ := hHolds
      cases hVal : ctx.val <;> simp only [hVal, Ty.encodeIn, hCellTy, reduceCtorEq] at enc
      rfl

/-- Context for completing a word-held scalar argument. This is data. -/
private structure WordScalarCtx where
  /-- base word-source state -/
  ws : WordSrcState
  /-- scalar kind -/
  scalar : Scalar
  /-- numeric scalar value -/
  num : Nat
  /-- operand holding the scalar -/
  op : Flat.Operand

/-- Decoded word-held scalar facts for `argWords_word_scalar`. This is proof-only evidence. -/
private structure WordScalarProps (c : WordScalarCtx) : Prop where
  /-- base `WordSrcIn` facts -/
  srcIn : WordSrcIn c.ws
  /-- source is `.word c.op` -/
  srcEq : c.ws.src = .word c.op
  /-- type is `.scalar c.scalar` -/
  tyEq : c.ws.lower.arg.ty = .scalar c.scalar
  /-- value is `.scalar c.scalar c.num` -/
  valEq : c.ws.lower.arg.val = .scalar c.scalar c.num
  /-- scalar fits in one word -/
  small : c.scalar.bytes c.ws.lower.arg.width ≤ c.ws.lower.arg.width.bytes
  /-- `c.num` fits in `c.scalar` -/
  numLt : c.num < c.scalar.size c.ws.lower.arg.width
  /-- `c.op` holds `c.scalar.word width c.num` -/
  opWord :
    c.op.eval c.ws.fstMid.frame =
      BitVec.ofNat c.ws.lower.arg.width.bits (c.scalar.word c.ws.lower.arg.width c.num)

/-- 64-bit word-held scalar facts for `argWords_word_scalar`. This is proof-only evidence. -/
private structure WordScalar64 (c : WordScalarCtx) : Prop where
  /-- base word-held scalar facts -/
  base : WordScalarProps c
  /-- target width is 64 bits -/
  bits64 : c.ws.lower.arg.width.bits = 64

/-- Completes a 64-bit word-held `i32`/`u32` scalar argument passed to a C callee via `sext32`. -/
private theorem argWords_word_scalar_sext {c : WordScalarCtx} (p : WordScalar64 c)
    (hCCall : c.ws.lower.cCall = true) (w32 : c.scalar = .i32 ∨ c.scalar = .u32)
    (rest :
      (do
            let t ← freshSlot
            pure (Flat.Stmt.seq c.ws.srcCode (sext32 t c.op), [Flat.Operand.slot t]))
          c.ws.mid =
        .ok ((c.ws.lower.code, c.ws.lower.ops), c.ws.lower.after)) :
    ∃ fst',
      ArgsWordsOut c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.alloc c.ws.lower.after
        c.ws.lower.code c.ws.lower.ops c.ws.lower.arg.invCtx.flatState fst'
        (ArgHolds c.ws.lower.arg.width
          (homeIn c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.scope) c.ws.lower.cCall
          (.word c.ws.size) c.ws.lower.arg.ty c.ws.lower.arg.val) := by
  have bits := p.bits64
  have pb := p.base
  obtain ⟨_, a₁, hBind⟩ := simBind_ok rest
  obtain ⟨hT, hA₁⟩ := freshSlot_ok.1 hBind.1
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have sBytes : c.scalar.bytes c.ws.lower.arg.width = 4 := by
    rcases w32 with h | h <;> simp [h, Scalar.bytes]
  have hSize : c.ws.size = 4 := by
    simpa [pb.tyEq, Ty.size, Ty.shape, sBytes] using pb.srcIn.clsWord.sizeEq.symm
  have nLt : c.num < 2 ^ 32 := by rcases w32 with h | h <;> simpa [h, Scalar.size] using pb.numLt
  have hOpMod :
    (c.op.eval c.ws.fstMid.frame).toNat % 2 ^ 32 = Layout.bytesToNat (Memory.natBytes c.num 4) := by
    rw [pb.opWord, BitVec.toNat_ofNat, bits, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact word_mod32 bits w32 nLt
  obtain ⟨fst₂, out₂⟩ :=
    FreshPhase.of_sext32 (ctx := c.ws.lower.arg.invCtx.run.flat) (a := c.ws.mid) (b := c.ws.mid)
      (fst := c.ws.fstMid) (dst := c.ws.mid.nextSlot) (op := c.op) bits (Nat.le_refl _)
      (Alloc.Grows.refl _)
  refine
    ⟨fst₂, by
      rw [← hCode, hT]
      exact pb.srcIn.found.reach.seq out₂.reaches,
      pb.srcIn.found.fresh.trans (out₂.fresh.mono pb.srcIn.growsSlots),
      below_singleton hOps fun k hSlot => by
        cases hSlot
        rw [← hAfter, hA₁, hT]
        exact Nat.lt_succ_self _,
      ?_⟩
  rw [pb.tyEq, pb.valEq, hCCall, hSize, ← hOps]
  refine ⟨Memory.natBytes c.num 4, by simp [Ty.encode, pb.numLt, sBytes], rfl, ?_⟩
  have hW64 : c.ws.lower.arg.width = .w64 := by
    cases h : c.ws.lower.arg.width
    simp [h] at bits
    subst bits
    rfl
  simp only [List.map_cons, List.map_nil, Operand.eval_slot, hT, out₂.post, hOpMod, and_true,
    Ty.scalar.injEq, w32, hW64, show Width.w64.bits = 64 from rfl, ↓reduceIte]

/-- Completes a 64-bit word-held `i32` scalar argument passed to a Millipede callee via masking. -/
private theorem argWords_word_scalar_i32 {c : WordScalarCtx} (p : WordScalar64 c)
    (hI32 : c.scalar = .i32) (hCCallF : c.ws.lower.cCall = false)
    (rest :
      (do
            let t ← freshSlot
            pure
                (Flat.Stmt.seq c.ws.srcCode (.bin t .band c.op (.imm u32Mask)),
                  [Flat.Operand.slot t]))
          c.ws.mid =
        .ok ((c.ws.lower.code, c.ws.lower.ops), c.ws.lower.after)) :
    ∃ fst',
      ArgsWordsOut c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.alloc c.ws.lower.after
        c.ws.lower.code c.ws.lower.ops c.ws.lower.arg.invCtx.flatState fst'
        (ArgHolds c.ws.lower.arg.width
          (homeIn c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.scope) c.ws.lower.cCall
          (.word c.ws.size) c.ws.lower.arg.ty c.ws.lower.arg.val) := by
  have bits := p.bits64
  have pb := p.base
  obtain ⟨_, a₁, hBind⟩ := simBind_ok rest
  obtain ⟨hT, hA₁⟩ := freshSlot_ok.1 hBind.1
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have nLt : c.num < 2 ^ 32 := by simpa [hI32, Scalar.size] using pb.numLt
  let fst₂ : Flat.State c.ws.lower.arg.width.bits :=
    { c.ws.fstMid with
      frame :=
        c.ws.fstMid.frame.set c.ws.mid.nextSlot
          (Flat.BinOp.eval .band (c.op.eval c.ws.fstMid.frame)
            (BitVec.ofNat c.ws.lower.arg.width.bits u32Mask)) }
  refine
    ⟨fst₂, by
      rw [← hCode, hT]
      exact pb.srcIn.found.reach.seq (Reaches.bin c.ws.fstMid c.ws.mid.nextSlot .band c.op _),
      pb.srcIn.found.fresh.trans (OnlyFresh.set pb.srcIn.growsSlots _),
      below_singleton hOps fun k hSlot => by
        cases hSlot
        rw [← hAfter, hA₁, hT]
        exact Nat.lt_succ_self _,
      ?_⟩
  rw [pb.tyEq, pb.valEq, hCCallF, hI32, ← hOps]
  refine
    ⟨Memory.natBytes c.num 4, by
      have hNum : c.num < Scalar.i32.size c.ws.lower.arg.width := by simpa [hI32] using pb.numLt
      simp [Ty.encode, hNum, Scalar.bytes], by
      simpa [pb.tyEq, hI32, Ty.size, Ty.shape, Scalar.bytes] using pb.srcIn.clsWord.sizeEq, ?_⟩
  simp only [fst₂, List.map_cons, List.map_nil, Operand.eval_slot, Frame.set_slots, ↓reduceIte,
    Flat.BinOp.eval, pb.opWord, List.cons.injEq, and_true, Layout.bytesToNat_natBytes,
    BitVec.toNat_and, BitVec.toNat_ofNat, bits, u32Mask, hT, hI32]
  rw [Nat.mod_eq_of_lt (a := 2 ^ 32 - 1) (by decide), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), word_mod32 bits (.inl rfl) nLt]
  simp [show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt]

/-- Completes a word-held scalar argument passed unchanged without sign extension or masking. -/
private theorem argWords_word_scalar_keep {c : WordScalarCtx} (p : WordScalarProps c)
    (pureOk :
      (pure (c.ws.srcCode, [c.op]) : M _) c.ws.mid =
        .ok ((c.ws.lower.code, c.ws.lower.ops), c.ws.lower.after))
    (wordEq :
      (c.op.eval c.ws.fstMid.frame).toNat =
        Layout.bytesToNat (Memory.natBytes c.num (c.scalar.bytes c.ws.lower.arg.width)))
    (noSext :
      ¬(c.ws.lower.arg.width.bits = 64 ∧
          c.ws.lower.cCall = true ∧ (c.scalar = .i32 ∨ c.scalar = .u32))) :
    ∃ fst',
      ArgsWordsOut c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.alloc c.ws.lower.after
        c.ws.lower.code c.ws.lower.ops c.ws.lower.arg.invCtx.flatState fst'
        (ArgHolds c.ws.lower.arg.width
          (homeIn c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.scope) c.ws.lower.cCall
          (.word c.ws.size) c.ws.lower.arg.ty c.ws.lower.arg.val) := by
  obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by simpa only [M.pure_ok, Prod.mk.injEq] using pureOk
  refine
    ⟨c.ws.fstMid, by simpa [← hCode] using p.srcIn.found.reach, p.srcIn.found.fresh,
      below_singleton hOps fun k hSlot => by
        rw [← hAfter]
        exact p.srcIn.found.below k (by simp [p.srcEq, hSlot, srcSlots]),
      ?_⟩
  rw [p.tyEq, p.valEq, ← hOps]
  refine
    ⟨Memory.natBytes c.num (c.scalar.bytes c.ws.lower.arg.width), by simp [Ty.encode, p.numLt], by
      simpa [p.tyEq, Ty.size, Ty.shape] using p.srcIn.clsWord.sizeEq, ?_⟩
  simp only [List.map_cons, List.map_nil, wordEq, List.cons.injEq, and_true]
  split
  · next hc => exact absurd ⟨hc.1, hc.2.1, by simpa using hc.2.2⟩ noSext
  · rfl

/-- Completes a word-held scalar argument on both 32-bit and 64-bit targets. -/
private theorem argWords_word_scalar {c : WordScalarCtx} (p : WordScalarProps c)
    (rest :
      (if c.ws.lower.arg.invCtx.scope.width.bits = 64 then
            if c.ws.lower.cCall && isWord32 (.scalar c.scalar) then do
              let t ← freshSlot
              pure (Flat.Stmt.seq c.ws.srcCode (sext32 t c.op), [Flat.Operand.slot t])
            else
              if Ty.scalar c.scalar = Ty.scalar .i32 then do
                let t ← freshSlot
                pure
                    (Flat.Stmt.seq c.ws.srcCode (.bin t .band c.op (.imm u32Mask)),
                      [Flat.Operand.slot t])
              else pure (c.ws.srcCode, [c.op])
          else pure (c.ws.srcCode, [c.op]))
          c.ws.mid =
        .ok ((c.ws.lower.code, c.ws.lower.ops), c.ws.lower.after)) :
    ∃ fst',
      ArgsWordsOut c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.alloc c.ws.lower.after
        c.ws.lower.code c.ws.lower.ops c.ws.lower.arg.invCtx.flatState fst'
        (ArgHolds c.ws.lower.arg.width
          (homeIn c.ws.lower.arg.invCtx.run c.ws.lower.arg.invCtx.scope) c.ws.lower.cCall
          (.word c.ws.size) c.ws.lower.arg.ty c.ws.lower.arg.val) := by
  have hNumLtBytes : c.num < 256 ^ c.scalar.bytes c.ws.lower.arg.width :=
    Nat.lt_of_lt_of_le p.numLt (Layout.scalar_size_le c.ws.lower.arg.width c.scalar)
  rcases c.ws.lower.arg.width.valid with bits | bits
  · have not64 : c.ws.lower.arg.invCtx.scope.width.bits ≠ 64 := by
      rw [p.srcIn.start.inv.scopeWidth, bits]
      omega
    have nLtW : c.num < 2 ^ c.ws.lower.arg.width.bits := by
      have small := p.small
      have numLt := p.numLt
      rw [show c.ws.lower.arg.width.bytes = 4 by simp [Width.bytes, bits]] at small
      rw [bits]
      cases hS : c.scalar <;> simp [hS, Scalar.size, Scalar.bytes, bits] at small numLt ⊢ <;> omega
    have sw : c.scalar.word c.ws.lower.arg.width c.num = c.num := by
      cases c.scalar <;> simp [Scalar.word, bits]
    exact
      argWords_word_scalar_keep p (by simpa only [not64, ↓reduceIte] using rest)
        (by
          simp [p.opWord, sw, Nat.mod_eq_of_lt nLtW, Layout.bytesToNat_natBytes,
            Nat.mod_eq_of_lt hNumLtBytes])
        (by omega)
  · by_cases wc : c.ws.lower.cCall = true ∧ (c.scalar = .i32 ∨ c.scalar = .u32)
    · have isW : isWord32 (.scalar c.scalar) = true := isWord32_iff.2 (wc.2.imp (by simp) (by simp))
      simp only [p.srcIn.start.inv.scopeWidth, bits, wc.1, isW, Bool.and_self, ↓reduceIte] at rest
      exact argWords_word_scalar_sext ⟨p, bits⟩ wc.1 wc.2 rest
    · have condF : (c.ws.lower.cCall && isWord32 (.scalar c.scalar)) = false :=
        isWord32_and_false (by simpa [Ty.scalar.injEq] using wc)
      by_cases i32 : c.scalar = .i32
      · have hCCallF : c.ws.lower.cCall = false := by
          cases hcc : c.ws.lower.cCall
          · rfl
          · exact absurd ⟨hcc, .inl i32⟩ wc
        simp only [p.srcIn.start.inv.scopeWidth, bits, hCCallF, i32, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at rest
        exact argWords_word_scalar_i32 ⟨p, bits⟩ i32 hCCallF rest
      · have nLt64 : c.num < 2 ^ 64 := Nat.lt_of_lt_of_le p.numLt (Scalar.size_le_64 bits c.scalar)
        exact
          argWords_word_scalar_keep p
            (by
              simpa only [p.srcIn.start.inv.scopeWidth, bits, condF, Bool.false_eq_true,
                show ¬(Ty.scalar c.scalar = .scalar .i32) by simpa using i32, ↓reduceIte] using
                rest)
            (by
              simp [p.opWord, bits, Scalar.word_of_ne c.ws.lower.arg.width i32,
                Nat.mod_eq_of_lt nLt64, Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hNumLtBytes])
            (fun h => wc h.2)

/-- Outcome of reading a memory-backed `.word` argument via `bytesToWord`. This is proof-only
evidence. -/
private structure WordMemReadOut (ws : WordSrcState) (readStmt : Flat.Stmt) (a₂ : Alloc)
    (fst₂ : Flat.State ws.lower.arg.width.bits) (bytes : List UInt8) : Prop where
  /-- `bytes` encode the argument value -/
  enc : ws.lower.arg.ty.encode ws.lower.arg.width ws.lower.arg.val = some bytes
  /-- `bytes` have length `ws.size` -/
  len : bytes.length = ws.size
  /-- `bytesToWord` reaches `fst₂` -/
  reach : Reaches ws.lower.arg.invCtx.run.flat readStmt ws.fstMid fst₂
  /-- only temporaries above `ws.mid` changed -/
  fresh : OnlyFresh ws.mid ws.fstMid fst₂
  /-- destination slot lies below `a₂.nextSlot` -/
  nextLt : ws.mid.nextSlot < a₂.nextSlot
  /-- destination slot holds `Layout.bytesToNat bytes` -/
  slotEq :
    fst₂.frame.slots ws.mid.nextSlot =
      BitVec.ofNat ws.lower.arg.width.bits (Layout.bytesToNat bytes)

/-- Executes `bytesToWord` on a memory-backed `.word` argument. -/
private theorem argWords_word_mem_read {ws : WordSrcState} {slot : Nat}
    {readRes : Flat.Stmt × Alloc} (inp : WordSrcIn ws) (hSrc : ws.src = .mem slot 0)
    (readOk :
      bytesToWord ws.lower.arg.invCtx.scope.width.bytes ws.size slot 0 ws.mid.nextSlot
          { ws.mid with nextSlot := ws.mid.nextSlot + 1 } =
        .ok readRes) :
    ∃ fst₂ bytes, WordMemReadOut ws readRes.1 readRes.2 fst₂ bytes := by
  have hHolds := inp.found.holds
  rw [hSrc] at hHolds
  obtain ⟨bytes, mv⟩ :=
    srcAt_mem_view (env :=
      ⟨homeIn ws.lower.arg.invCtx.run ws.lower.arg.invCtx.scope, ws.fstMid, ws.lower.arg.ty,
        ws.lower.arg.val⟩)
      (slot := slot) (off := 0) hHolds
  have encIn := mv.encoded
  have len : bytes.length = ws.size := by
    rw [← inp.clsWord.sizeEq]
    exact Ty.encodeIn_length ws.lower.arg.width _ _ _ bytes encIn
  have enc : ws.lower.arg.ty.encode ws.lower.arg.width ws.lower.arg.val = some bytes := by
    rwa [Ty.encodeIn_eq ws.lower.arg.width _ _ inp.clsWord.noRef] at encIn
  have fits := mv.fits
  have readable := mv.readable
  have readM := mv.readMem
  simp only [len, Nat.add_zero] at fits readable readM
  have tBelow : slot < ws.mid.nextSlot := inp.found.below slot (by simp [hSrc, srcSlots])
  have wb := width_bytes_eq ws.lower.arg.width
  obtain ⟨fst₂, rRead⟩ :=
    FreshPhase.of_bytesToWord (ctx := ws.lower.arg.invCtx.run.flat) (stF := ws.fstMid)
      (by simpa [inp.start.inv.scopeWidth, wb] using readOk)
      { bits := ws.lower.arg.width.valid, srcBelow := Nat.lt_succ_of_lt tBelow,
        dstBelow := Nat.lt_succ_self ws.mid.nextSlot, apart := by omega, small := inp.clsWord.small,
        fits := by
          rcases Nat.eq_zero_or_pos ws.size with zero | pos
          · have hLt := (ws.fstMid.frame.slots slot).isLt
            omega
          · have hFit := fits pos
            omega
        readable }
  have hNext : ws.mid.nextSlot < readRes.2.nextSlot := by
    have := rRead.post.1
    omega
  refine ⟨fst₂, bytes, enc, len, rRead.reaches, rRead.fresh, hNext, ?_⟩
  simpa only [Nat.add_zero, readM] using rRead.post.2

/-- Completes a memory-backed `.word size` argument loaded via `bytesToWord`, with optional
64-bit C-call sign extension. -/
private theorem argWords_word_mem {ws : WordSrcState} {slot : Nat} (inp : WordSrcIn ws)
    (hSrc : ws.src = .mem slot 0)
    (rest :
      (do
            let t ← freshSlot
            let read ← bytesToWord ws.lower.arg.invCtx.scope.width.bytes ws.size slot 0 t
            if
                ws.lower.arg.invCtx.scope.width.bits = 64 && ws.lower.cCall &&
                  isWord32 ws.lower.arg.ty then
              pure
                  (Flat.Stmt.seq ws.srcCode (Flat.Stmt.seq read (sext32 t (.slot t))),
                    [Flat.Operand.slot t])
            else
              pure (Flat.Stmt.seq ws.srcCode read, [Flat.Operand.slot t]))
          ws.mid =
        .ok ((ws.lower.code, ws.lower.ops), ws.lower.after)) :
    ∃ fst',
      ArgsWordsOut ws.lower.arg.invCtx.run ws.lower.arg.invCtx.alloc ws.lower.after ws.lower.code
        ws.lower.ops ws.lower.arg.invCtx.flatState fst'
        (ArgHolds ws.lower.arg.width (homeIn ws.lower.arg.invCtx.run ws.lower.arg.invCtx.scope)
          ws.lower.cCall (.word ws.size) ws.lower.arg.ty ws.lower.arg.val) := by
  obtain ⟨_, a₁, h1⟩ := simBind_ok rest
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨readStmt, a₂, h2⟩ := simBind_ok h1.2
  obtain ⟨fst₂, bytes, ro⟩ := argWords_word_mem_read (readRes := (readStmt, a₂)) inp hSrc h2.1
  by_cases wc :
    ws.lower.arg.width.bits = 64 ∧
      ws.lower.cCall = true ∧ (ws.lower.arg.ty = .scalar .i32 ∨ ws.lower.arg.ty = .scalar .u32)
  · obtain ⟨bits, hCCall, w32⟩ := wc
    have isW : isWord32 ws.lower.arg.ty = true := isWord32_iff.2 w32
    obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
      simpa only [inp.start.inv.scopeWidth, bits, hCCall, isW, decide_true, Bool.and_self,
        ↓reduceIte, M.pure_ok, Prod.mk.injEq] using h2.2
    have hSize : ws.size = 4 := by
      rcases w32 with h | h <;>
        simpa [h, Ty.size, Ty.shape, Scalar.bytes, bits] using inp.clsWord.sizeEq.symm
    have lt32 : Layout.bytesToNat bytes < 2 ^ 32 := by
      simpa [ro.len, hSize, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt bytes
    obtain ⟨fst₃, out₃⟩ :=
      FreshPhase.of_sext32 (ctx := ws.lower.arg.invCtx.run.flat) (a := ws.mid) (b := ws.mid) (fst :=
        fst₂) (dst := ws.mid.nextSlot) (op := .slot ws.mid.nextSlot) bits (Nat.le_refl _)
        (Alloc.Grows.refl _)
    have hW64 : ws.lower.arg.width = .w64 := by
      cases h : ws.lower.arg.width
      simp [h] at bits
      subst bits
      rfl
    refine
      ⟨fst₃, by simpa [← hCode] using inp.found.reach.seq (ro.reach.seq out₃.reaches),
        inp.found.fresh.trans ((ro.fresh.trans out₃.fresh).mono inp.growsSlots),
        below_singleton hOps fun _ hSlot => by
          simpa [Flat.Operand.slot.inj hSlot, ← hAfter] using ro.nextLt,
        ?_⟩
    rw [hCCall, hSize, ← hOps]
    refine ⟨bytes, ro.enc, by rw [ro.len, hSize], ?_⟩
    simp [Operand.eval_slot, out₃.post, ro.slotEq, w32, hW64, show Width.w64.bits = 64 from rfl,
      Nat.mod_eq_of_lt (show Layout.bytesToNat bytes < 2 ^ 64 by omega), Nat.mod_eq_of_lt lt32]
  · have condF :
      (ws.lower.arg.invCtx.scope.width.bits = 64 && ws.lower.cCall && isWord32 ws.lower.arg.ty) =
        false := by
      rw [inp.start.inv.scopeWidth]
      by_cases b64 : ws.lower.arg.width.bits = 64
      · simpa [b64] using isWord32_and_false fun h => wc ⟨b64, h⟩
      · simp [b64]
    obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
      simpa only [condF, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] using h2.2
    have ltW : Layout.bytesToNat bytes < 2 ^ ws.lower.arg.width.bits := by
      have hlt := bytesToNat_lt bytes
      have wbBits := abi_width_bits ws.lower.arg.width
      have hSmall := inp.clsWord.small
      rw [ro.len, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    refine
      ⟨fst₂, by simpa [← hCode] using inp.found.reach.seq ro.reach,
        inp.found.fresh.trans (ro.fresh.mono inp.growsSlots),
        below_singleton hOps fun _ hSlot => by
          simpa [Flat.Operand.slot.inj hSlot, ← hAfter] using ro.nextLt,
        ?_⟩
    rw [← hOps]
    refine ⟨bytes, ro.enc, ro.len, ?_⟩
    simp [wc, ro.slotEq, Nat.mod_eq_of_lt ltW]

/-- A `.word size` argument produces `ArgsWordsOut`. -/
private theorem argWords_word {l : ArgLowerCtx} {size : Nat} (start : ArgStart l.arg)
    (clsWord : ParamClassWord l.arg.width l.arg.ty l.cls size)
    (lowered :
      argWords l.arg.invCtx.scope l.cCall l.cls l.arg.atom l.arg.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.after l.code l.ops l.arg.invCtx.flatState
        fst'
        (ArgHolds l.arg.width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  rw [clsWord.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain ⟨_, agrees, typed⟩ := start.agrees
  have hTy : ty' = l.arg.ty :=
    atomSrc_typed agrees ⟨l.arg.atom, l.arg.ty, l.arg.invCtx.alloc, mid, srcCode, src, ty'⟩ typed
      hBind.1
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have grows := simGrows_atomSrc hBind.1
  have wsIn : WordSrcIn ⟨l, size, srcCode, src, mid, fst₁⟩ :=
    ⟨start, ⟨rfl, clsWord.noRef, clsWord.sizeEq, clsWord.small, clsWord.byVal⟩, found, grows.slots⟩
  cases src with
  | word
    op =>
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env :=
        ⟨homeIn l.arg.invCtx.run l.arg.invCtx.scope, fst₁, l.arg.ty, l.arg.val⟩) (op := op)
        found.holds
    have word := sv.wordVal
    cases hTyC : l.arg.ty with
    | scalar s =>
      rw [hTyC] at word
      cases hValC : l.arg.val with
      | scalar s' n =>
        have hAdmits := sv.admits
        rw [hTyC, hValC] at hAdmits
        simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAdmits
        obtain ⟨rfl, numLt⟩ := hAdmits
        have small : s.bytes l.arg.width ≤ l.arg.width.bytes := by
          have h1 := clsWord.sizeEq
          have h2 := clsWord.small
          simp [hTyC, Ty.size, Ty.shape] at h1
          omega
        have hwEq : s.word l.arg.width n = w := by simpa [hValC, wordOf, small] using word
        have opWord := sv.opWord
        rw [← hwEq] at opWord
        simpa only [hTyC, hValC] using
          argWords_word_scalar (c := ⟨⟨l, size, srcCode, .word op, mid, fst₁⟩, s, n, op⟩)
            ⟨wsIn, rfl, hTyC, hValC, small, numLt, opWord⟩ (by simpa only [hTyC] using hBind.2)
      | _ =>
        rw [hValC] at word
        simp [wordOf] at word
    | ref _ _ =>
      have hByVal := clsWord.byVal
      simp [hTyC, Ty.isByRef] at hByVal
    | _ =>
      rw [hTyC] at word
      cases l.arg.val <;> simp [wordOf] at word
  | mem t o =>
    have hZero : o = 0 := atomSrc_mem_zero (ctx := l.arg) hBind.1
    subst hZero
    exact argWords_word_mem wsIn rfl hBind.2
  | none
  | pair _
  | wide _ _ => cases hBind.2

/-- An argument typed as a wide scalar evaluates to a valid scalar value of that type. -/
private theorem argWords_wide_val {ctx : ArgCtx} {s : Scalar} (start : ArgStart ctx)
    (wide : ParamClassWide ctx.width ctx.ty s) :
    ∃ n, ctx.val = .scalar s n ∧ n < s.size ctx.width := by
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
      simp only [hv, hc, List.getElem?_map, Option.map_none, Option.map_some,
        reduceCtorEq] at typed same
    rename_i var cvar
    have hvty : var.ty = .scalar s := (Option.some.inj same.symm).trans (Except.ok.inj typed)
    have hholds :=
      start.inv.cells.2 idx _ ctx.val (cellsOf_var hv)
        (by simpa [hAtom, Atom.eval] using start.value)
    cases hv_home : var.home with
    | none => simp [varCell, hv_home, hvty, Holds] at hholds
    | slot
      _ =>
      cases hVal : ctx.val <;>
        simp [varCell, hv_home, hvty, hVal, Lower.Ty.isWide, wide.wide, Holds, Ty.admits] at hholds
      obtain ⟨rfl, hLt, -⟩ := hholds
      exact ⟨_, rfl, hLt.2⟩
    | frame _ =>
      cases hVal : ctx.val with
      | scalar s' val =>
        simp [varCell, hv_home, hvty, hVal, Holds] at hholds
        obtain ⟨_, enc, -⟩ := hholds
        rw [Ty.encodeIn_eq ctx.width _ (.scalar s) rfl] at enc
        simp only [Ty.encode, Option.ite_none_right_eq_some] at enc
        obtain ⟨⟨rfl, nLt⟩, _⟩ := enc
        exact ⟨val, rfl, nLt⟩
      | _ =>
        simp [varCell, hv_home, hvty, hVal, Holds] at hholds
        obtain ⟨_, enc, -⟩ := hholds
        simp [Ty.encodeIn, Ty.encode] at enc

/-- A `.wide` argument produces `ArgsWordsOut` on 32-bit targets. -/
private theorem argWords_wide {l : ArgLowerCtx} {s : Scalar} (start : ArgStart l.arg)
    (clsEq : l.cls = .wide) (wide : ParamClassWide l.arg.width l.arg.ty s)
    (lowered :
      argWords l.arg.invCtx.scope l.cCall l.cls l.arg.atom l.arg.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.after l.code l.ops l.arg.invCtx.flatState
        fst'
        (ArgHolds l.arg.width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  cases l with
  | mk arg cCall cls code ops after =>
    cases arg with
    | mk w invCtx atom ty val =>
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
            Nat.mod_eq_of_lt
              (Nat.div_lt_of_lt_mul (show n < 2 ^ Width.w32.bits * 2 ^ 32 from nLt64))
        exact
          ⟨by rw [hLoNat, Nat.mod_mod], by
            rw [hHiNat, Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)]⟩

/-- A `.ref` argument produces `ArgsWordsOut`. -/
private theorem argWords_ref {l : ArgLowerCtx} {ex : Bool} {target : Ty} (start : ArgStart l.arg)
    (clsRef : ParamClassRef l.arg.ty l.cls ex target)
    (lowered :
      argWords l.arg.invCtx.scope l.cCall l.cls l.arg.atom l.arg.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.after l.code l.ops l.arg.invCtx.flatState
        fst'
        (ArgHolds l.arg.width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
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
      start (by simp [clsRef.tyEq, Ty.isWord]) hBind.1
  obtain ⟨w, word, opWord⟩ := opOut.word
  refine
    ⟨fst₁, by
      rw [← hCode]
      exact opOut.reach, opOut.fresh, ?_, ?_⟩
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

/-- A `.slice` argument produces `ArgsWordsOut`. -/
private theorem argWords_slice {l : ArgLowerCtx} {ex : Bool} {elem : Ty} (start : ArgStart l.arg)
    (clsSlice : ParamClassSlice l.arg.ty l.cls ex elem)
    (lowered :
      argWords l.arg.invCtx.scope l.cCall l.cls l.arg.atom l.arg.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.after l.code l.ops l.arg.invCtx.flatState
        fst'
        (ArgHolds l.arg.width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  rw [clsSlice.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain ⟨_, agrees, typed⟩ := start.agrees
  have hTy : ty' = l.arg.ty :=
    atomSrc_typed agrees ⟨l.arg.atom, l.arg.ty, l.arg.invCtx.alloc, mid, srcCode, src, ty'⟩ typed
      hBind.1
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  cases src with
  | pair f =>
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    have holds := found.holds
    rw [clsSlice.tyEq] at holds
    cases hVal : l.arg.val with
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
        have hSmall : len < 2 ^ l.arg.width.bits := by grind
        have hLo :
          fst₁.frame.slots f =
            BitVec.ofNat l.arg.width.bits (home.addr + startIdx * elem.size l.arg.width) := by
          grind
        have hHi : fst₁.frame.slots (f + 1) = BitVec.ofNat l.arg.width.bits len := by grind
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
private theorem argWords_holds {l : ArgLowerCtx} {i : Nat} (start : ArgStart l.arg)
    (classOk : ParamClass.ofTy l.arg.width i l.arg.ty = .ok l.cls)
    (lowered :
      argWords l.arg.invCtx.scope l.cCall l.cls l.arg.atom l.arg.invCtx.alloc =
        .ok ((l.code, l.ops), l.after)) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.after l.code l.ops l.arg.invCtx.flatState
        fst'
        (ArgHolds l.arg.width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · rw [hCls] at lowered ⊢
    obtain ⟨hPair, _⟩ := M.pure_ok.1 lowered
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    refine
      ⟨l.arg.invCtx.flatState, by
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
        argWords_holds (l := ⟨⟨width, ⟨run, scope, alloc, st, fst⟩, a, t, v⟩, cCall, c, c₁, ws, a₁⟩)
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

/-- Context for `paramView_holds` and its reference and slice cases. This is data. -/
private structure ParamViewCtx where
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
private theorem paramView_ref {q : ParamViewCtx} {ex : Bool} {target : Ty}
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
    obtain ⟨hty, w, hWords⟩ := hRest
    rw [hWords]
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
private structure SliceTargetView (q : ParamViewCtx) (ex : Bool) (elem : Ty) (d : SliceTargetData) :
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
private theorem sliceTarget_view {q : ParamViewCtx} {ex : Bool} {elem : Ty}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (clsSlice : ParamClassSlice q.ty q.cls ex elem)
    (h : ArgHolds q.width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ d : SliceTargetData, SliceTargetView q ex elem d := by
  rw [clsSlice.clsEq, clsSlice.tyEq] at h
  cases hVal : q.val with
  | slice array start len =>
    rw [hVal] at h
    obtain ⟨home, count, hSlice⟩ := h
    obtain ⟨hh, hty, hRest⟩ := hSlice
    obtain ⟨fit, w, hRest₂⟩ := hRest
    obtain ⟨_, hWords⟩ := hRest₂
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
private theorem paramView_slice {q : ParamViewCtx} {ex : Bool} {elem : Ty}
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
private theorem paramView_holds {q : ParamViewCtx} {i : Nat}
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
  /-- first Core span and exclusivity flag -/
  first : Borrow.NoAlias.Span × Bool
  /-- second Core span and exclusivity flag -/
  second : Borrow.NoAlias.Span × Bool
  /-- resolved Flat span for `first` -/
  flatA : Span
  /-- resolved Flat span for `second` -/
  flatB : Span

/-- Proof obligations for `spanIn_apart`. This is proof-only evidence. -/
private structure SpanApartIn (s : SpanPair) : Prop where
  /-- state invariant holds -/
  inv : Inv s.invCtx.run s.invCtx.scope s.invCtx.alloc s.invCtx.state s.invCtx.flatState
  /-- `first` maps to `flatA` -/
  mapA : spanIn s.width (homeIn s.invCtx.run s.invCtx.scope) s.first.2 s.first.1 = some s.flatA
  /-- `second` maps to `flatB` -/
  mapB : spanIn s.width (homeIn s.invCtx.run s.invCtx.scope) s.second.2 s.second.1 = some s.flatB
  /-- borrow-checker non-overlap guarantee -/
  noOverlap : (!(s.first.2 || s.second.2) || !s.first.1.overlaps s.second.1) = true
  /-- at least one span is exclusive -/
  exclusive : (s.first.2 || s.second.2) = true

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
private theorem spanIn_apart {s : SpanPair} (inp : SpanApartIn s) :
    s.flatA.disjoint s.flatB = true := by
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
    have fa : la + na ≤ 2 ^ s.width.bits :=
      (runAccess (q := ⟨s.width, s.invCtx, s.first.1.path, homeA, s.first.1.run, la, na⟩) inp.inv hA
          ra).fits
    have fb : lb + nb ≤ 2 ^ s.width.bits :=
      (runAccess (q := ⟨s.width, s.invCtx, s.second.1.path, homeB, s.second.1.run, lb, nb⟩) inp.inv
          hB rb).fits
    have noOverlap := inp.noOverlap
    have ex := inp.exclusive
    simp only [ex, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at noOverlap
    rcases Nat.eq_zero_or_pos na with rfl | pa
    · simp [Span.disjoint]
    rcases Nat.eq_zero_or_pos nb with rfl | pb
    · simp [Span.disjoint]
    simp only [Span.disjoint, Nat.mod_eq_of_lt (show la < 2 ^ s.width.bits by omega),
      Nat.mod_eq_of_lt (show lb < 2 ^ s.width.bits by omega), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    obtain ⟨tya, basa, cellSelA⟩ := homeIn_cell hA
    obtain ⟨tyb, basb, cellSelB⟩ := homeIn_cell hB
    by_cases same : s.first.1.path.root = s.second.1.path.root
    · have cellA := cellSelA.1
      rw [same, cellSelB.1] at cellA
      obtain ⟨rfl, rfl, -⟩ := by
        simpa only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] using cellA
      simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at noOverlap
      have hDisj :=
        SpanAt.apart (locA := ⟨s.first.1, la, na⟩) (locB := ⟨s.second.1, lb, nb⟩)
          ⟨⟨⟨_, _, cellSelA.2, ra⟩⟩, ⟨⟨_, _, cellSelB.2, rb⟩⟩, noOverlap⟩
      dsimp only at hDisj
      omega
    · obtain ⟨_, ia⟩ := cellAt_index cellSelA.1
      obtain ⟨_, ib⟩ := cellAt_index cellSelB.1
      have hSelA :=
        selAddr_within s.width s.first.1.path.sel tya basa homeA.addr homeA.ty cellSelA.2
      have hSelB :=
        selAddr_within s.width s.second.1.path.sel tyb basb homeB.addr homeB.ty cellSelB.2
      have hRunA := runIn_within ra
      have hRunB := runIn_within rb
      have exHome : (homeA.writable || homeB.writable) = true := by
        cases hEA : s.first.2 <;> cases hEB : s.second.2 <;> simp_all
      have hApart :=
        inp.inv.apart ((cellsOf s.invCtx.run s.invCtx.scope).length - 1 - s.first.1.path.root)
          ((cellsOf s.invCtx.run s.invCtx.scope).length - 1 - s.second.1.path.root) (by omega)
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
    exact spanIn_apart (s := ⟨width, c, p, q, S, T⟩) ⟨inv, hS, hT, no, by rwa [eS, eT] at ex⟩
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

/-- Context for one head-step of `writeBack_inv` on a reference or slice parameter. This is data. -/
private structure WriteBackHeadCtx where
  /-- target machine width -/
  width : Width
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

/-- Hypotheses for a single exclusive reference or slice write-back step. This is proof-only
evidence. -/
private structure WriteBackStepIn (h : WriteBackHeadCtx) : Prop where
  /-- state invariant before write-back -/
  inv : Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.st h.fst
  /-- head argument holds -/
  here :
    ArgHolds h.width (homeIn h.writeCtx.run h.writeCtx.scope) h.writeCtx.cCall h.cls h.ty h.val
      h.headWords
  /-- remaining arguments hold -/
  restOk : ArgsOk h.width (homeIn h.writeCtx.run h.writeCtx.scope) h.writeCtx.cCall h.tys h.vals
  /-- `finalsRepresent` holds for `h.ty :: h.tys` -/
  reps :
    finalsRepresent h.width h.writeCtx.calleeMem (h.ty :: h.tys)
        (argSpans h.width (homeIn h.writeCtx.run h.writeCtx.scope) (h.ty :: h.tys)
            (h.val :: h.vals) ++
          h.writeCtx.extra)
        h.finals =
      true
  /-- `State.writeBack` succeeds -/
  back : h.st.writeBack (h.ty :: h.tys) (h.val :: h.vals) h.finals = some h.stAfter
  /-- induction hypothesis on the tail `(h.tys, h.vals)` -/
  tailStep :
    ∀ {finals' : List Val} {st₁ : State} {F₁ : Flat.State h.width.bits},
      Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc st₁ F₁ →
        ArgsOk h.width (homeIn h.writeCtx.run h.writeCtx.scope) h.writeCtx.cCall h.tys h.vals →
        finalsRepresent h.width h.writeCtx.calleeMem h.tys
            (argSpans h.width (homeIn h.writeCtx.run h.writeCtx.scope) h.tys h.vals ++
              h.writeCtx.extra)
            finals' =
          true →
        st₁.writeBack h.tys h.vals finals' = some h.stAfter →
        Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.stAfter
          { F₁ with
            mem :=
              copyBack h.writeCtx.calleeMem
                (argSpans h.width (homeIn h.writeCtx.run h.writeCtx.scope) h.tys h.vals) F₁.mem }

/-- Reference-parameter head step for `writeBack_inv`. -/
private theorem writeBack_inv_ref {h : WriteBackHeadCtx} {ex : Bool} {target : Ty}
    (inp : WriteBackStepIn h) (clsRef : ParamClassRef h.ty h.cls ex target) :
    Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.stAfter
      { h.fst with
        mem :=
          copyBack h.writeCtx.calleeMem
            (argSpans h.width (homeIn h.writeCtx.run h.writeCtx.scope) (h.ty :: h.tys)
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
    obtain ⟨home, hRef⟩ := here
    obtain ⟨hh, htyEq, hRest⟩ := hRef
    obtain ⟨w, -⟩ := hRest
    have hr : runIn h.width home.ty home.addr none = some (home.addr, target.size h.width) := by
      simp [runIn, htyEq]
    have span :
      argSpan h.width (homeIn h.writeCtx.run h.writeCtx.scope) (.ref ex target) (.ref path) =
        some ⟨home.addr % 2 ^ h.width.bits, target.size h.width, ex⟩ := by
      simp only [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr, w,
        ↓reduceIte, Option.bind_some, Option.map_some]
    simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
      finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
    cases ex
    · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
        inp.tailStep inp.inv inp.restOk reps back
    have hWr : home.writable = true := by simpa using w
    cases hFin : h.finals with
    | nil => simp [hFin] at reps
    | cons final finals' =>
      simp only [hFin, ↓reduceIte, Bool.and_eq_true] at reps back ⊢
      obtain ⟨enc, reps⟩ := reps
      cases hEnc : Ty.encode h.width target final <;> simp [hEnc] at enc
      rename_i bytes
      cases hSet : h.st.writeArg (.ref path) final <;> simp [hSet] at back
      rename_i st₁
      obtain ⟨old, oldBytes, pv⟩ :=
        Inv.pathValue_view (ctx :=
          ⟨h.writeCtx.run, h.writeCtx.scope, h.writeCtx.alloc, h.st, h.fst⟩) inp.inv hh
      have oldEnc : Ty.encode h.width target old = some oldBytes := by
        simpa [htyEq, Ty.encodeIn_eq h.width _ _ clsRef.noRef] using pv.enc
      have lenNew := (Layout.roundTrip h.width _ _ _ hEnc).1
      have lenOld := (Layout.roundTrip h.width _ _ _ oldEnc).1
      obtain ⟨st₂, set₂, inv₂⟩ :=
        inp.inv.writePath (w := ⟨home.addr, old, final, [], oldBytes, bytes, []⟩)
          ⟨by simpa only [← htyEq, ← hWr] using hh, clsRef.noRef, pv.get, by simpa using oldEnc, by
            simpa using hEnc, show bytes.length = oldBytes.length by omega⟩
      simp only [State.writeArg] at hSet
      rw [hSet] at set₂
      cases set₂
      have acc :=
        runAccess (q :=
          ⟨h.width, ⟨h.writeCtx.run, h.writeCtx.scope, h.writeCtx.alloc, h.st, h.fst⟩, path, home,
            none, home.addr, target.size h.width⟩)
          inp.inv hh hr
      rw [acc.copyBack_write (by simpa [lenNew] using enc)]
      exact inp.tailStep (by simpa using inv₂) inp.restOk reps back
  | _ =>
    rw [hVal] at here
    exact here.elim

/-- Slice-parameter head step for `writeBack_inv`. -/
private theorem writeBack_inv_slice {h : WriteBackHeadCtx} {ex : Bool} {elem : Ty}
    (inp : WriteBackStepIn h) (clsSlice : ParamClassSlice h.ty h.cls ex elem) :
    Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.stAfter
      { h.fst with
        mem :=
          copyBack h.writeCtx.calleeMem
            (argSpans h.width (homeIn h.writeCtx.run h.writeCtx.scope) (h.ty :: h.tys)
              (h.val :: h.vals))
            h.fst.mem } := by
  let q : ParamViewCtx :=
    ⟨h.width, ⟨h.writeCtx.run, h.writeCtx.scope, h.writeCtx.alloc, h.st, h.fst⟩, h.writeCtx.cCall,
      h.cls, h.ty, h.val, h.headWords⟩
  obtain ⟨d, sv⟩ := sliceTarget_view (q := q) inp.inv clsSlice inp.here
  dsimp only [q] at sv
  have reps := inp.reps
  have back := inp.back
  have hVal : h.val = .slice d.array d.start d.len := sv.valEq
  rw [clsSlice.tyEq, hVal] at reps back ⊢
  simp only [argSpans, sv.spanOk, Option.toList_some, List.cons_append, List.nil_append,
    finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
  cases ex
  · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
      inp.tailStep inp.inv inp.restOk reps back
  have hWr : d.home.writable = true := by simpa using sv.writable
  cases hFin : h.finals with
  | nil => simp [hFin] at reps
  | cons final
    finals' =>
    cases final <;>
      simp only [hFin, ↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at reps back ⊢
    rename_i new
    obtain ⟨enc, reps⟩ := reps
    cases hEnc : Ty.encode h.width (.arr elem new.length) (.agg new) <;> simp [hEnc] at enc
    rename_i bytes
    cases hSet : h.st.writeArg (.slice d.array d.start d.len) (.agg new) <;> simp [hSet] at back
    rename_i st₁
    have noRefArr : Lower.Ty.holdsRef (.arr elem d.count) = false := by
      simpa [Lower.Ty.holdsRef] using clsSlice.noRef
    have hOld : d.old = .agg d.parts.elems := sv.runOut.oldEq
    have hBytes : d.oldBytes = d.parts.bLeft ++ d.parts.bMid ++ d.parts.bRight := sv.runOut.bytesEq
    have get := sv.pv.get
    have oldEnc := sv.oldEnc
    rw [hOld] at get oldEnc
    rw [hBytes] at oldEnc
    simp only [State.writeArg, get] at hSet
    split at hSet <;> try cases hSet
    next
      newLen =>
      have lenNew : bytes.length = d.len * elem.size h.width := by
        simpa [Ty.size, Ty.shape, newLen] using (Layout.roundTrip h.width _ _ _ hEnc).1
      obtain ⟨st₂, set₂, inv₂⟩ :=
        inp.inv.writePath (w :=
          ⟨d.home.addr, .agg d.parts.elems, _, d.parts.bLeft, d.parts.bMid, bytes, d.parts.bRight⟩)
          ⟨by simpa only [← sv.tyEq, ← hWr] using sv.homeOk, noRefArr, get, oldEnc,
            sv.runOut.replace new bytes newLen hEnc, by rw [lenNew, sv.runOut.lenMid]⟩
      rw [hSet] at set₂
      cases set₂
      rw [sv.acc.copyBack_write (by simpa [lenNew] using enc)]
      rw [sv.runOut.lenLeft] at inv₂
      exact inp.tailStep inv₂ inp.restOk reps back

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
    have stepIn :
      WriteBackStepIn ⟨width, ctx, ty, tys, v, vs, finals, st, st', F, c, ws.take c.wordCount⟩ :=
      ⟨inv, here, restOk, reps, back, fun {finals' st₁ F₁} => writeBack_inv tys vs finals'⟩
    rcases ofTy_class pc.headOk with ⟨-, rfl⟩ | ⟨_, clsWord⟩ | ⟨rfl, _, clsWide⟩ |
      ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
    · exact absurd rfl byRef
    · exact absurd clsWord.byVal byRef
    · exact absurd clsWide.byVal byRef
    · exact writeBack_inv_ref stepIn clsRef
    · exact writeBack_inv_slice stepIn clsSlice
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim
