module

public import Millipede.Compile.LowerSimLet

/-!
# The entry of a lowered function

A call of a lowered function starts its body from the words and memory the caller passes. This
file builds the run of such a call and the relation `Inv` at the start of its body. The run's
cells below the parameters are the targets of the reference and slice parameters, at the spans
the caller passed, `targetCells`, and `Inv` holds of them alone at entry, `Entry.Ok.baseInv`.
The code `lowerParams` gives runs once for each parameter, and each parameter is then bound by
`Inv.push` as a `let` binds its variable, `Entry.Ok.paramsInv`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The targets of a call's references and slices -/

/-- The cells of the targets of the reference and slice parameters, in parameter order, at the
spans the call passes. -/
@[expose]
public def targetCells : List Ty → List Val → List Span → List Cell
  | .ref _ target :: tys, _ :: vals, span :: spans =>
    ⟨target, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | .slice _ elem :: tys, .agg elems :: vals, span :: spans =>
    ⟨.arr elem elems.length, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | _ :: tys, _ :: vals, spans => targetCells tys vals spans
  | _, _, _ => []

/-- Invariant on the target cell of a reference or slice parameter, placing it at the passed span
below `2 ^ bits` with a reference-free encoded value. This is proof-only evidence. -/
public structure TargetOk (width : Width) (mem : Memory) (cell : Cell) (span : Span) (val : Val) :
    Prop where
  /-- the cell lies at the span -/
  place : cell.place = .mem span.addr
  /-- the cell may be written when the span is exclusive -/
  writable : cell.writable = span.exclusive
  /-- the cell's type holds no reference -/
  noRef : Ty.holdsRef cell.ty = false
  /-- the span is as long as the cell's type -/
  len : span.len = cell.ty.size width
  /-- the span holds the value's encoding and may be accessed as it says -/
  holds :
    ∃ bytes,
      cell.ty.encode width val = some bytes ∧ holdsBytes mem span.addr bytes span.exclusive = true
  /-- the span ends below `2 ^ bits` -/
  fits : span.addr + span.len ≤ 2 ^ width.bits

/-- `TargetOk` of each cell, span and value of three lists of one length. -/
@[expose]
public def TargetsOk (width : Width) (mem : Memory) : List Cell → List Span → List Val → Prop
  | [], [], [] => True
  | c :: cs, s :: ss, v :: vs => TargetOk width mem c s v ∧ TargetsOk width mem cs ss vs
  | _, _, _ => False

/-- A parameter not passed by reference passes no span. -/
private theorem paramView_span {width : Width} {mem : Memory} :
    ∀ {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat},
      ty.isByRef = false → (paramView width mem cls ty val words).span = none := by
  intro cls ty val words byRef
  unfold paramView
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | cases byRef

/-- A parameter not passed by reference adds no cell to the targets. -/
private theorem targetCells_plain {width : Width} {mem : Memory} :
    ∀ {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat} {tys : List Ty} {vals : List Val}
      {spans : List Span},
      ty.isByRef = false →
        targetCells (ty :: tys) (val :: vals)
            ((paramView width mem cls ty val words).span.toList ++ spans) =
          [] ++ targetCells tys vals spans := by
  intro cls ty val words tys vals spans byRef
  rw [paramView_span byRef]
  cases ty with
  | ref
  | slice => cases byRef
  | _ => rfl

/-- A parameter not passed by reference adds its value to the parameters' values and no target. -/
private theorem entryCells_plain {headTy : Ty} {tailTys : List Ty} {headVal : Val}
    {tailVals : List Val} :
    ∀ {nextLevel : Nat} {en : EntryCells},
      headTy.isByRef = false →
        entryCells (headTy :: tailTys) (headVal :: tailVals) nextLevel = some en →
        ∃ later,
          entryCells tailTys tailVals nextLevel = some later ∧
            en = ⟨headVal :: later.params, later.targets⟩ := by
  intro nextLevel en byRef h
  cases headTy <;> simp only [Ty.isByRef] at byRef h
  case ref | slice => cases byRef
  all_goals
    obtain ⟨later, hl, hEq⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
    exact ⟨later, hl, hEq.symm⟩

/-- A reference parameter adds its value as a target and a reference to its level. -/
private theorem entryCells_ref_step {ex : Bool} {target : Ty} {tailTys : List Ty} {headVal : Val} :
    ∀ {tailVals : List Val} {nextLevel : Nat} {en : EntryCells},
      entryCells (.ref ex target :: tailTys) (headVal :: tailVals) nextLevel = some en →
        ∃ later,
          entryCells tailTys tailVals (nextLevel + 1) = some later ∧
            en = ⟨.ref ⟨nextLevel, []⟩ :: later.params, headVal :: later.targets⟩ := by
  intro tailVals nextLevel en h
  obtain ⟨later, hl, hEq⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
  exact ⟨later, hl, hEq.symm⟩

/-- A slice parameter adds its aggregate as a target and a slice to its level. -/
private theorem entryCells_slice_step {ex : Bool} {target : Ty} {tailTys : List Ty}
    {headVal : Val} :
    ∀ {tailVals : List Val} {nextLevel : Nat} {en : EntryCells},
      entryCells (.slice ex target :: tailTys) (headVal :: tailVals) nextLevel = some en →
        ∃ elems later,
          (headVal = .agg elems ∧ entryCells tailTys tailVals (nextLevel + 1) = some later) ∧
            en =
              ⟨.slice ⟨nextLevel, []⟩ 0 elems.length :: later.params,
                .agg elems :: later.targets⟩ := by
  intro tailVals nextLevel en h
  cases headVal with
  | agg
    elems =>
    obtain ⟨later, hl, hEq⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
    exact ⟨elems, later, ⟨rfl, hl⟩, hEq.symm⟩
  | _ => simp only [entryCells, reduceCtorEq] at h

/-- Words that represent a parameter are as many as its class takes. -/
private theorem paramView_length {width : Width} {mem : Memory} :
    ∀ {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat},
      (paramView width mem cls ty val words).represents = true → words.length = cls.wordCount := by
  intro cls ty val words h
  unfold paramView at h
  split at h <;>
    first
    | rfl
    | cases h

/-- The classes of a list of parameters are the first one's and then the others'. -/
private theorem paramClasses_cons {width : Width} {index : Nat} {ty : Ty} {tys : List Ty}
    {classes : List ParamClass} (h : paramClasses width index (ty :: tys) = .ok classes) :
    ∃ head tail,
      classes = head :: tail ∧
        (ParamClass.ofTy width index ty = .ok head ∧
          paramClasses width (index + 1) tys = .ok tail) := by
  simp only [paramClasses] at h
  obtain ⟨head, hHead, hAfter⟩ := simExBind_ok h
  obtain ⟨tail, hRest, hPure⟩ := simExBind_ok hAfter
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨head, tail, hPure.symm, hHead, hRest⟩

/-- Target cell validity for a reference parameter in `targets_ok`. -/
private theorem targetOk_of_ref {width : Width} {mem : Memory} {ex : Bool} {target : Ty} :
    ∀ {val : Val} {words : List Nat} {index : Nat},
      ParamClass.ofTy width index (.ref ex target) = .ok .ref →
        (paramView width mem .ref (.ref ex target) val
              (words.take ParamClass.ref.wordCount)).represents =
          true →
        ∃ span,
          (paramView width mem .ref (.ref ex target) val
                  (words.take ParamClass.ref.wordCount)).span =
              some span ∧
            TargetOk width mem ⟨target, .mem span.addr, span.exclusive⟩ span val := by
  intro val words index hc here
  simp only [ParamClass.ofTy] at hc
  split at hc
  · cases hc
  · rename_i hnr
    cases hw : words with
    | nil => simp [hw, paramView, ParamClass.wordCount] at here
    | cons addr ws =>
      rw [hw] at here
      simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
      split at here
      · rename_i bytes henc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at here
        exact
          ⟨⟨addr, bytes.length, ex⟩, rfl,
            ⟨rfl, rfl, by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using hnr,
              (Layout.roundTrip width _ _ _ henc).1, ⟨bytes, henc, here.1⟩, here.2⟩⟩
      · cases here

/-- Target cell validity for a slice parameter in `targets_ok`. -/
private theorem targetOk_of_slice {width : Width} {mem : Memory} {ex : Bool} {elem : Ty} :
    ∀ {elems : List Val} {words : List Nat} {index : Nat},
      ParamClass.ofTy width index (.slice ex elem) = .ok .slice →
        (paramView width mem .slice (.slice ex elem) (.agg elems)
              (words.take ParamClass.slice.wordCount)).represents =
          true →
        ∃ span,
          (paramView width mem .slice (.slice ex elem) (.agg elems)
                  (words.take ParamClass.slice.wordCount)).span =
              some span ∧
            TargetOk width mem ⟨.arr elem elems.length, .mem span.addr, span.exclusive⟩ span
              (.agg elems) := by
  intro elems words index hc here
  simp only [ParamClass.ofTy] at hc
  split at hc
  · cases hc
  · rename_i hnr
    cases hw : words with
    | nil => simp [hw, paramView, ParamClass.wordCount] at here
    | cons addr restW =>
      cases restW with
      | nil => simp [hw, paramView, ParamClass.wordCount] at here
      | cons len ws =>
        rw [hw] at here
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
        split at here
        · rename_i bytes henc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at here
          obtain ⟨⟨_, hRead⟩, hFit⟩ := here
          exact
            ⟨⟨addr, bytes.length, ex⟩, rfl,
              ⟨rfl, rfl, by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using hnr,
                (Layout.roundTrip width _ _ _ henc).1, ⟨bytes, henc, hRead⟩, hFit⟩⟩
        · cases here

/-- The parameters of a call whose words represent its arguments pass spans at which their targets'
cells hold the targets' values, as `TargetOk` says. -/
private theorem targets_ok {width : Width} {mem : Memory} :
    ∀ {tys : List Ty} {vals : List Val} {classes : List ParamClass} {words : List Nat}
      {index next : Nat} {en : EntryCells},
      paramClasses width index tys = .ok classes →
        (argsView width mem classes tys vals words).represents = true →
        entryCells tys vals next = some en →
        TargetsOk width mem (targetCells tys vals (argsView width mem classes tys vals words).spans)
          (argsView width mem classes tys vals words).spans en.targets
  | [], [], classes, words, _, _, en, cls, rep, entry => by
    obtain rfl : en = ⟨[], []⟩ := by simpa [entryCells] using entry.symm
    obtain rfl : classes = [] := by simpa [paramClasses] using cls.symm
    cases words <;> simp only [argsView, targetCells, TargetsOk, Bool.false_eq_true] at rep ⊢
  | [], _ :: _, _, _, _, _, _, _, _, entry | _ :: _, [], _, _, _, _, _, _, _, entry => by
    simp [entryCells] at entry
  | ty :: tys, v :: vals, classes, words, index, next, en, cls, rep, entry => by
    obtain ⟨headCls, tailCls, hCons⟩ := paramClasses_cons cls
    have hClsEq := hCons.1
    subst hClsEq
    obtain ⟨hHeadOk, hTailOk⟩ := hCons.2
    simp only [argsView, Bool.and_eq_true] at rep ⊢
    obtain ⟨here, rest⟩ := rep
    cases byRef : ty.isByRef with
    | false =>
      obtain ⟨later, laterOk, rfl⟩ := entryCells_plain byRef entry
      rw [targetCells_plain byRef, paramView_span byRef]
      exact targets_ok (en := later) hTailOk rest laterOk
    | true =>
      cases ty <;> simp only [Ty.isByRef, Bool.false_eq_true] at byRef
      · rename_i ex target
        have hRef : headCls = .ref := by
          simp only [ParamClass.ofTy] at hHeadOk
          split at hHeadOk <;> cases hHeadOk
          rfl
        subst hRef
        obtain ⟨later, laterOk, rfl⟩ := entryCells_ref_step entry
        obtain ⟨span, hSpan, tok⟩ := targetOk_of_ref hHeadOk here
        rw [hSpan]
        exact ⟨tok, targets_ok hTailOk rest laterOk⟩
      · rename_i ex elem
        have hSl : headCls = .slice := by
          simp only [ParamClass.ofTy] at hHeadOk
          split at hHeadOk <;> cases hHeadOk
          rfl
        subst hSl
        obtain ⟨elems, later, hSlOut⟩ := entryCells_slice_step entry
        obtain ⟨hValEq, hLaterOk⟩ := hSlOut.1
        subst hValEq
        rw [hSlOut.2]
        obtain ⟨span, hSpan, tok⟩ := targetOk_of_slice hHeadOk here
        rw [hSpan]
        exact ⟨tok, targets_ok hTailOk rest hLaterOk⟩

/-- `TargetsOk` relates list lengths and provides a matching span and value for every cell. -/
private theorem targetsOk_view {width : Width} {mem : Memory} :
    ∀ {cs : List Cell} {ss : List Span} {vs : List Val},
      TargetsOk width mem cs ss vs →
        cs.length = vs.length ∧
          ss.length = vs.length ∧
          ∀ (idx : Nat) (cell : Cell),
            cs[idx]? = some cell →
              ∃ span val,
                (ss[idx]? = some span ∧ vs[idx]? = some val) ∧ TargetOk width mem cell span val
  | [], [], [], _ => ⟨rfl, rfl, fun _ _ h => by simp at h⟩
  | c :: cs, s :: ss, v :: vs, ⟨here, rest⟩ => by
    obtain ⟨hCLen, hSLen, hAt⟩ := targetsOk_view rest
    refine ⟨congrArg (· + 1) hCLen, congrArg (· + 1) hSLen, fun idx cell h => ?_⟩
    cases idx with
    | zero =>
      cases h
      exact ⟨s, v, ⟨rfl, rfl⟩, here⟩
    | succ idx => exact hAt idx cell h
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- A target's cell spans exactly the span its parameter passes. -/
private theorem TargetOk.span {width : Width} {mem : Memory} {cell : Cell} {span : Span} {val : Val}
    (h : TargetOk width mem cell span val) : cell.span width = some span := by
  simp only [Cell.span, h.place, h.writable, ← h.len]

/-- Two spans of a list whose exclusive spans are apart are apart when either is exclusive. -/
private theorem exclusiveApart_get {spans : List Span} (apart : exclusiveApart spans = true) :
    ∀ {idx1 idx2 : Nat} {span1 span2 : Span},
      idx1 ≠ idx2 →
        spans[idx1]? = some span1 →
        spans[idx2]? = some span2 →
        (span1.exclusive || span2.exclusive) = true → span1.disjoint span2 = true := by
  intro idx1 idx2 span1 span2 ne at1 at2 either
  simp only [exclusiveApart, List.all_eq_true, List.mem_range] at apart
  have hPair :=
    apart idx1 (List.getElem?_eq_some_iff.1 at1).1 idx2 (List.getElem?_eq_some_iff.1 at2).1
  simp only [List.getD_eq_getElem?_getD, at1, at2, Bool.or_eq_true] at hPair
  rcases hPair with h | h
  · cases hx : span1.exclusive <;> cases hy : span2.exclusive
    · simp only [hx, hy, Bool.false_or, Bool.false_eq_true] at either
    all_goals
      simp only [Option.getD_some, hx, hy, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, or_false, beq_iff_eq] at h
      exact absurd h ne
  · exact h

/-- The bytes of a target's span may be read, and written when the span is exclusive. -/
private theorem TargetOk.access {width : Width} {mem : Memory} {cell : Cell} {span : Span}
    {val : Val} (h : TargetOk width mem cell span val) :
    mem.readable span.addr span.len = true ∧
      (span.exclusive = true → mem.writable span.addr span.len = true) := by
  obtain ⟨bytes, enc, held⟩ := h.holds
  rw [h.len, ← (Layout.roundTrip width _ _ _ enc).1]
  simp only [holdsBytes, Bool.and_eq_true] at held
  cases hx : span.exclusive <;> simp only [hx, ↓reduceIte] at held
  · exact ⟨held.2, fun he => by cases he⟩
  · exact ⟨Memory.readable_of_writable held.2, fun _ => held.2⟩

/-- The cell at a level below the targets' count is a target's. -/
public theorem cellAt_targets {l r : List Cell} {k : Nat} (lt : k < r.length) :
    cellAt (l ++ r.reverse) k = r[k]? := by
  simp only [cellAt, List.length_append, List.length_reverse, show k < l.length + r.length by omega,
    ↓reduceIte, show l.length + r.length - 1 - k = l.length + (r.length - 1 - k) by omega,
    List.getElem?_append_right (by omega : l.length ≤ l.length + (r.length - 1 - k)),
    Nat.add_sub_cancel_left, List.getElem?_reverse (by omega : r.length - 1 - k < r.length)]
  congr 2
  omega

/-- Memory with one more region may read and write what it could. -/
private theorem access_cons {mem : Memory} {region : Region} {addr len : Nat} :
    let mem' : Memory := { mem with regions := region :: mem.regions }
    (mem.readable addr len = true → mem'.readable addr len = true) ∧
      (mem.writable addr len = true → mem'.writable addr len = true) := by
  simp +contextual [Memory.readable, Memory.writable]

/-! ## One call -/

/-- One call of a lowered function, bundling its contexts, lowering, data block, free stack,
convention, and caller arguments. This is data. -/
public structure Entry (width : Width) where
  /-- the Core context -/
  core : Core.Ctx
  /-- the Flat context -/
  flat : Flat.Ctx width.bits
  /-- the function -/
  fn : Core.Fn
  /-- its lowering -/
  flatFn : Flat.Fn
  /-- the address of the data block -/
  dataAddr : Nat
  /-- the free stack -/
  free : Nat → Bool
  /-- the function's convention -/
  conv : Convention
  /-- the Core arguments -/
  vals : List Val
  /-- the world at the call -/
  world : World
  /-- the argument words -/
  words : List Nat
  /-- the caller's memory -/
  mem : Memory

namespace Entry

variable {width : Width} (e : Entry width)

/-- What the call shows of its parameters. -/
@[expose]
public def args : ArgsView :=
  argsView width e.mem e.conv.params e.fn.sig.params e.vals (paramWords e.conv e.words)

/-- What the call shows. -/
@[expose]
public def view : CallView :=
  callView width e.fn.sig e.conv e.vals e.words e.mem

/-- The number of argument words of the hidden result pointer. -/
@[expose]
public def hiddenCount : Nat :=
  match e.conv.result with
  | .hidden _ => 1
  | _ => 0

/-- The run of the call. -/
@[expose]
public def run : Run width where
  core := e.core
  flat := e.flat
  dataAddr := e.dataAddr
  dataBytes := e.flatFn.dataBytes
  work := e.flatFn.work
  free := e.free
  entry := e.mem
  spans := e.view.spans
  targets := (targetCells e.fn.sig.params e.vals e.args.spans).reverse
  hidden := if e.hiddenCount = 1 then e.words.headD 0 else 0

/-- The scope at entry, before the parameters are bound. -/
@[expose]
public def scope : Scope :=
  { width, vars := [], inLoop := false, resultTy := e.fn.sig.result, result := e.conv.result,
    hiddenSlot := 0 }

/-- The Flat state at entry with the argument words in the initial slots and the data block as a
new region. -/
@[expose]
public def start : Flat.State width.bits where
  frame := Flat.Frame.entry (e.words.map (BitVec.ofNat width.bits)) e.dataAddr
  mem := { e.mem with regions := frameRegion e.dataAddr e.flatFn.dataBytes :: e.mem.regions }
  world := e.world
  cost := 0

/-- What a call that `Realises` speaks of assumes, with the function lowered and placed as
`Lower.Premises` says. This is proof-only evidence. -/
public structure Ok : Prop where
  /-- Core evaluates with the target's width -/
  coreWidth : e.core.width = width
  /-- the convention is the signature's -/
  conv : Convention.ofSig width e.fn.sig = .ok e.conv
  /-- the words fit in a machine word -/
  small : ∀ w ∈ e.words, w < 2 ^ width.bits
  /-- the words and memory represent the arguments -/
  represents : e.view.represents = true
  /-- no region of the caller's memory covers the free stack -/
  free : ∀ a, e.free a = true → (e.mem.regions.any fun r => r.contains a) = false
  /-- the data block lies in the free stack -/
  block : ∀ a, e.dataAddr ≤ a → a < e.dataAddr + e.flatFn.dataBytes → e.free a = true
  /-- the data block ends below `2 ^ bits` -/
  blockEnd : e.dataAddr + e.flatFn.dataBytes ≤ 2 ^ width.bits

variable {e}

/-- What the view of a call that represents its arguments says, part by part. -/
public theorem Ok.parts (ok : e.Ok) :
    e.words.length = e.conv.argWords ∧
      e.args.represents = true ∧
      (∀ span,
        hiddenSpan e.conv e.words = some span →
          e.mem.writable span.addr span.len = true ∧ span.addr + span.len ≤ 2 ^ width.bits) ∧
      exclusiveApart (e.args.spans ++ (hiddenSpan e.conv e.words).toList) = true ∧
      e.view.spans = e.args.spans ++ (hiddenSpan e.conv e.words).toList := by
  have h := ok.represents
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h
  refine
    ⟨by grind, by
      dsimp only [args]
      grind, fun span hs => ?_, by
      dsimp only [args]
      grind, by simp only [view, callView, args]⟩
  have hHid :
    match hiddenSpan e.conv e.words with
    | none => True
    | some span =>
      e.mem.writable span.addr span.len = true ∧ span.addr + span.len ≤ 2 ^ width.bits := by
    grind
  simpa [hs] using hHid

/-- Entry view spans equal the argument spans followed by the optional hidden span. -/
public theorem Ok.spansEq (ok : e.Ok) :
    e.view.spans = e.args.spans ++ (hiddenSpan e.conv e.words).toList :=
  ok.parts.2.2.2.2

/-- The targets of the call's references and slices hold their values, as `TargetsOk` says. -/
public theorem Ok.targets (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    TargetsOk width e.mem (targetCells e.fn.sig.params e.vals e.args.spans) e.args.spans
      en.targets :=
  targets_ok (ofSig_parts ok.conv).1 ok.parts.2.1 hen

/-- The hidden result buffer of a call that has one is the span of the run's hidden address,
the first argument word. -/
public theorem Ok.hiddenSpan (ok : e.Ok) {bytes : Nat} (h : e.conv.result = .hidden bytes) :
    ∃ rest,
      e.words = e.run.hidden :: rest ∧
        Lower.hiddenSpan e.conv e.words = some ⟨e.run.hidden, bytes, true⟩ := by
  have len := ok.parts.1
  cases hw : e.words with
  | nil =>
    simp only [hw, List.length_nil, Convention.argWords, h] at len
    omega
  | cons _
    _ =>
    simp only [Lower.hiddenSpan, h, run, hiddenCount, hw, List.headD_cons, ↓reduceIte]
    exact ⟨_, rfl, trivial⟩

/-- The targets' cells are the cells of the scope at entry. -/
private theorem cellsOf_scope :
    cellsOf e.run e.scope = (targetCells e.fn.sig.params e.vals e.args.spans).reverse := by
  simp [cellsOf, scope, run]

/-- Indexed target evidence for one cell in `cellsOf e.run e.scope` at entry. This is proof-only
evidence. -/
private structure EntryTargetAt (e : Entry width) (en : EntryCells) (idx : Nat) (cell : Cell)
    (span : Span) (val : Val) : Prop where
  /-- index lies below the target count -/
  ltLen : idx < (targetCells e.fn.sig.params e.vals e.args.spans).length
  /-- span lookup in `e.args.spans` -/
  spanAt :
    e.args.spans[(targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - idx]? = some span
  /-- value lookup in `en.targets.reverse` -/
  valAt : en.targets.reverse[idx]? = some val
  /-- target validity -/
  tok : TargetOk width e.mem cell span val

/-- Every cell at index `idx` of `cellsOf e.run e.scope` has matching `EntryTargetAt` evidence. -/
private theorem Ok.baseTargetAt (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) {idx : Nat} {cell : Cell}
    (hc : (cellsOf e.run e.scope)[idx]? = some cell) :
    ∃ span val, EntryTargetAt e en idx cell span val := by
  obtain ⟨hCLen, _, hAt⟩ := targetsOk_view (ok.targets hen)
  rw [cellsOf_scope] at hc
  have hi : idx < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
    simpa using (List.getElem?_eq_some_iff.1 hc).1
  rw [List.getElem?_reverse hi] at hc
  obtain ⟨span, val, hAt⟩ := hAt _ cell hc
  refine ⟨span, val, ⟨hi, hAt.1.1, ?_, hAt.2⟩⟩
  rw [List.getElem?_reverse (by omega), ← hCLen]
  exact hAt.1.2

/-- Any byte in a readable caller range is not in the free stack. -/
private theorem Ok.baseNotFree (ok : e.Ok) {addr len byteAddr : Nat}
    (hr : e.mem.readable addr len = true) (lo : addr ≤ byteAddr) (hi : byteAddr < addr + len) :
    e.free byteAddr = false := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr
  cases hf : e.free byteAddr
  · rfl
  · exact
      absurd (ok.free byteAddr hf)
        (by simpa [Nat.add_sub_cancel' lo] using hr (byteAddr - addr) (by omega))

/-- Every target span at entry satisfies `SpansOk`. -/
private theorem Ok.baseSpansOk (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) : SpansOk e.run e.scope e.start.mem := by
  intro cell hc span hs
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨sp, val, ta⟩ := ok.baseTargetAt hen hidx
  have hSpan : sp = span := Option.some.inj (ta.tok.span.symm.trans hs)
  subst hSpan
  refine ⟨ta.tok.fits, access_cons.1 ta.tok.access.1, fun hw => ?_⟩
  have hWr : sp.exclusive = true := by
    rw [← ta.tok.writable]
    exact hw
  refine ⟨access_cons.2 (ta.tok.access.2 hWr), fun a ha => .inr ⟨sp, ?_, hWr, ha⟩⟩
  simp only [run, ok.spansEq, List.mem_append, List.mem_of_getElem? ta.spanAt, true_or]

/-- The hidden result buffer at entry satisfies `HiddenOk`. -/
private theorem Ok.baseHiddenOk (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) : HiddenOk e.run e.scope e.start.mem := by
  have parts := ok.parts
  intro bytes h
  obtain ⟨_, _, hs⟩ := ok.hiddenSpan h
  obtain ⟨writable, fits⟩ := parts.2.2.1 _ hs
  refine ⟨fits, access_cons.2 writable, fun a lo hi => ?_, fun cell hc span' hs' => ?_⟩
  · refine
      ⟨ok.baseNotFree (Memory.readable_of_writable writable) lo hi, ⟨e.run.hidden, bytes, true⟩, ?_,
        rfl, by simp [Span.contains, lo, hi]⟩
    show _ ∈ e.view.spans
    rw [ok.spansEq, hs]
    simp
  · obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨sp, val, ta⟩ := ok.baseTargetAt hen hidx
    rw [ta.tok.span] at hs'
    cases hs'
    have hSpanLt := (List.getElem?_eq_some_iff.1 ta.spanAt).1
    have app :=
      (List.getElem?_append_left (l₂ := (Lower.hiddenSpan e.conv e.words).toList) hSpanLt).trans
        ta.spanAt
    exact
      exclusiveApart_get parts.2.2.2.1
        (show
          (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - idx ≠ e.args.spans.length
          by omega)
        app (by simp [hs]) (by simp)

/-- Two distinct target cells at entry are apart whenever either is exclusive. -/
private theorem Ok.baseApart (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    ∀ (i j : Nat),
      i ≠ j →
        ∀ s t,
          ((cellsOf e.run e.scope)[i]?.bind (Cell.span width)) = some s →
            ((cellsOf e.run e.scope)[j]?.bind (Cell.span width)) = some t →
            (s.exclusive || t.exclusive) = true → s.disjoint t = true := by
  intro i j ne s t hs ht either
  obtain ⟨c, hc, cs'⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨d, hd, ds⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨sa, _, ta⟩ := ok.baseTargetAt hen hc
  obtain ⟨sb, _, tb⟩ := ok.baseTargetAt hen hd
  rw [ta.tok.span] at cs'
  rw [tb.tok.span] at ds
  cases cs'
  cases ds
  have appA :=
    (List.getElem?_append_left (l₂ := (Lower.hiddenSpan e.conv e.words).toList)
          (List.getElem?_eq_some_iff.1 ta.spanAt).1).trans
      ta.spanAt
  have appB :=
    (List.getElem?_append_left (l₂ := (Lower.hiddenSpan e.conv e.words).toList)
          (List.getElem?_eq_some_iff.1 tb.spanAt).1).trans
      tb.spanAt
  have hA := ta.ltLen
  have hB := tb.ltLen
  exact
    exclusiveApart_get ok.parts.2.2.2.1
      (show
        (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - i ≠
          (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - j
        by omega)
      appA appB either

/-- At entry, with only the targets' cells in scope, `Inv` holds. -/
private theorem Ok.baseInv (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    Inv e.run e.scope { nextSlot := e.hiddenCount }
      { cells := en.targets.reverse, world := e.world, steps := 0 } e.start := by
  have hCLen := (targetsOk_view (ok.targets hen)).1
  have noSlots : (cellsOf e.run e.scope).flatMap Cell.slots = [] :=
    List.flatMap_eq_nil_iff.2 fun cell hc => by
      obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 hc
      obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen hidx
      simp [Cell.slots, ta.tok.place]
  exact
    { runOk :=
        { coreWidth := ok.coreWidth, free := ok.free, block := ok.block, blockEnd := ok.blockEnd,
          targets := fun cell hc span hs a ha => by
            obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 (by simpa [cellsOf_scope] using hc)
            obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen hidx
            rw [ta.tok.span] at hs
            cases hs
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
            exact ok.baseNotFree ta.tok.access.1 ha.1 ha.2 },
      cells :=
        ⟨by simp [cellsOf_scope, hCLen], fun idx cell v hc hv => by
          obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen hc
          rw [ta.valAt] at hv
          cases hv
          obtain ⟨enc, encOk, held⟩ := ta.tok.holds
          simp only [holdsBytes, Bool.and_eq_true, beq_iff_eq] at held
          unfold Holds
          rw [ta.tok.place]
          exact
            ⟨enc, by simpa [Ty.encodeIn_eq width _ _ ta.tok.noRef] using encOk, by
              simpa [Memory.readBytes, start] using held.1⟩⟩
      slots := by
        rw [noSlots]
        exact List.nodup_nil
      allocated :=
        { slots := by simp [noSlots]
          hidden := fun n hn => by
            cases hres : e.conv.result <;> simp [hiddenSlots, hiddenCount, scope, hres] at hn ⊢
            subst hn
            decide
          data := fun v hv => by simp [scope] at hv, top := Nat.le_refl _ }
      apart := ok.baseApart hen, spans := ok.baseSpansOk hen, hiddenBuf := ok.baseHiddenOk hen,
      dataAddr := rfl, regions := rfl, untouched := fun _ _ _ => rfl, world := rfl,
      cost := by simp [start], scopeWidth := rfl
      hidden := fun n hn => by
        simp only [hiddenSlots] at hn
        split at hn <;> simp at hn
        obtain ⟨_, words, -⟩ := ok.hiddenSpan ‹_›
        simp [hn, start, Flat.Frame.entry, words, scope]
      refsDown :=
        pointsDown_iff.2 fun idx v hv => by
          have hIdx : idx < (cellsOf e.run e.scope).length := by
            simpa [cellsOf_scope, hCLen] using (List.getElem?_eq_some_iff.1 hv).1
          obtain ⟨_, val, ta⟩ := ok.baseTargetAt hen (List.getElem?_eq_getElem hIdx)
          have hEq : v = val := Option.some.inj (hv.symm.trans ta.valAt)
          rw [hEq]
          obtain ⟨_, hEnc, -⟩ := ta.tok.holds
          exact
            Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
              (Borrow.NoAlias.encode_refFree width _ _ _ hEnc) }

end Entry

/-! ## The parameters -/

/-- Cursor tracking remaining parameters, words, target index, allocator, scope, and states during
parameter entry lowering. This is data. -/
private structure ParamsCursor (width : Width) where
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining ABI parameter classes -/
  classes : List ParamClass
  /-- remaining argument values -/
  vals : List Val
  /-- remaining argument words -/
  words : List Nat
  /-- slot index of the next parameter word -/
  slot : Nat
  /-- target cell level for the next by-reference parameter -/
  nextLevel : Nat
  /-- current allocator state -/
  alloc : Alloc
  /-- current lowering scope -/
  scope : Scope
  /-- current Core state -/
  st : State
  /-- current Flat state -/
  fst : Flat.State width.bits

/-- Loop invariant of parameter-entry lowering at cursor `cur`, holding `Inv` with slots from
`cur.slot` unused and initialized to `cur.words`. This is proof-only evidence. -/
private structure ParamsAt {width : Width} (e : Entry width) (cur : ParamsCursor width) : Prop where
  /-- the states are related -/
  inv : Inv e.run cur.scope { cur.alloc with nextSlot := cur.slot } cur.st cur.fst
  /-- the classes are the types' -/
  classOk : ∃ index, paramClasses width index cur.tys = .ok cur.classes
  /-- the words and the caller's memory represent the values -/
  represents : (argsView width e.mem cur.classes cur.tys cur.vals cur.words).represents = true
  /-- the slots from `cur.slot` hold the words -/
  held :
    ∀ (j : Nat) (h : j < cur.words.length),
      cur.fst.frame.slots (cur.slot + j) = BitVec.ofNat width.bits cur.words[j]
  /-- the words fit in a machine word -/
  small : ∀ w ∈ cur.words, w < 2 ^ width.bits
  /-- the words' slots were allocated before -/
  below : cur.slot + cur.words.length ≤ cur.alloc.nextSlot
  /-- the targets' cells are at the levels from `cur.nextLevel` -/
  targets :
    ∀ (k : Nat) (c : Cell),
      (targetCells cur.tys cur.vals
              (argsView width e.mem cur.classes cur.tys cur.vals cur.words).spans)[k]? =
          some c →
        cellAt (cellsOf e.run cur.scope) (cur.nextLevel + k) = some c

/-- Post-state after binding one parameter of `wordCount` words, establishing `Inv` before binding
alongside a fresh home holding the parameter value while preserving later word slots. This is
proof-only evidence. -/
private structure Bound {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (wordCount : Nat) (nextAlloc : Alloc) (fstNext : Flat.State width.bits) (var : Var)
    (paramVal : Val) : Prop where
  /-- the states are related -/
  inv : Inv e.run cur.scope { cur.alloc with nextSlot := cur.slot } cur.st fstNext
  /-- the parameter's home is new -/
  home :
    FreshHome e.run { cur.alloc with nextSlot := cur.slot }
      { nextAlloc with nextSlot := cur.slot + wordCount } var
  /-- the home holds the parameter's value -/
  holds : Holds width (homeIn e.run cur.scope) fstNext (varCell width e.dataAddr var) paramVal
  /-- the value points below its cell -/
  below : Borrow.NoAlias.pointsBelow cur.st.cells.length paramVal = true
  /-- the words after the parameter's keep their slots -/
  slots :
    ∀ n,
      cur.slot + wordCount ≤ n →
        n < cur.alloc.nextSlot → fstNext.frame.slots n = cur.fst.frame.slots n

/-- Binding a parameter moves `ParamsAt` to the parameters after it. -/
private theorem ParamsAt.next {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ty : Ty} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass}
      {argVal paramVal : Val} {vals : List Val} {nextAlloc : Alloc}
      {fstNext : Flat.State width.bits} {var : Var} {preTargets : List Cell},
      cur.tys = ty :: tys →
        cur.classes = cls :: classes →
        cur.vals = argVal :: vals →
        Bound e cur cls.wordCount nextAlloc fstNext var paramVal →
        cls.wordCount ≤ cur.words.length →
        cur.alloc.nextSlot ≤ nextAlloc.nextSlot →
        (∀ spans,
          targetCells (ty :: tys) (argVal :: vals)
              ((paramView width e.mem cls ty argVal (cur.words.take cls.wordCount)).span.toList ++
                spans) =
            preTargets ++ targetCells tys vals spans) →
        ParamsAt e
          { tys, classes, vals, words := cur.words.drop cls.wordCount,
            slot := cur.slot + cls.wordCount, nextLevel := cur.nextLevel + preTargets.length,
            alloc := nextAlloc, scope := cur.scope.push var, st := cur.st.push paramVal,
            fst := fstNext } := by
  intro ty tys cls classes argVal paramVal vals nextAlloc fstNext var preTargets tysEq classesEq
    valsEq bound wcLe grows shift
  have inv := at_.inv
  obtain ⟨index, cls'⟩ := at_.classOk
  rw [tysEq, classesEq] at cls'
  obtain ⟨_, _, hCons⟩ := paramClasses_cons cls'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hCons.1
  have rep := at_.represents
  have targets := at_.targets
  rw [tysEq, classesEq, valsEq] at rep targets
  simp only [argsView, Bool.and_eq_true] at rep targets
  have down : Borrow.NoAlias.pointsDown (cur.st.push paramVal) = true :=
    pointsDown_iff.2 fun i w h => by
      have hdown := pointsDown_iff.1 inv.refsDown
      cases i with
      | zero =>
        simp only [State.push, List.getElem?_cons_zero, Option.some.injEq] at h
        rw [← h]
        exact bound.below
      | succ
        i =>
        simp only [State.push, List.length_cons, List.getElem?_cons_succ, Nat.add_sub_cancel] at h ⊢
        rw [Nat.add_comm i 1, ← Nat.sub_sub]
        exact hdown i w h
  refine
    ⟨bound.inv.push bound.home bound.holds down, ⟨_, hCons.2.2⟩, rep.2, fun j h => ?_, fun w h =>
      at_.small w (List.mem_of_mem_drop h), by
      have := at_.below
      simp only [List.length_drop]
      omega, fun k c h => ?_⟩
  · simp only [List.length_drop] at h
    have := at_.below
    rw [Nat.add_assoc, bound.slots _ (by omega) (by omega), at_.held _ (by omega),
      List.getElem_drop]
  · have whole :=
      targets (preTargets.length + k) c
        (by
          rw [shift, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact h)
    rw [cellsOf_push, Nat.add_assoc,
      cellAt_cons _
        (by
          unfold cellAt at whole
          split at whole <;>
            first
            | exact Nat.le_refl _
            | omega
            | cases whole)]
    exact whole

/-- A parameter kept in its own slots, which are the slots from its first word's, has a new
home and allocates nothing. -/
private theorem FreshHome.ofSlots {width : Width} {run : Run width} {alloc : Alloc}
    {slot wordCount : Nat} {var : Var} :
    alloc.dataMax ≤ run.dataBytes →
      (∀ n ∈ (varCell width run.dataAddr var).slots, slot ≤ n ∧ n < slot + wordCount) →
      (∀ off, var.home ≠ .frame off) →
      FreshHome run { alloc with nextSlot := slot } { alloc with nextSlot := slot + wordCount }
        var :=
  fun fits slots notFrame =>
  ⟨⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩, fits, slots,
    fun off h => absurd h (notFrame off)⟩

/-- Outcome of allocating and storing a parameter into the data block. This is proof-only
evidence. -/
private structure FrameStoreOut {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (wordCount : Nat) (ty : Ty) (val : Val) (off : Nat) (nextAlloc : Alloc) (code : Flat.Stmt)
    (fstNext : Flat.State width.bits) : Prop where
  /-- frame setup and byte store reach `fstNext` -/
  reach : Reaches e.flat code cur.fst fstNext
  /-- state invariant holds at `fstNext` -/
  inv : Inv e.run cur.scope { cur.alloc with nextSlot := cur.slot } cur.st fstNext
  /-- fresh home for the frame-stored parameter -/
  freshHome :
    FreshHome e.run { cur.alloc with nextSlot := cur.slot }
      { nextAlloc with nextSlot := cur.slot + wordCount } ⟨ty, .frame off, false⟩
  /-- frame cell holds `val` -/
  holds :
    Holds width (homeIn e.run cur.scope) fstNext
      (varCell width e.run.dataAddr ⟨ty, .frame off, false⟩) val
  /-- allocated slots below `cur.alloc.nextSlot` are unchanged -/
  keptSlots : ∀ n, n < cur.alloc.nextSlot → fstNext.frame.slots n = cur.fst.frame.slots n
  /-- slot counter grew to `nextAlloc.nextSlot` -/
  slotsLe : cur.alloc.nextSlot ≤ nextAlloc.nextSlot

/-- Post-write outcome of storing a parameter into its frame home. This is proof-only evidence. -/
private structure FrameStoreWriteOut {width : Width} (entry : Entry width)
    (cur : ParamsCursor width) (allocDataOut : Alloc) (ty : Ty) (val : Val) (code : Flat.Stmt)
    (fstQ fst' : Flat.State width.bits) : Prop where
  /-- store statement reaches `fst'` -/
  reach : Reaches entry.flat code fstQ fst'
  /-- slots below `allocDataOut.nextSlot + 1` keep their values -/
  slots : ∀ n, n < allocDataOut.nextSlot + 1 → fst'.frame.slots n = fstQ.frame.slots n
  /-- state invariant holds after the store -/
  inv :
    Inv entry.run cur.scope { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } cur.st fst'
  /-- frame home holds `val` -/
  holds :
    ∀ cell,
      destCell fst' ty (.mem allocDataOut.nextSlot 0) = some cell →
        Holds width (homeIn entry.run cur.scope) fst' cell val

/-- Running `wordToBytes` into an allocated frame home stores a single-word parameter's bytes. -/
private theorem ParamsAt.frame_store_write {width : Width} {e : Entry width}
    {cur : ParamsCursor width} {ty : Ty} {val : Val} :
    ∀ {off wordVal : Nat} {allocDataOut allocStoreOut : Alloc} {storeStmt : Flat.Stmt}
      {bytes : List UInt8} {fstQ : Flat.State width.bits},
      ty.size width ≤ width.bytes →
        Ty.holdsRef ty = false →
        allocData width ty cur.alloc = .ok (off, allocDataOut) →
        wordToBytes width.bytes (ty.size width) (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (storeStmt, allocStoreOut) →
        ty.encode width val = some bytes →
        wordVal % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes →
        cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits wordVal →
        wordVal < 2 ^ width.bits →
        cur.slot < cur.alloc.nextSlot →
        OnlyFresh cur.alloc cur.fst fstQ →
        StoreReady e.run cur.scope { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }
          cur.st fstQ ty (.mem allocDataOut.nextSlot 0) →
        ∃ fst', FrameStoreWriteOut e cur allocDataOut ty val storeStmt fstQ fst' := by
  intro off wordVal allocDataOut allocStoreOut storeStmt bytes fstQ small noRef allocOk writeSized
    enc rep word wSmall slotBelow freshQ storeReady
  have len := (Layout.roundTrip width _ _ _ enc).1
  have g0 := grows_allocData width ty cur.alloc off allocDataOut allocOk
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  obtain ⟨fst', reach, fresh⟩ :=
    wordToBytes_reaches
      ⟨e.flat, { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }, allocStoreOut,
        ty.size width, allocDataOut.nextSlot, 0, .slot cur.slot, storeStmt, fstQ⟩
      (by simpa [wb] using writeSized)
      { bits := width.valid, small, dstBelow := by simp,
        wordBelow := fun n h => by
          cases h
          have hSlots : cur.alloc.nextSlot ≤ allocDataOut.nextSlot := g0.slots
          show cur.slot < allocDataOut.nextSlot + 1
          omega
        fits := by
          rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
          · have := (fstQ.frame.slots allocDataOut.nextSlot).isLt
            simp [zero]
            omega
          · exact (DestOk.room storeReady pos).1
        writable := by
          rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
          · simp [zero, Memory.writable]
          · exact (DestOk.room storeReady pos).2 }
  rw [show (Flat.Operand.slot cur.slot).eval fstQ.frame = BitVec.ofNat width.bits wordVal by
      simp [freshQ.slots cur.slot slotBelow, word],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt wSmall, ← len, ←
    natBytes_bytesToNat (Memory.natBytes wordVal bytes.length), Layout.bytesToNat_natBytes,
    Memory.natBytes_length,
    show (256 : Nat) ^ bytes.length = 2 ^ (8 * bytes.length) by rw [Nat.pow_mul], rep,
    natBytes_bytesToNat] at fresh
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh storeReady
      ⟨bytes, by simpa [Ty.encodeIn_eq width _ _ noRef] using enc, by
        simpa [effectiveAddr] using fresh⟩
  exact ⟨fst', reach, fun n hi => fresh.slots n hi, invS, holdsS⟩

/-- Allocating the frame home and storing a single-word parameter's bytes produces
`FrameStoreOut`. -/
private theorem ParamsAt.frame_store {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ty : Ty} {val : Val} {off wordVal : Nat} {allocDataOut allocStoreOut : Alloc}
      {storeStmt : Flat.Stmt} {bytes : List UInt8},
      ty.size width ≤ width.bytes →
        Ty.holdsRef ty = false →
        ty.isByRef = false →
        ty ≠ .unit →
        allocData width ty cur.alloc = .ok (off, allocDataOut) →
        wordToBytes width.bytes (ty.size width) (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (storeStmt, allocStoreOut) →
        allocStoreOut.dataMax ≤ e.flatFn.dataBytes →
        ty.encode width val = some bytes →
        wordVal % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes →
        cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits wordVal →
        wordVal < 2 ^ width.bits →
        cur.slot < cur.alloc.nextSlot →
        ∃ fstNext,
          FrameStoreOut e cur 1 ty val off allocStoreOut
            (seqs [.frameAddr allocDataOut.nextSlot off, storeStmt]) fstNext := by
  intro ty val off wordVal allocDataOut allocStoreOut storeStmt bytes small noRef byRef notUnit
    allocOk writeSized fits enc rep word wSmall slotBelow
  have g2 :=
    grows_wordToBytes width.bytes (ty.size width) (.slot cur.slot) allocDataOut.nextSlot 0 _
      storeStmt allocStoreOut writeSized
  have invA : Inv e.run cur.scope cur.alloc cur.st cur.fst :=
    at_.inv.realloc
      (at_.inv.allocated.grow
        ⟨Nat.le_of_lt slotBelow, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans g2.size fits
  obtain ⟨fstQ, reachQ, hHome⟩ :=
    letHome (c := ⟨e.run, cur.scope, cur.alloc, cur.st, cur.fst⟩) invA
      ⟨⟨ty, .frame off, false⟩, .frameAddr allocDataOut.nextSlot off, .mem allocDataOut.nextSlot 0,
        { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }⟩
      (.frame off allocDataOut
        (fun _ _ h => by
          dsimp only at h
          rw [h] at byRef
          simp [Ty.isByRef] at byRef)
        notUnit (by simpa [at_.inv.scopeWidth] using allocOk))
      fitsQ
  have freshQ := hHome.fresh
  have home := hHome.home
  have gH := (home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have storeReady :
    StoreReady e.run cur.scope { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } cur.st
      fstQ ty (.mem allocDataOut.nextSlot 0) :=
    ⟨(freshQ.inv invA).realloc (invA.allocated.grow gH), home.dest, fitsQ⟩
  obtain ⟨fst', hWrite⟩ :=
    ParamsAt.frame_store_write small noRef allocOk writeSized enc rep word wSmall slotBelow freshQ
      storeReady
  have fh := home.fresh allocStoreOut g2 fits
  exact
    ⟨fst', reachQ.seqs_cons hWrite.reach, hWrite.inv.realloc at_.inv.allocated,
      ⟨⟨by simp, fh.grows.top, fh.grows.size, fh.grows.fit, fh.grows.align, fh.grows.work⟩, fh.fits,
        by simp [varCell, Cell.slots], fh.bytes⟩,
      home.holds _ fst' val (by simp [destReads, hWrite.slots allocDataOut.nextSlot (by simp)])
        (fun h => absurd h notUnit) hWrite.holds,
      fun n hi => by rw [hWrite.slots n (Nat.lt_of_lt_of_le hi gH.slots), freshQ.slots n hi],
      Nat.le_trans gH.slots g2.slots⟩

/-- A parameter passed in one word and kept in the data block is bound by its code, leaving
`ParamsAt` for the parameters after it. -/
private theorem ParamsAt.frame {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ty : Ty} {tys : List Ty} {byteCount : Nat} {classes : List ParamClass} {val : Val}
      {vals : List Val} {off : Nat} {allocDataOut allocStoreOut : Alloc} {storeStmt : Flat.Stmt},
      cur.tys = ty :: tys →
        cur.classes = .word byteCount :: classes →
        cur.vals = val :: vals →
        byteCount = ty.size width →
        ty.size width ≤ width.bytes →
        Ty.holdsRef ty = false →
        ty.isByRef = false →
        ty ≠ .unit →
        allocData width ty cur.alloc = .ok (off, allocDataOut) →
        wordToBytes width.bytes byteCount (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (storeStmt, allocStoreOut) →
        allocStoreOut.dataMax ≤ e.flatFn.dataBytes →
        ∃ fstNext,
          Reaches e.flat (seqs [.frameAddr allocDataOut.nextSlot off, storeStmt]) cur.fst fstNext ∧
            ParamsAt e
              { tys, classes, vals, words := cur.words.drop 1, slot := cur.slot + 1,
                nextLevel := cur.nextLevel + ([] : List Cell).length, alloc := allocStoreOut,
                scope := cur.scope.push ⟨ty, .frame off, false⟩, st := cur.st.push val,
                fst := fstNext } := by
  intro ty tys byteCount classes val vals off allocDataOut allocStoreOut storeStmt tysEq classesEq
    valsEq sized small noRef byRef notUnit allocOk writeOk fits
  have here :
    (paramView width e.mem (.word (ty.size width)) ty val (cur.words.take 1)).represents =
      true := by
    have hRep := at_.represents
    rw [tysEq, classesEq, valsEq, sized] at hRep
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  cases hw : cur.words with
  | nil =>
    have hLen := paramView_length (by simpa [hw] using here)
    simp [ParamClass.wordCount] at hLen
  | cons wordVal
    ws =>
    obtain ⟨bytes, enc, rep⟩ :
      ∃ bytes,
        ty.encode width val = some bytes ∧
          wordVal % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes :=
      by
      simp only [hw, paramView, List.take_succ_cons, List.take_zero] at here
      split at here <;> try cases here
      exact ⟨_, ‹_›, by simpa [← (Layout.roundTrip width _ _ _ ‹_›).1] using here⟩
    have word : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits wordVal := by
      simpa [hw] using at_.held 0 (by simp [hw])
    have slotBelow : cur.slot < cur.alloc.nextSlot := by
      have := at_.below
      simp [hw] at this
      omega
    obtain ⟨fst', stOut⟩ :=
      at_.frame_store small noRef byRef notUnit allocOk (by rwa [← sized]) fits enc rep word
        (at_.small wordVal (by simp [hw])) slotBelow
    refine ⟨fst', stOut.reach, ?_⟩
    simpa [ParamClass.wordCount, hw] using
      at_.next tysEq classesEq valsEq
        ⟨stOut.inv, stOut.freshHome, stOut.holds,
          Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
            (Borrow.NoAlias.encode_refFree width _ _ _ enc),
          fun n _ hi => stOut.keptSlots n hi⟩
        (by simp [hw, ParamClass.wordCount]) stOut.slotsLe (fun spans => targetCells_plain byRef)

/-- A valid `.wide` `paramView` decodes a 64-bit scalar from two 32-bit argument words. -/
private theorem paramView_wide {mem : Memory} {scalar : Scalar} {val : Val} :
    ∀ {wordLo wordHi : Nat} {restWords : List Nat},
      (scalar = .u64 ∨ scalar = .i64) →
        (paramView .w32 mem .wide (.scalar scalar) val
              ((wordLo :: wordHi :: restWords).take ParamClass.wide.wordCount)).represents =
          true →
        ∃ n,
          (val = .scalar scalar n ∧ n < scalar.size .w32) ∧
            (wordLo % 2 ^ 32 = n % 2 ^ 32 ∧ wordHi % 2 ^ 32 = n / 2 ^ 32) := by
  intro wordLo wordHi restWords hs64 h
  simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at h
  cases hVal : val <;> rw [hVal] at h <;> simp [Ty.encode] at h
  rename_i s' n
  by_cases ok : scalar = s' ∧ n < scalar.size .w32
  · obtain ⟨hEq, lt⟩ := ok
    have hcut :
      Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 = Memory.natBytes n 8 := by
      rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
        natBytes_add n 4 4]
    rw [← hEq] at h
    rcases hs64 with hS | hS <;> rw [hS] at lt h <;>
      simp [Scalar.bytes, Width.bytes, Width.w32, Scalar.size] at lt h
    all_goals
      simp only [lt] at h
      rw [← hcut] at h
      simp [List.take_left', List.drop_left', Memory.natBytes_length,
        Layout.bytesToNat_natBytes] at h
      exact
        ⟨n, ⟨by rw [hEq], by simpa [hS, Scalar.size] using lt⟩, h.1, by
          simpa [Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using h.2⟩
  · simp [ok] at h

/-- Writing the low 4 bytes and then high 4 bytes of a wide parameter equals writing
`Memory.natBytes valNat 8`. -/
private theorem frameWide_write_mem {fstQ fst1 fst2 : Flat.State Width.w32.bits}
    {slot addrSlot : Nat} :
    ∀ {valNat wordLo wordHi : Nat},
      wordLo % 2 ^ 32 = valNat % 2 ^ 32 →
        wordHi % 2 ^ 32 = valNat / 2 ^ 32 →
        wordLo < 2 ^ 32 →
        wordHi < 2 ^ 32 →
        fstQ.frame.slots slot = BitVec.ofNat Width.w32.bits wordLo →
        fstQ.frame.slots (slot + 1) = BitVec.ofNat Width.w32.bits wordHi →
        fst1.mem =
          fstQ.mem.writeBytes ((fstQ.frame.slots addrSlot).toNat + 0)
            (Memory.natBytes ((Flat.Operand.slot slot).eval fstQ.frame).toNat 4) →
        fst2.mem =
          fst1.mem.writeBytes ((fst1.frame.slots addrSlot).toNat + 4)
            (Memory.natBytes ((Flat.Operand.slot (slot + 1)).eval fst1.frame).toNat 4) →
        fst1.frame.slots addrSlot = fstQ.frame.slots addrSlot →
        fst1.frame.slots (slot + 1) = fstQ.frame.slots (slot + 1) →
        fst2.mem =
          fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots addrSlot) 0)
            (Memory.natBytes valNat 8) := by
  intro valNat wordLo wordHi repLo repHi wLoSmall wHiSmall slotLo slotHi mem1 mem2 addrEq hiEq
  have wLoB : wordLo < 2 ^ Width.w32.bits := wLoSmall
  have wHiB : wordHi < 2 ^ Width.w32.bits := wHiSmall
  have h1 :
    fst1.mem =
      fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots addrSlot) 0)
        (Memory.natBytes (valNat % 2 ^ 32) 4) := by
    rw [mem1,
      show (Flat.Operand.slot slot).eval fstQ.frame = BitVec.ofNat Width.w32.bits wordLo from
        slotLo,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt wLoB, ← natBytes_bytesToNat (Memory.natBytes wordLo 4),
      Layout.bytesToNat_natBytes, Memory.natBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
      repLo]
    simp only [effectiveAddr, BitVec.add_zero, Nat.add_zero]
  have h2 :
    fst2.mem =
      fst1.mem.writeBytes (effectiveAddr (fstQ.frame.slots addrSlot) 0 + 4)
        (Memory.natBytes (valNat / 2 ^ 32) 4) := by
    rw [mem2, addrEq,
      show (Flat.Operand.slot (slot + 1)).eval fst1.frame = BitVec.ofNat Width.w32.bits wordHi by
        simp [Flat.Operand.eval, hiEq, slotHi],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt wHiB, ← natBytes_bytesToNat (Memory.natBytes wordHi 4),
      Layout.bytesToNat_natBytes, Memory.natBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
      repHi]
    simp only [effectiveAddr, BitVec.add_zero]
  have hcut :
    Memory.natBytes (valNat % 2 ^ 32) 4 ++ Memory.natBytes (valNat / 2 ^ 32) 4 =
      Memory.natBytes valNat 8 := by
    rw [natBytes_mod 32 (.inl rfl) valNat 4 (Nat.le_refl 4),
      show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add valNat 4 4]
  rw [h2, h1,
    show
      effectiveAddr (fstQ.frame.slots addrSlot) 0 + 4 =
        effectiveAddr (fstQ.frame.slots addrSlot) 0 + (Memory.natBytes (valNat % 2 ^ 32) 4).length
      from by simp [Memory.natBytes_length],
    writeBytes_append, hcut]

/-- Running the two 4-byte stores for a 64-bit parameter writes `Memory.natBytes n 8` and keeps
every allocated slot below `allocDataOut.nextSlot + 1`. -/
private theorem frameWide_write_bytes {e : Entry .w32} {cur : ParamsCursor .w32}
    {allocDataOut allocLoOut allocHiOut : Alloc} {fstQ : Flat.State Width.w32.bits} :
    ∀ {loStmt hiStmt : Flat.Stmt} {n wLo wHi : Nat},
      wLo % 2 ^ 32 = n % 2 ^ 32 →
        wHi % 2 ^ 32 = n / 2 ^ 32 →
        wLo < 2 ^ 32 →
        wHi < 2 ^ 32 →
        fstQ.frame.slots cur.slot = BitVec.ofNat Width.w32.bits wLo →
        fstQ.frame.slots (cur.slot + 1) = BitVec.ofNat Width.w32.bits wHi →
        cur.slot + 1 < cur.alloc.nextSlot →
        Alloc.Grows cur.alloc allocDataOut →
        (fstQ.frame.slots allocDataOut.nextSlot).toNat + 8 ≤ 2 ^ 32 →
        fstQ.mem.writable (fstQ.frame.slots allocDataOut.nextSlot).toNat 8 = true →
        wordToBytes 4 4 (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (loStmt, allocLoOut) →
        wordToBytes 4 4 (.slot (cur.slot + 1)) allocDataOut.nextSlot 4 allocLoOut =
          .ok (hiStmt, allocHiOut) →
        ∃ fst2,
          Reaches e.flat (seqs [loStmt, hiStmt]) fstQ fst2 ∧
            OnlyFresh { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }
              { fstQ with
                mem :=
                  fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots allocDataOut.nextSlot) 0)
                    (Memory.natBytes n 8) }
              fst2 := by
  intro loStmt hiStmt n wLo wHi repLo repHi wLoSmall wHiSmall slotLo slotHi slotLt growsData hFits
    roomWr loStoreOk hiStoreOk
  have g1s :=
    (grows_wordToBytes 4 4 (.slot cur.slot) allocDataOut.nextSlot 0 _ loStmt allocLoOut
        loStoreOk).slots
  dsimp only at g1s
  have g0s := growsData.slots
  obtain ⟨fst1, reach1, fresh1⟩ :=
    wordToBytes_reaches
      ⟨e.flat, { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }, allocLoOut, 4,
        allocDataOut.nextSlot, 0, .slot cur.slot, loStmt, fstQ⟩
      loStoreOk
      { bits := Or.inl rfl, small := Nat.le_refl 4,
        dstBelow := Nat.lt_succ_self allocDataOut.nextSlot,
        wordBelow := fun _ h => by
          cases h
          exact show cur.slot < allocDataOut.nextSlot + 1 by omega
        fits := show (fstQ.frame.slots allocDataOut.nextSlot).toNat + 0 + 4 ≤ 2 ^ 32 by omega,
        writable :=
          show fstQ.mem.writable _ 4 by
            simpa [effectiveAddr] using writable_within roomWr (start := 0) (len := 4) (by omega) }
  dsimp only at reach1 fresh1
  have addr1 := fresh1.slots allocDataOut.nextSlot (Nat.lt_succ_self _)
  have slotHi1 :=
    fresh1.slots (cur.slot + 1) (show cur.slot + 1 < allocDataOut.nextSlot + 1 by omega)
  obtain ⟨fst2, reach2, fresh2⟩ :=
    wordToBytes_reaches
      ⟨e.flat, allocLoOut, allocHiOut, 4, allocDataOut.nextSlot, 4, .slot (cur.slot + 1), hiStmt,
        fst1⟩
      hiStoreOk
      { bits := Or.inl rfl, small := Nat.le_refl 4,
        dstBelow := show allocDataOut.nextSlot < allocLoOut.nextSlot by omega,
        wordBelow := fun _ h => by
          cases h
          exact show cur.slot + 1 < allocLoOut.nextSlot by omega
        fits :=
          show (fst1.frame.slots allocDataOut.nextSlot).toNat + 4 + 4 ≤ 2 ^ 32
            by
            rw [addr1]
            omega
        writable :=
          show fst1.mem.writable _ 4
            by
            rw [addr1, fresh1.mem, writable_writeBytes]
            simpa [effectiveAddr] using writable_within roomWr (start := 4) (len := 4) (by omega) }
  dsimp only at reach2 fresh2
  exact
    ⟨fst2, reach1.seqs_cons reach2,
      { slots := fun m hm => by
          dsimp at hm
          rw [fresh2.slots m (by omega),
            fresh1.slots m (show m < allocDataOut.nextSlot + 1 by omega)]
        dataAddr := fresh2.dataAddr.trans fresh1.dataAddr
        mem :=
          frameWide_write_mem repLo repHi wLoSmall wHiSmall slotLo slotHi fresh1.mem fresh2.mem
            addr1 slotHi1
        world := fresh2.world.trans fresh1.world, cost := fresh2.cost.trans fresh1.cost }⟩

/-- Any wide scalar implies the target width is 32-bit and the scalar is 64-bit. -/
private theorem width_w32_of_wide {width : Width} {s : Scalar}
    (wide : width.bytes < s.bytes width) : width = .w32 ∧ (s = .u64 ∨ s = .i64) := by
  have hw32 : width = .w32 := by
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · have := (Scalar.bytes_le width s).2.2
        have : width.bytes = 8 := by simp [Width.bytes, h]
        omega
    cases width
    subst h32
    rfl
  subst hw32
  refine ⟨rfl, ?_⟩
  cases s <;> simp [Scalar.bytes, Width.bytes, Width.w32] at wide ⊢

/-- Running the two 32-bit `wordToBytes` stores for a wide parameter stores its value into its
allocated frame home. -/
private theorem ParamsAt.frameWide_store_write {e : Entry .w32} {cur : ParamsCursor .w32}
    {scalar : Scalar} {fstQ : Flat.State Width.w32.bits} :
    ∀ {off valNat wordLo wordHi : Nat} {allocDataOut allocLoOut allocHiOut : Alloc}
      {loStmt hiStmt : Flat.Stmt},
      (scalar = .u64 ∨ scalar = .i64) →
        valNat < scalar.size .w32 →
        wordLo % 2 ^ 32 = valNat % 2 ^ 32 →
        wordHi % 2 ^ 32 = valNat / 2 ^ 32 →
        wordLo < 2 ^ 32 →
        wordHi < 2 ^ 32 →
        cur.fst.frame.slots cur.slot = BitVec.ofNat Width.w32.bits wordLo →
        cur.fst.frame.slots (cur.slot + 1) = BitVec.ofNat Width.w32.bits wordHi →
        cur.slot + 1 < cur.alloc.nextSlot →
        allocData .w32 (.scalar scalar) cur.alloc = .ok (off, allocDataOut) →
        wordToBytes 4 4 (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (loStmt, allocLoOut) →
        wordToBytes 4 4 (.slot (cur.slot + 1)) allocDataOut.nextSlot 4 allocLoOut =
          .ok (hiStmt, allocHiOut) →
        OnlyFresh cur.alloc cur.fst fstQ →
        StoreReady e.run cur.scope { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }
          cur.st fstQ (.scalar scalar) (.mem allocDataOut.nextSlot 0) →
        ∃ fst2,
          FrameStoreWriteOut e cur allocDataOut (.scalar scalar) (.scalar scalar valNat)
            (seqs [loStmt, hiStmt]) fstQ fst2 := by
  intro off valNat wordLo wordHi allocDataOut allocLoOut allocHiOut loStmt hiStmt hs64 inRange repLo
    repHi wLoSmall wHiSmall slotLo slotHi slotBelow allocOk loOk hiOk freshQ storeReady
  have sBytes : scalar.bytes .w32 = 8 := by rcases hs64 with h | h <;> simp [h, Scalar.bytes]
  have g0 := grows_allocData .w32 (.scalar scalar) cur.alloc off allocDataOut allocOk
  have room := DestOk.room storeReady (by simp [Ty.size, Ty.shape, sBytes])
  obtain ⟨fst2, reach12, fresh12⟩ :=
    frameWide_write_bytes (e := e) (cur := cur) repLo repHi wLoSmall wHiSmall
      (by
        rw [freshQ.slots cur.slot (by omega)]
        exact slotLo)
      (by
        rw [freshQ.slots (cur.slot + 1) (by omega)]
        exact slotHi)
      slotBelow g0
      (by
        have h1 := room.1
        simp only [Ty.size, Ty.shape, sBytes, Nat.add_zero] at h1
        exact h1)
      (by
        have h2 := room.2
        simp only [Ty.size, Ty.shape, sBytes, Nat.add_zero] at h2
        exact h2)
      loOk hiOk
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh storeReady (v := .scalar scalar valNat)
      ⟨Memory.natBytes valNat 8, by
        rcases hs64 with h | h <;>
          simpa [h, Ty.encodeIn, Ty.encode, Scalar.size, Scalar.bytes] using inRange,
        fresh12⟩
  exact ⟨fst2, reach12, fun n hi => fresh12.slots n hi, invS, holdsS⟩

/-- Allocating the frame home and storing both 32-bit halves of a wide parameter produces
`FrameStoreOut`. -/
private theorem ParamsAt.frameWide_store {e : Entry .w32} {cur : ParamsCursor .w32}
    (at_ : ParamsAt e cur) :
    ∀ {scalar : Scalar} {val : Val} {off valNat wordLo wordHi : Nat}
      {allocDataOut allocLoOut allocHiOut : Alloc} {loStmt hiStmt : Flat.Stmt},
      (scalar = .u64 ∨ scalar = .i64) →
        val = .scalar scalar valNat →
        valNat < scalar.size .w32 →
        wordLo % 2 ^ 32 = valNat % 2 ^ 32 →
        wordHi % 2 ^ 32 = valNat / 2 ^ 32 →
        wordLo < 2 ^ 32 →
        wordHi < 2 ^ 32 →
        cur.fst.frame.slots cur.slot = BitVec.ofNat Width.w32.bits wordLo →
        cur.fst.frame.slots (cur.slot + 1) = BitVec.ofNat Width.w32.bits wordHi →
        cur.slot + 1 < cur.alloc.nextSlot →
        allocData .w32 (.scalar scalar) cur.alloc = .ok (off, allocDataOut) →
        wordToBytes 4 4 (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (loStmt, allocLoOut) →
        wordToBytes 4 4 (.slot (cur.slot + 1)) allocDataOut.nextSlot 4 allocLoOut =
          .ok (hiStmt, allocHiOut) →
        allocHiOut.dataMax ≤ e.flatFn.dataBytes →
        ∃ fstNext,
          FrameStoreOut e cur 2 (.scalar scalar) val off allocHiOut
            (seqs [.frameAddr allocDataOut.nextSlot off, loStmt, hiStmt]) fstNext := by
  intro scalar val off valNat wordLo wordHi allocDataOut allocLoOut allocHiOut loStmt hiStmt hs64
    hValEq inRange repLo repHi wLoSmall wHiSmall slotLo slotHi slotBelow allocOk loOk hiOk fits
  have g0 := grows_allocData .w32 (.scalar scalar) cur.alloc off allocDataOut allocOk
  have g1 := grows_wordToBytes 4 4 (.slot cur.slot) allocDataOut.nextSlot 0 _ loStmt allocLoOut loOk
  have g2 :=
    grows_wordToBytes 4 4 (.slot (cur.slot + 1)) allocDataOut.nextSlot 4 allocLoOut hiStmt
      allocHiOut hiOk
  have g12 := g1.trans g2
  have invA : Inv e.run cur.scope cur.alloc cur.st cur.fst :=
    at_.inv.realloc
      (at_.inv.allocated.grow
        ⟨show cur.slot ≤ cur.alloc.nextSlot by omega, Nat.le_refl _, Nat.le_refl _, id,
          Nat.le_refl _, Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans g12.size fits
  obtain ⟨fstQ, reachQ, hHome⟩ :=
    letHome (c := ⟨e.run, cur.scope, cur.alloc, cur.st, cur.fst⟩) invA
      ⟨⟨.scalar scalar, .frame off, false⟩, .frameAddr allocDataOut.nextSlot off,
        .mem allocDataOut.nextSlot 0, { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }⟩
      (.frame off allocDataOut (by simp) (by simp) (by simpa [at_.inv.scopeWidth] using allocOk))
      fitsQ
  have freshQ := hHome.fresh
  have home := hHome.home
  have gH := (home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have storeReady :
    StoreReady e.run cur.scope { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } cur.st
      fstQ (.scalar scalar) (.mem allocDataOut.nextSlot 0) :=
    ⟨(freshQ.inv invA).realloc (invA.allocated.grow gH), home.dest, fitsQ⟩
  obtain ⟨fst2, hWrite⟩ :=
    ParamsAt.frameWide_store_write hs64 inRange repLo repHi wLoSmall wHiSmall slotLo slotHi
      slotBelow allocOk loOk hiOk freshQ storeReady
  have fh := home.fresh allocHiOut g12 fits
  have g0s := g0.slots
  exact
    ⟨fst2, reachQ.seqs_cons hWrite.reach, hWrite.inv.realloc at_.inv.allocated,
      ⟨⟨by simp, fh.grows.top, fh.grows.size, fh.grows.fit, fh.grows.align, fh.grows.work⟩, fh.fits,
        by simp [varCell, Cell.slots], fh.bytes⟩,
      home.holds _ fst2 val
        (by
          simp [destReads,
            hWrite.slots allocDataOut.nextSlot
                (show allocDataOut.nextSlot < allocDataOut.nextSlot + 1 by omega)])
        nofun (by simpa [hValEq] using hWrite.holds),
      fun m hi => by
      rw [hWrite.slots m (show m < allocDataOut.nextSlot + 1 by omega), freshQ.slots m hi],
      Nat.le_trans gH.slots g12.slots⟩

/-- A wide scalar parameter passed in two 32-bit words and kept in the data block is bound by
its code, which stores the low and high words there. -/
private theorem ParamsAt.frameWide {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {scalar : Scalar} {tys : List Ty} {classes : List ParamClass} {val : Val} {vals : List Val}
      {off : Nat} {allocDataOut allocLoOut allocHiOut : Alloc} {loStmt hiStmt : Flat.Stmt},
      cur.tys = .scalar scalar :: tys →
        cur.classes = .wide :: classes →
        cur.vals = val :: vals →
        width.bytes < scalar.bytes width →
        allocData width (.scalar scalar) cur.alloc = .ok (off, allocDataOut) →
        wordToBytes width.bytes width.bytes (.slot cur.slot) allocDataOut.nextSlot 0
            { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } =
          .ok (loStmt, allocLoOut) →
        wordToBytes width.bytes width.bytes (.slot (cur.slot + 1)) allocDataOut.nextSlot width.bytes
            allocLoOut =
          .ok (hiStmt, allocHiOut) →
        allocHiOut.dataMax ≤ e.flatFn.dataBytes →
        ∃ fstNext,
          Reaches e.flat (seqs [.frameAddr allocDataOut.nextSlot off, loStmt, hiStmt]) cur.fst
              fstNext ∧
            ParamsAt e
              { tys, classes, vals, words := cur.words.drop 2, slot := cur.slot + 2,
                nextLevel := cur.nextLevel + ([] : List Cell).length, alloc := allocHiOut,
                scope := cur.scope.push ⟨.scalar scalar, .frame off, false⟩, st := cur.st.push val,
                fst := fstNext } := by
  intro scalar tys classes val vals off allocDataOut allocLoOut allocHiOut loStmt hiStmt tysEq
    classesEq valsEq wide allocOk loOk hiOk fits
  obtain ⟨hw32, hs64⟩ := width_w32_of_wide wide
  subst hw32
  have here :
    (paramView .w32 e.mem .wide (.scalar scalar) val (cur.words.take 2)).represents = true := by
    have hRep := at_.represents
    rw [tysEq, classesEq, valsEq] at hRep
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  cases hw : cur.words with
  | nil => simp [hw, paramView] at here
  | cons wLo restW =>
    cases restW with
    | nil => simp [hw, paramView] at here
    | cons wHi
      ws =>
      obtain ⟨n, hValInfo, hWordsInfo⟩ :=
        paramView_wide (restWords := ws) hs64 (by simpa [hw, ParamClass.wordCount] using here)
      have slotBelow : cur.slot + 1 < cur.alloc.nextSlot := by
        have := at_.below
        simp [hw] at this
        omega
      obtain ⟨fst2, stOut⟩ :=
        at_.frameWide_store hs64 hValInfo.1 hValInfo.2 hWordsInfo.1 hWordsInfo.2
          (at_.small wLo (by simp [hw])) (at_.small wHi (by simp [hw]))
          (by simpa [hw] using at_.held 0 (by simp [hw]))
          (by simpa [hw] using at_.held 1 (by simp [hw])) slotBelow allocOk loOk hiOk fits
      refine ⟨fst2, stOut.reach, ?_⟩
      simpa [ParamClass.wordCount, hw] using
        at_.next tysEq classesEq valsEq
          ⟨stOut.inv, stOut.freshHome, stOut.holds, by
            simp [hValInfo.1, Borrow.NoAlias.pointsBelow], fun m _ hi => stOut.keptSlots m hi⟩
          (by simp [hw, ParamClass.wordCount]) stOut.slotsLe (fun spans => targetCells_plain rfl)

/-- Unpacked pieces of `lowerParams` storing a single-word parameter into the frame. This is
data. -/
private structure FrameLowered where
  /-- frame byte offset -/
  off : Nat
  /-- allocator after `allocData` -/
  allocDataOut : Alloc
  /-- byte store statement -/
  storeStmt : Flat.Stmt
  /-- allocator after `wordToBytes` -/
  allocStoreOut : Alloc
  /-- lowered remaining parameters -/
  rest : Params

/-- A frame-stored word parameter in `lowerParams` decomposes into `FrameLowered`. -/
private theorem lowerParams_frame_ok {width : Width} {body : Exp} {ty : Ty} {tys : List Ty} :
    ∀ {byteCount slot count : Nat} {classes : List ParamClass} {before after : Alloc}
      {params : Params},
      (do
              let off ← allocData width ty
              let t ← freshSlot
              let store ← wordToBytes width.bytes byteCount (.slot slot) t 0
              let nv : Var := ⟨ty, .frame off, false⟩
              let rest ← lowerParams width body tys classes (slot + 1) count
              pure ⟨nv :: rest.vars, .seq (seqs [.frameAddr t off, store]) rest.entry⟩ : M Params)
            before =
          .ok (params, after) →
        ∃ fl : FrameLowered,
          (allocData width ty before = .ok (fl.off, fl.allocDataOut) ∧
              wordToBytes width.bytes byteCount (.slot slot) fl.allocDataOut.nextSlot 0
                  { fl.allocDataOut with nextSlot := fl.allocDataOut.nextSlot + 1 } =
                .ok (fl.storeStmt, fl.allocStoreOut)) ∧
            (lowerParams width body tys classes (slot + 1) count fl.allocStoreOut =
                .ok (fl.rest, after) ∧
              params =
                ⟨⟨ty, .frame fl.off, false⟩ :: fl.rest.vars,
                  .seq (seqs [.frameAddr fl.allocDataOut.nextSlot fl.off, fl.storeStmt])
                    fl.rest.entry⟩) := by
  intro byteCount slot count classes before after params h
  obtain ⟨off, a1, h1⟩ := M.bind_ok.1 h
  obtain ⟨store, a3, h3⟩ := M.bind_ok.1 (freshSlot_bind_ok h1.2)
  obtain ⟨rest, a4, h4⟩ := M.bind_ok.1 h3.2
  obtain ⟨hEq, rfl⟩ := M.pure_ok.1 h4.2
  exact ⟨⟨off, a1, store, a3, rest⟩, ⟨h1.1, h3.1⟩, h4.1, hEq.symm⟩

/-- Unpacked pieces of `lowerParams` storing a wide scalar parameter into the frame. This is
data. -/
private structure FrameWideLowered where
  /-- frame byte offset -/
  off : Nat
  /-- allocator after `allocData` -/
  allocDataOut : Alloc
  /-- low-word store statement -/
  loStmt : Flat.Stmt
  /-- allocator after low-word store -/
  allocLoOut : Alloc
  /-- high-word store statement -/
  hiStmt : Flat.Stmt
  /-- allocator after high-word store -/
  allocHiOut : Alloc
  /-- lowered remaining parameters -/
  rest : Params

/-- A frame-stored wide scalar parameter in `lowerParams` decomposes into `FrameWideLowered`. -/
private theorem lowerParams_frameWide_ok {width : Width} {body : Exp} {scalar : Scalar}
    {tys : List Ty} :
    ∀ {slot count : Nat} {classes : List ParamClass} {before after : Alloc} {params : Params},
      (do
              let off ← allocData width (.scalar scalar)
              let t ← freshSlot
              let s1 ← wordToBytes width.bytes width.bytes (.slot slot) t 0
              let s2 ← wordToBytes width.bytes width.bytes (.slot (slot + 1)) t width.bytes
              let nv : Var := ⟨.scalar scalar, .frame off, false⟩
              let rest ← lowerParams width body tys classes (slot + 2) count
              pure ⟨nv :: rest.vars, .seq (seqs [.frameAddr t off, s1, s2]) rest.entry⟩ : M Params)
            before =
          .ok (params, after) →
        ∃ fw : FrameWideLowered,
          (allocData width (.scalar scalar) before = .ok (fw.off, fw.allocDataOut) ∧
              wordToBytes width.bytes width.bytes (.slot slot) fw.allocDataOut.nextSlot 0
                  { fw.allocDataOut with nextSlot := fw.allocDataOut.nextSlot + 1 } =
                .ok (fw.loStmt, fw.allocLoOut) ∧
              wordToBytes width.bytes width.bytes (.slot (slot + 1)) fw.allocDataOut.nextSlot
                  width.bytes fw.allocLoOut =
                .ok (fw.hiStmt, fw.allocHiOut)) ∧
            (lowerParams width body tys classes (slot + 2) count fw.allocHiOut =
                .ok (fw.rest, after) ∧
              params =
                ⟨⟨.scalar scalar, .frame fw.off, false⟩ :: fw.rest.vars,
                  .seq (seqs [.frameAddr fw.allocDataOut.nextSlot fw.off, fw.loStmt, fw.hiStmt])
                    fw.rest.entry⟩) := by
  intro slot count classes before after params h
  obtain ⟨off, a1, h1⟩ := M.bind_ok.1 h
  obtain ⟨s1, a3, h3⟩ := M.bind_ok.1 (freshSlot_bind_ok h1.2)
  obtain ⟨s2, a4, h4⟩ := M.bind_ok.1 h3.2
  obtain ⟨rest, a5, h5⟩ := M.bind_ok.1 h4.2
  obtain ⟨hEq, rfl⟩ := M.pure_ok.1 h5.2
  exact ⟨⟨off, a1, s1, a3, s2, a4, rest⟩, ⟨h1.1, h3.1, h4.1⟩, h5.1, hEq.symm⟩

/-- A non-frame `lowerParams` step with a fixed head statement decomposes into the lowered tail
parameters and the combined result. -/
private theorem lowerParams_skip_ok {width : Width} {body : Exp} {tys : List Ty}
    {classes : List ParamClass} :
    ∀ {slot count : Nat} {before after : Alloc} {params : Params} {var : Var}
      {headCode : Flat.Stmt},
      (do
              let rest ← lowerParams width body tys classes slot count
              pure ⟨var :: rest.vars, .seq headCode rest.entry⟩ : M Params)
            before =
          .ok (params, after) →
        ∃ rest,
          lowerParams width body tys classes slot count before = .ok (rest, after) ∧
            params = ⟨var :: rest.vars, .seq headCode rest.entry⟩ := by
  intro slot count before after params var headCode h
  obtain ⟨rest, a1, h1⟩ := M.bind_ok.1 h
  obtain ⟨hEq, rfl⟩ := M.pure_ok.1 h1.2
  exact ⟨rest, h1.1, hEq.symm⟩

/-- A valid single-word `paramView` decodes a narrow scalar value. -/
private theorem paramView_narrow {width : Width} {mem : Memory} {scalar : Scalar} {val : Val} :
    ∀ {wordVal : Nat} {restWords : List Nat},
      (paramView width mem (.word (scalar.bytes width)) (.scalar scalar) val
              ((wordVal :: restWords).take
                (ParamClass.word (scalar.bytes width)).wordCount)).represents =
          true →
        ∃ n,
          (val = .scalar scalar n ∧ n < scalar.size width) ∧
            wordVal % 2 ^ (8 * scalar.bytes width) = n := by
  intro wordVal restWords here
  simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
  cases hVal : val <;> rw [hVal] at here <;> simp [Ty.encode] at here
  rename_i s' n
  by_cases ok : scalar = s' ∧ n < scalar.size width
  · obtain ⟨hEq, lt⟩ := ok
    rw [← hEq] at here
    simp only [lt, and_self, ↓reduceIte, beq_iff_eq, Layout.bytesToNat_natBytes] at here
    exact
      ⟨n, ⟨by rw [hEq], lt⟩,
        here.trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width scalar)))⟩
  · simp [ok] at here

/-- Result of stepping `ParamsAt` past one parameter. This is data. -/
private structure ParamStepData (width : Width) where
  /-- bound variable -/
  var : Var
  /-- entry code for this parameter -/
  code : Flat.Stmt
  /-- lowered remaining parameters -/
  rest : Params
  /-- allocator after this parameter -/
  nextAlloc : Alloc
  /-- Flat state after this parameter's code -/
  fstNext : Flat.State width.bits
  /-- bound Core parameter value -/
  paramVal : Val
  /-- target cells consumed by this parameter -/
  preTargets : List Cell
  /-- entry cells of remaining parameters -/
  later : EntryCells

/-- Proof obligations for one parameter step in `ParamsAt.step`. This is proof-only evidence. -/
private structure ParamStepOut {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (ty : Ty) (tys : List Ty) (cls : ParamClass) (classes : List ParamClass) (val : Val)
    (vals : List Val) (count : Nat) (after : Alloc) (cells : EntryCells) (params : Params)
    (step : ParamStepData width) : Prop where
  /-- lowered `params` splits into this parameter and `step.rest` -/
  paramsEq : params = ⟨step.var :: step.rest.vars, .seq step.code step.rest.entry⟩
  /-- remaining parameters lower from `step.nextAlloc` -/
  restOk :
    lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count step.nextAlloc =
      .ok (step.rest, after)
  /-- enough words remain for `cls` -/
  wcLe : cls.wordCount ≤ cur.words.length
  /-- bound variable has type `ty` -/
  varTy : step.var.ty = ty
  /-- bound variable is read-only -/
  varWritable : step.var.writable = false
  /-- entry code reaches `step.fstNext` -/
  reach : Reaches e.flat step.code cur.fst step.fstNext
  /-- remaining entry cells match `step.later` -/
  laterOk : entryCells tys vals (cur.nextLevel + step.preTargets.length) = some step.later
  /-- parameter values prepend `step.paramVal` -/
  paramsList : cells.params = step.paramVal :: step.later.params
  /-- `ParamsAt` advances to the remaining parameters -/
  nextAt :
    ParamsAt e
      { tys, classes, vals, words := cur.words.drop cls.wordCount, slot := cur.slot + cls.wordCount,
        nextLevel := cur.nextLevel + step.preTargets.length, alloc := step.nextAlloc,
        scope := cur.scope.push step.var, st := cur.st.push step.paramVal, fst := step.fstNext }

/-- A narrow scalar parameter advances `ParamsAt` via either a frame store or slot
canonicalization. -/
private theorem ParamsAt.step_scalar_narrow {width : Width} {e : Entry width}
    {cur : ParamsCursor width} (at_ : ParamsAt e cur) :
    ∀ {s : Scalar} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass} {val : Val}
      {vals : List Val} {count index : Nat} {after : Alloc} {cells : EntryCells} {params : Params},
      cur.tys = .scalar s :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        s.bytes width ≤ width.bytes →
        ParamClass.ofTy width index (.scalar s) = .ok cls →
        (paramView width e.mem cls (.scalar s) val (cur.words.take cls.wordCount)).represents =
          true →
        cls.wordCount ≤ cur.words.length →
        cur.alloc.dataMax ≤ e.flatFn.dataBytes →
        (∀ {a1 : Alloc} {rest : Params},
          lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 =
              .ok (rest, after) →
            a1.dataMax ≤ e.flatFn.dataBytes) →
        lowerParams width e.fn.body (.scalar s :: tys) (cls :: classes) cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells (.scalar s :: tys) (val :: vals) cur.nextLevel = some cells →
        ∃ step,
          ParamStepOut e cur (.scalar s) tys cls classes val vals count after cells params
            step := by
  intro s tys cls classes val vals count index after cells params tysEq classesEq valsEq hle hc here
    wcLe fitsA fitsRest lowered entry
  simp only [ParamClass.ofTy, hle, ↓reduceIte, Except.ok.injEq] at hc
  subst hc
  obtain ⟨later, laterOk, hEnEq⟩ := entryCells_plain rfl entry
  cases hw : cur.words with
  | nil => simp [hw, ParamClass.wordCount] at wcLe
  | cons w ws =>
    obtain ⟨n, hValInfo, hRep⟩ := paramView_narrow (by simpa [hw] using here)
    simp only [lowerParams] at lowered
    split at lowered
    · obtain ⟨fl, hSt, hRest⟩ := lowerParams_frame_ok lowered
      obtain ⟨fstNext, reach, nextAt⟩ :=
        at_.frame tysEq classesEq valsEq (by simp [Ty.size, Ty.shape])
          (by simpa [Ty.size, Ty.shape] using hle) rfl rfl nofun hSt.1 hSt.2 (fitsRest hRest.1)
      exact
        ⟨⟨⟨.scalar s, .frame fl.off, false⟩,
            seqs [.frameAddr fl.allocDataOut.nextSlot fl.off, fl.storeStmt], fl.rest,
            fl.allocStoreOut, fstNext, val, [], later⟩,
          hRest.2, hRest.1, wcLe, rfl, rfl, reach, laterOk, by simp [hEnEq], nextAt⟩
    · obtain ⟨rest, restOk, paramsEq⟩ := lowerParams_skip_ok lowered
      have hnot : Ty.isWide width (.scalar s) = false := by simpa [Ty.isWide] using hle
      have slotWord : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits w := by
        simpa [hw] using at_.held 0 (by simp [hw])
      have wSmall := at_.small w (by simp [hw])
      let fstC : Flat.State width.bits :=
        { cur.fst with
          frame := cur.fst.frame.set cur.slot (BitVec.ofNat width.bits (s.word width n)) }
      have hNext :=
        at_.next (var := ⟨.scalar s, .slot cur.slot, false⟩) (paramVal := .scalar s n) (nextAlloc :=
          cur.alloc) (fstNext := fstC) (preTargets := []) tysEq classesEq valsEq
          ⟨(OnlyFresh.set (by simp) _).inv at_.inv,
            .ofSlots fitsA (by simp [varCell, hnot, Cell.slots, ParamClass.wordCount]) (by simp), by
            simp [fstC, varCell, hnot, Holds, Ty.admits, wordOf, hle, hValInfo.2], rfl,
            fun m lo _ => by
            simp [fstC, ParamClass.wordCount] at lo ⊢
            omega⟩
          wcLe (Nat.le_refl _) (fun spans => targetCells_plain rfl)
      exact
        ⟨⟨⟨.scalar s, .slot cur.slot, false⟩, canonOf width s cur.slot, rest, cur.alloc, fstC,
            .scalar s n, [], later⟩,
          paramsEq, restOk, wcLe, rfl, rfl,
          ⟨2,
            exec_canonOf_word ⟨_, 0, cur.fst⟩ s cur.slot (n := n)
              (by rw [slotWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wSmall, hRep])⟩,
          laterOk, by simp [hEnEq, hValInfo.1], hNext⟩

/-- A slot-kept wide scalar parameter on a 32-bit target advances `ParamsAt` without code. -/
private theorem ParamsAt.step_scalar_wide_slot {width : Width} {e : Entry width}
    {cur : ParamsCursor width} (at_ : ParamsAt e cur) :
    ∀ {s : Scalar} {tys : List Ty} {classes : List ParamClass} {val : Val} {vals : List Val}
      {count : Nat} {after : Alloc} {cells : EntryCells} {params rest : Params}
      {later : EntryCells},
      cur.tys = .scalar s :: tys →
        cur.classes = .wide :: classes →
        cur.vals = val :: vals →
        width.bytes < s.bytes width →
        (paramView width e.mem .wide (.scalar s) val (cur.words.take 2)).represents = true →
        2 ≤ cur.words.length →
        cur.alloc.dataMax ≤ e.flatFn.dataBytes →
        lowerParams width e.fn.body tys classes (cur.slot + 2) count cur.alloc = .ok (rest, after) →
        params = ⟨⟨.scalar s, .slot cur.slot, false⟩ :: rest.vars, .seq .skip rest.entry⟩ →
        entryCells tys vals cur.nextLevel = some later →
        cells = ⟨val :: later.params, later.targets⟩ →
        ∃ step,
          ParamStepOut e cur (.scalar s) tys .wide classes val vals count after cells params
            step := by
  intro s tys classes val vals count after cells params rest later tysEq classesEq valsEq wide here
    wcLe fitsA restOk paramsEq laterOk enEq
  obtain ⟨hw32, hs64⟩ := width_w32_of_wide wide
  cases hw : cur.words with
  | nil => simp [hw] at wcLe
  | cons wLo restW =>
    cases restW with
    | nil => simp [hw] at wcLe
    | cons wHi
      ws =>
      have slotLo : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits wLo := by
        simpa [hw] using at_.held 0 (by simp [hw])
      have slotHi : cur.fst.frame.slots (cur.slot + 1) = BitVec.ofNat width.bits wHi := by
        simpa [hw] using at_.held 1 (by simp [hw])
      rw [hw] at here
      obtain ⟨n, hValInfo, hWordsInfo⟩ :=
        paramView_wide (restWords := ws) hs64 (by simpa [hw32, ParamClass.wordCount] using here)
      have wLo32 : wLo < 2 ^ 32 := by simpa [hw32, Width.w32] using at_.small wLo (by simp [hw])
      have wHi32 : wHi < 2 ^ 32 := by simpa [hw32, Width.w32] using at_.small wHi (by simp [hw])
      have hwLoEq : wLo = n % 2 ^ 32 := by simpa [Nat.mod_eq_of_lt wLo32] using hWordsInfo.1
      have hwHiEq : wHi = n / 2 ^ 32 := by simpa [Nat.mod_eq_of_lt wHi32] using hWordsInfo.2
      have nLt : n < 2 ^ 64 := by
        have hR := hValInfo.2
        rcases hs64 with rfl | rfl <;> simpa [Scalar.size] using hR
      rw [hwLoEq] at slotLo
      rw [hwHiEq] at slotHi
      have hNext :=
        at_.next (var := ⟨.scalar s, .slot cur.slot, false⟩) (paramVal := .scalar s n) (nextAlloc :=
          cur.alloc) (fstNext := cur.fst) (preTargets := []) tysEq classesEq valsEq
          ⟨at_.inv,
            .ofSlots fitsA
              (by
                rcases hs64 with rfl | rfl <;>
                  simp [hw32, varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Cell.slots,
                    ParamClass.wordCount])
              (by simp),
            by
            rcases hs64 with rfl | rfl <;>
              simpa [hw32, varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Holds,
                Ty.admits, Scalar.size, nLt] using ⟨slotLo, slotHi⟩,
            rfl, fun _ _ _ => rfl⟩
          wcLe (Nat.le_refl _) (fun spans => targetCells_plain rfl)
      exact
        ⟨⟨⟨.scalar s, .slot cur.slot, false⟩, .skip, rest, cur.alloc, cur.fst, .scalar s n, [],
            later⟩,
          paramsEq, restOk, wcLe, rfl, rfl, Reaches.skip cur.fst, laterOk, by
          simp only [enEq, hValInfo.1], hNext⟩

/-- A wide scalar parameter advances `ParamsAt` via either a frame store or a slot pair. -/
private theorem ParamsAt.step_scalar_wide {width : Width} {e : Entry width}
    {cur : ParamsCursor width} (at_ : ParamsAt e cur) :
    ∀ {s : Scalar} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass} {val : Val}
      {vals : List Val} {count index : Nat} {after : Alloc} {cells : EntryCells} {params : Params},
      cur.tys = .scalar s :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        width.bytes < s.bytes width →
        ParamClass.ofTy width index (.scalar s) = .ok cls →
        (paramView width e.mem cls (.scalar s) val (cur.words.take cls.wordCount)).represents =
          true →
        cls.wordCount ≤ cur.words.length →
        cur.alloc.dataMax ≤ e.flatFn.dataBytes →
        (∀ {a1 : Alloc} {rest : Params},
          lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 =
              .ok (rest, after) →
            a1.dataMax ≤ e.flatFn.dataBytes) →
        lowerParams width e.fn.body (.scalar s :: tys) (cls :: classes) cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells (.scalar s :: tys) (val :: vals) cur.nextLevel = some cells →
        ∃ step,
          ParamStepOut e cur (.scalar s) tys cls classes val vals count after cells params
            step := by
  intro s tys cls classes val vals count index after cells params tysEq classesEq valsEq hgt hc here
    wcLe fitsA fitsRest lowered entry
  have hnotle : ¬s.bytes width ≤ width.bytes := Nat.not_le_of_gt hgt
  simp only [ParamClass.ofTy, hnotle, ↓reduceIte, Except.ok.injEq] at hc
  subst hc
  obtain ⟨later, laterOk, hEnEq⟩ := entryCells_plain rfl entry
  simp only [lowerParams] at lowered
  split at lowered
  · obtain ⟨fw, hSt, hRest⟩ := lowerParams_frameWide_ok lowered
    obtain ⟨fstNext, reach, nextAt⟩ :=
      at_.frameWide tysEq classesEq valsEq hgt hSt.1 hSt.2.1 hSt.2.2 (fitsRest hRest.1)
    exact
      ⟨⟨⟨.scalar s, .frame fw.off, false⟩,
          seqs [.frameAddr fw.allocDataOut.nextSlot fw.off, fw.loStmt, fw.hiStmt], fw.rest,
          fw.allocHiOut, fstNext, val, [], later⟩,
        hRest.2, hRest.1, wcLe, rfl, rfl, reach, laterOk, by simp [hEnEq], nextAt⟩
  · obtain ⟨rest, restOk, paramsEq⟩ := lowerParams_skip_ok lowered
    exact
      at_.step_scalar_wide_slot tysEq classesEq valsEq hgt here wcLe fitsA restOk paramsEq laterOk
        hEnEq

/-- A reference parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_ref {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ex : Bool} {target : Ty} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass}
      {val : Val} {vals : List Val} {count index : Nat} {after : Alloc} {cells : EntryCells}
      {params : Params},
      cur.tys = .ref ex target :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        ParamClass.ofTy width index (.ref ex target) = .ok cls →
        (paramView width e.mem cls (.ref ex target) val (cur.words.take cls.wordCount)).represents =
          true →
        cls.wordCount ≤ cur.words.length →
        cur.alloc.dataMax ≤ e.flatFn.dataBytes →
        lowerParams width e.fn.body (.ref ex target :: tys) (cls :: classes) cur.slot count
            cur.alloc =
          .ok (params, after) →
        entryCells (.ref ex target :: tys) (val :: vals) cur.nextLevel = some cells →
        ∃ step,
          ParamStepOut e cur (.ref ex target) tys cls classes val vals count after cells params
            step := by
  intro ex target tys cls classes val vals count index after cells params tysEq classesEq valsEq hc
    here wcLe fitsA lowered entry
  simp only [ParamClass.ofTy] at hc
  split at hc
  · cases hc
  · obtain rfl : cls = .ref := (Except.ok.inj hc).symm
    simp only [lowerParams] at lowered
    obtain ⟨rest, restOk, paramsEq⟩ := lowerParams_skip_ok lowered
    obtain ⟨later, laterOk, hEnEq⟩ := entryCells_ref_step entry
    cases hw : cur.words with
    | nil => simp [hw, ParamClass.wordCount] at wcLe
    | cons addr
      ws =>
      have slotWord : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits addr := by
        simpa [hw] using at_.held 0 (by simp [hw])
      rw [hw] at here
      obtain ⟨bytes, henc⟩ : ∃ bytes, target.encode width val = some bytes := by
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
        split at here
        · exact ⟨_, ‹_›⟩
        · simp only [Bool.false_eq_true] at here
      have cellLookup :
        cellAt (cellsOf e.run cur.scope) cur.nextLevel = some ⟨target, .mem addr, ex⟩ := by
        have hT := at_.targets 0 ⟨target, .mem addr, ex⟩
        rw [tysEq, classesEq, valsEq, hw] at hT
        simpa [argsView, paramView, henc, targetCells, ParamClass.wordCount] using hT
      have hHome : homeIn e.run cur.scope ⟨cur.nextLevel, []⟩ = some ⟨addr, target, ex⟩ := by
        simp [homeIn, pathHome, cellLookup, selAddr]
      have hLt : cur.nextLevel < cur.st.cells.length := by
        rw [at_.inv.cells.1]
        exact (cellAt_index cellLookup).1
      have hNext :=
        at_.next (var := ⟨.ref ex target, .slot cur.slot, false⟩) (paramVal :=
          .ref ⟨cur.nextLevel, []⟩) (nextAlloc := cur.alloc) (fstNext := cur.fst) (preTargets :=
          [⟨target, .mem addr, ex⟩]) tysEq classesEq valsEq
          ⟨at_.inv,
            .ofSlots fitsA (by simp [varCell, Ty.isWide, Cell.slots, ParamClass.wordCount])
              (by simp),
            by simpa [varCell, Ty.isWide, Holds, Ty.admits, wordOf, refAddr, hHome] using slotWord,
            by simpa [Borrow.NoAlias.pointsBelow] using hLt, fun _ _ _ => rfl⟩
          wcLe (Nat.le_refl _)
          (fun spans => by simp [hw, paramView, henc, targetCells, ParamClass.wordCount])
      exact
        ⟨⟨⟨.ref ex target, .slot cur.slot, false⟩, .skip, rest, cur.alloc, cur.fst,
            .ref ⟨cur.nextLevel, []⟩, [⟨target, .mem addr, ex⟩], later⟩,
          paramsEq, restOk, wcLe, rfl, rfl, Reaches.skip cur.fst, laterOk, by simp [hEnEq], hNext⟩

/-- A slice parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_slice {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ex : Bool} {target : Ty} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass}
      {val : Val} {vals : List Val} {count index : Nat} {after : Alloc} {cells : EntryCells}
      {params : Params},
      cur.tys = .slice ex target :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        ParamClass.ofTy width index (.slice ex target) = .ok cls →
        (paramView width e.mem cls (.slice ex target) val
              (cur.words.take cls.wordCount)).represents =
          true →
        cls.wordCount ≤ cur.words.length →
        cur.alloc.dataMax ≤ e.flatFn.dataBytes →
        lowerParams width e.fn.body (.slice ex target :: tys) (cls :: classes) cur.slot count
            cur.alloc =
          .ok (params, after) →
        entryCells (.slice ex target :: tys) (val :: vals) cur.nextLevel = some cells →
        ∃ step,
          ParamStepOut e cur (.slice ex target) tys cls classes val vals count after cells params
            step := by
  intro ex target tys cls classes val vals count index after cells params tysEq classesEq valsEq hc
    here wcLe fitsA lowered entry
  simp only [ParamClass.ofTy] at hc
  split at hc
  · cases hc
  · obtain rfl : cls = .slice := (Except.ok.inj hc).symm
    simp only [lowerParams] at lowered
    obtain ⟨rest, restOk, paramsEq⟩ := lowerParams_skip_ok lowered
    obtain ⟨elems, later, hSl⟩ := entryCells_slice_step entry
    obtain ⟨rfl, hLaterOk⟩ := hSl.1
    cases hw : cur.words with
    | nil => simp [hw, ParamClass.wordCount] at wcLe
    | cons addr restW =>
      cases restW with
      | nil => simp [hw, ParamClass.wordCount] at wcLe
      | cons len ws =>
        rw [hw] at here
        obtain ⟨bytes, henc⟩ :
          ∃ bytes, (Ty.arr target elems.length).encode width (.agg elems) = some bytes := by
          simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
          split at here
          · exact ⟨_, ‹_›⟩
          · simp only [Bool.false_eq_true] at here
        have hLen : len = elems.length := by
          simp [paramView, henc, ParamClass.wordCount] at here
          exact here.1.1
        have cellLookup :
          cellAt (cellsOf e.run cur.scope) cur.nextLevel =
            some ⟨.arr target elems.length, .mem addr, ex⟩ := by
          have hT := at_.targets 0 ⟨.arr target elems.length, .mem addr, ex⟩
          rw [tysEq, classesEq, valsEq, hw] at hT
          simpa [argsView, paramView, henc, targetCells, ParamClass.wordCount] using hT
        have hHome :
          homeIn e.run cur.scope ⟨cur.nextLevel, []⟩ =
            some ⟨addr, .arr target elems.length, ex⟩ := by
          simp [homeIn, pathHome, cellLookup, selAddr]
        have h0 : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits addr := by
          simpa [hw] using at_.held 0 (by simp [hw])
        have h1 : cur.fst.frame.slots (cur.slot + 1) = BitVec.ofNat width.bits elems.length := by
          simpa [hw, hLen] using at_.held 1 (by simp [hw])
        have hSmall : elems.length < 2 ^ width.bits := by
          simpa [hLen] using at_.small len (by simp [hw])
        have hNext :=
          at_.next (var := ⟨.slice ex target, .slot cur.slot, false⟩) (paramVal :=
            .slice ⟨cur.nextLevel, []⟩ 0 elems.length) (nextAlloc := cur.alloc) (fstNext := cur.fst)
            (preTargets := [⟨.arr target elems.length, .mem addr, ex⟩]) tysEq classesEq valsEq
            ⟨at_.inv,
              .ofSlots fitsA (by simp [varCell, Ty.isWide, Cell.slots, ParamClass.wordCount])
                (by simp),
              by simpa [varCell, Ty.isWide, Holds, SliceHolds, hHome] using ⟨hSmall, h0, h1⟩, by
              simpa [Borrow.NoAlias.pointsBelow, at_.inv.cells.1] using (cellAt_index cellLookup).1,
              fun _ _ _ => rfl⟩
            wcLe (Nat.le_refl _)
            (fun spans => by simp [hw, hLen, paramView, henc, targetCells, ParamClass.wordCount])
        exact
          ⟨⟨⟨.slice ex target, .slot cur.slot, false⟩, .skip, rest, cur.alloc, cur.fst,
              .slice ⟨cur.nextLevel, []⟩ 0 elems.length,
              [⟨.arr target elems.length, .mem addr, ex⟩], later⟩,
            paramsEq, restOk, wcLe, rfl, rfl, Reaches.skip cur.fst, hLaterOk, by simp [hSl.2],
            hNext⟩

/-- A small aggregate parameter passed in one word and stored in the frame advances `ParamsAt`. -/
private theorem ParamsAt.step_agg {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ty : Ty} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass} {val : Val}
      {vals : List Val} {count index : Nat} {after : Alloc} {cells : EntryCells} {params : Params},
      cur.tys = ty :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        ty.isByRef = false →
        ty ≠ .unit →
        (∀ s, ty ≠ .scalar s) →
        ParamClass.ofTy width index ty = .ok cls →
        cls.wordCount ≤ cur.words.length →
        (∀ {a1 : Alloc} {rest : Params},
          lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 =
              .ok (rest, after) →
            a1.dataMax ≤ e.flatFn.dataBytes) →
        lowerParams width e.fn.body (ty :: tys) (cls :: classes) cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells (ty :: tys) (val :: vals) cur.nextLevel = some cells →
        ∃ step, ParamStepOut e cur ty tys cls classes val vals count after cells params step := by
  intro ty tys cls classes val vals count index after cells params tysEq classesEq valsEq hByRef
    hNotUnit hNotScalar hc wcLe fitsRest lowered entry
  obtain ⟨later, laterOk, hEnEq⟩ := entryCells_plain hByRef entry
  cases ty with
  | unit => exact (hNotUnit rfl).elim
  | scalar s => exact (hNotScalar s rfl).elim
  | ref _ _
  | slice _ _ => cases hByRef
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [ParamClass.ofTy] at hc
    split at hc
    · cases hc
    · rename_i hNoRef
      split at hc
      · obtain rfl : cls = .word _ := (Except.ok.inj hc).symm
        simp only [lowerParams] at lowered
        obtain ⟨fl, hSt, hRest⟩ :=
          lowerParams_frame_ok (by simpa [ParamClass.wordCount] using lowered)
        obtain ⟨fstNext, reach, nextAt⟩ :=
          at_.frame tysEq classesEq valsEq rfl (by omega)
            (by simpa [Lower.Ty.holdsRef, Bool.not_eq_true] using hNoRef) hByRef hNotUnit hSt.1
            hSt.2 (fitsRest hRest.1)
        exact
          ⟨⟨⟨_, .frame fl.off, false⟩,
              seqs [.frameAddr fl.allocDataOut.nextSlot fl.off, fl.storeStmt], fl.rest,
              fl.allocStoreOut, fstNext, val, [], later⟩,
            hRest.2, hRest.1, wcLe, rfl, rfl, reach, laterOk, by simp [hEnEq], nextAt⟩
      · cases hc

/-- A unit parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_unit {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {tys : List Ty} {cls : ParamClass} {classes : List ParamClass} {val : Val} {vals : List Val}
      {count index : Nat} {after : Alloc} {cells : EntryCells} {params : Params},
      cur.tys = .unit :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        ParamClass.ofTy width index .unit = .ok cls →
        (paramView width e.mem cls .unit val (cur.words.take cls.wordCount)).represents = true →
        cls.wordCount ≤ cur.words.length →
        cur.alloc.dataMax ≤ e.flatFn.dataBytes →
        lowerParams width e.fn.body (.unit :: tys) (cls :: classes) cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells (.unit :: tys) (val :: vals) cur.nextLevel = some cells →
        ∃ step,
          ParamStepOut e cur .unit tys cls classes val vals count after cells params step := by
  intro tys cls classes val vals count index after cells params tysEq classesEq valsEq hc here wcLe
    fitsA lowered entry
  obtain rfl : cls = .none := (Except.ok.inj hc).symm
  simp only [lowerParams] at lowered
  obtain ⟨rest, restOk, paramsEq⟩ := lowerParams_skip_ok lowered
  obtain ⟨later, laterOk, hEnEq⟩ := entryCells_plain rfl entry
  obtain rfl : val = .unit := by simpa [ParamClass.wordCount, paramView] using here
  have hNext :=
    at_.next (var := ⟨.unit, .none, false⟩) (paramVal := .unit) (nextAlloc := cur.alloc) (fstNext :=
      cur.fst) (preTargets := []) tysEq classesEq valsEq
      ⟨at_.inv, .ofSlots fitsA (by simp [varCell, Cell.slots]) (by simp), by simp [varCell, Holds],
        rfl, fun _ _ _ => rfl⟩
      (Nat.zero_le _) (Nat.le_refl _) (fun spans => targetCells_plain rfl)
  exact
    ⟨⟨⟨.unit, .none, false⟩, .skip, rest, cur.alloc, cur.fst, .unit, [], later⟩, paramsEq, restOk,
      wcLe, rfl, rfl, Reaches.skip cur.fst, laterOk, by simp [hEnEq], hNext⟩

/-- The code of one parameter binds it, leaving `ParamsAt` for the parameters after it, whose
code is lowered from there. -/
private theorem ParamsAt.step {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {ty : Ty} {tys : List Ty} {cls : ParamClass} {classes : List ParamClass} {val : Val}
      {vals : List Val} {count : Nat} {after : Alloc} {cells : EntryCells} {params : Params},
      cur.tys = ty :: tys →
        cur.classes = cls :: classes →
        cur.vals = val :: vals →
        lowerParams width e.fn.body (ty :: tys) (cls :: classes) cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells (ty :: tys) (val :: vals) cur.nextLevel = some cells →
        after.dataMax ≤ e.flatFn.dataBytes →
        ∃ step, ParamStepOut e cur ty tys cls classes val vals count after cells params step := by
  intro ty tys cls classes val vals count after cells params tysEq classesEq valsEq lowered entry
    fits
  obtain ⟨index, clsOk⟩ := at_.classOk
  rw [tysEq, classesEq] at clsOk
  obtain ⟨_, _, hCons⟩ := paramClasses_cons clsOk
  obtain ⟨rfl, rfl⟩ := List.cons.inj hCons.1
  have here :
    (paramView width e.mem cls ty val (cur.words.take cls.wordCount)).represents = true := by
    have hRep := at_.represents
    rw [tysEq, classesEq, valsEq] at hRep
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  have wcLe : cls.wordCount ≤ cur.words.length := by
    have := paramView_length here
    simp at this
    omega
  have fitsA : cur.alloc.dataMax ≤ e.flatFn.dataBytes :=
    Nat.le_trans
      (grows_lowerParams width e.fn.body (ty :: tys) (cls :: classes) cur.slot count cur.alloc
          params after lowered).size
      fits
  have fitsRest :
    ∀ {a1 : Alloc} {rest : Params},
      lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 =
          .ok (rest, after) →
        a1.dataMax ≤ e.flatFn.dataBytes :=
    fun {a1 rest} h =>
    Nat.le_trans
      (grows_lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 rest after
          h).size
      fits
  cases ty with
  | unit => exact at_.step_unit tysEq classesEq valsEq hCons.2.1 here wcLe fitsA lowered entry
  | scalar s =>
    by_cases hle : s.bytes width ≤ width.bytes
    · exact
        at_.step_scalar_narrow tysEq classesEq valsEq hle hCons.2.1 here wcLe fitsA fitsRest lowered
          entry
    · exact
        at_.step_scalar_wide tysEq classesEq valsEq (Nat.lt_of_not_ge hle) hCons.2.1 here wcLe fitsA
          fitsRest lowered entry
  | ref ex target =>
    exact at_.step_ref tysEq classesEq valsEq hCons.2.1 here wcLe fitsA lowered entry
  | slice ex target =>
    exact at_.step_slice tysEq classesEq valsEq hCons.2.1 here wcLe fitsA lowered entry
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    exact
      at_.step_agg tysEq classesEq valsEq rfl nofun (fun _ => nofun) hCons.2.1 wcLe fitsRest lowered
        entry

/-- Base case of `ParamsAt.entry` when no parameters remain. -/
private theorem ParamsAt.entry_nil {width : Width} {e : Entry width} {cur : ParamsCursor width}
    (at_ : ParamsAt e cur) :
    ∀ {count : Nat} {after : Alloc} {params : Params} {en : EntryCells},
      cur.tys = [] →
        lowerParams width e.fn.body cur.tys cur.classes cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells cur.tys cur.vals cur.nextLevel = some en →
        params.vars.map (·.ty) = cur.tys ∧
          (∀ v ∈ params.vars, v.writable = false) ∧
          ∃ fst',
            Reaches e.flat params.entry cur.fst fst' ∧
              Inv e.run { cur.scope with vars := params.vars.reverse ++ cur.scope.vars }
                { after with nextSlot := cur.slot + cur.words.length }
                { cur.st with cells := en.params.reverse ++ cur.st.cells } fst' := by
  intro count after params en hTys lowered entry
  rw [hTys] at lowered entry
  cases hCls : cur.classes with
  | cons _ _ =>
    rw [hCls] at lowered
    simp [lowerParams] at lowered
  | nil =>
    cases hVals : cur.vals with
    | cons _ _ =>
      rw [hVals] at entry
      simp [entryCells] at entry
    | nil =>
      rw [hCls] at lowered
      rw [hVals] at entry
      obtain ⟨hPar, hAft⟩ := M.pure_ok.1 lowered
      have hEn : en = ⟨[], []⟩ := by simpa only [entryCells, Option.some.injEq] using entry.symm
      have hWords : cur.words = [] := by
        have rep := at_.represents
        rw [hTys, hCls, hVals] at rep
        cases hw : cur.words with
        | nil => rfl
        | cons _ _ =>
          rw [hw] at rep
          simp only [argsView, Bool.false_eq_true] at rep
      exact
        ⟨by simp [← hPar, hTys], fun _ h => by simp [← hPar] at h,
          ⟨cur.fst, by simpa [← hPar] using Reaches.skip cur.fst, by
            simpa only [← hPar, ← hAft, hEn, hWords, List.reverse_nil, List.nil_append,
              List.length_nil, Nat.add_zero] using at_.inv⟩⟩

/-- The code of the parameters binds each of them, as `Inv.push` binds a variable. -/
private theorem ParamsAt.entry {width : Width} {e : Entry width} :
    ∀ {tys : List Ty} (cur : ParamsCursor width) {count : Nat} {after : Alloc} {params : Params}
      {en : EntryCells},
      cur.tys = tys →
        ParamsAt e cur →
        lowerParams width e.fn.body cur.tys cur.classes cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells cur.tys cur.vals cur.nextLevel = some en →
        after.dataMax ≤ e.flatFn.dataBytes →
        params.vars.map (·.ty) = cur.tys ∧
          (∀ v ∈ params.vars, v.writable = false) ∧
          ∃ fst',
            Reaches e.flat params.entry cur.fst fst' ∧
              Inv e.run { cur.scope with vars := params.vars.reverse ++ cur.scope.vars }
                { after with nextSlot := cur.slot + cur.words.length }
                { cur.st with cells := en.params.reverse ++ cur.st.cells } fst'
  | [], cur, _, _, _, _, hTys, at_, lowered, entry, _ => at_.entry_nil hTys lowered entry
  | ty :: tys, cur, count, after, params, en, hTys, at_, lowered, entry, fits => by
    rw [hTys] at lowered entry
    cases hCls : cur.classes with
    | nil =>
      rw [hCls] at lowered
      simp [lowerParams] at lowered
    | cons cls classes =>
      cases hVals : cur.vals with
      | nil =>
        rw [hVals] at entry
        simp [entryCells] at entry
      | cons val vals =>
        rw [hCls] at lowered
        rw [hVals] at entry
        obtain ⟨step, stepOut⟩ := at_.step hTys hCls hVals lowered entry fits
        obtain ⟨varTys, readOnly, hReach⟩ :=
          ParamsAt.entry
            { tys, classes, vals, words := cur.words.drop cls.wordCount,
              slot := cur.slot + cls.wordCount, nextLevel := cur.nextLevel + step.preTargets.length,
              alloc := step.nextAlloc, scope := cur.scope.push step.var,
              st := cur.st.push step.paramVal, fst := step.fstNext }
            rfl stepOut.nextAt stepOut.restOk stepOut.laterOk fits
        obtain ⟨fst', reachRest, inv⟩ := hReach
        rw [stepOut.paramsEq]
        refine
          ⟨by simp only [hTys, List.map_cons, stepOut.varTy, varTys], fun u hu =>
            (List.mem_cons.1 hu).elim (fun h => by simpa [h] using stepOut.varWritable)
              (readOnly u),
            fst', stepOut.reach.seq reachRest, ?_⟩
        have hWcLe : cls.wordCount ≤ cur.words.length := stepOut.wcLe
        rw [show
            cur.slot + cls.wordCount + (cur.words.drop cls.wordCount).length =
              cur.slot + cur.words.length
            by
            simp only [List.length_drop]
            omega] at inv
        simpa [Scope.push, State.push, stepOut.paramsList] using inv

/-- Entry cells, lowered parameter descriptors, and post-entry allocator for `Entry.Ok.paramsInv`.
This is data. -/
public structure ParamsInvSpec where
  /-- entry cells allocated for the parameters and targets -/
  cells : EntryCells
  /-- lowered parameter binding descriptors -/
  params : Params
  /-- allocator state after `lowerParams` -/
  after : Alloc

/-- Proof obligations for `Entry.Ok.paramsInv`. This is proof-only evidence. -/
public structure ParamsInvOk {width : Width} (e : Entry width) (spec : ParamsInvSpec) : Prop where
  /-- Core entry cells match the function parameters and arguments -/
  entry : entryCells e.fn.sig.params e.vals 0 = some spec.cells
  /-- `lowerParams` succeeded with `(spec.params, spec.after)` -/
  lowered :
    lowerParams width e.fn.body e.fn.sig.params e.conv.params e.hiddenCount e.fn.sig.params.length
        { nextSlot := e.conv.argWords } =
      .ok (spec.params, spec.after)
  /-- allocated data bytes fit within the function's data block -/
  fits : spec.after.dataMax ≤ e.flatFn.dataBytes

/-- At the end of the parameters' code, every parameter is bound and `Inv` holds of the scope
of the function's body, with the parameters' types. -/
public theorem Entry.Ok.paramsInv {width : Width} {e : Entry width} (ok : e.Ok)
    {spec : ParamsInvSpec} (req : ParamsInvOk e spec) :
    spec.params.vars.map (·.ty) = e.fn.sig.params ∧
      (∀ v ∈ spec.params.vars, v.writable = false) ∧
      ∃ fst',
        Reaches e.flat spec.params.entry e.start fst' ∧
          Inv e.run { e.scope with vars := spec.params.vars.reverse } spec.after
            { cells := spec.cells.params.reverse ++ spec.cells.targets.reverse, world := e.world,
              steps := 0 }
            fst' := by
  have hen := req.entry
  have lowered := req.lowered
  have fits := req.fits
  have len := ok.parts.1
  have hw : paramWords e.conv e.words = e.words.drop e.hiddenCount := by
    cases h : e.conv.result <;> simp [paramWords, Entry.hiddenCount, h]
  have argWords : e.conv.argWords = e.hiddenCount + (paramWords e.conv e.words).length := by
    rw [hw, List.length_drop, ← len]
    have : e.hiddenCount ≤ e.words.length := by
      rw [len]
      unfold Convention.argWords Entry.hiddenCount
      cases e.conv.result <;> dsimp only <;> omega
    omega
  let cur : ParamsCursor width :=
    { tys := e.fn.sig.params, classes := e.conv.params, vals := e.vals,
      words := paramWords e.conv e.words, slot := e.hiddenCount, nextLevel := 0,
      alloc := { nextSlot := e.conv.argWords }, scope := e.scope,
      st := { cells := spec.cells.targets.reverse, world := e.world, steps := 0 }, fst := e.start }
  have at_ : ParamsAt e cur :=
    { inv := ok.baseInv hen, classOk := ⟨0, (ofSig_parts ok.conv).1⟩, represents := ok.parts.2.1
      held := fun j h => by
        simp only [cur, hw, List.length_drop] at h ⊢
        simp [Entry.start, Flat.Frame.entry, List.getD_eq_getElem?_getD,
          show e.hiddenCount + j < e.words.length by omega]
      small := fun w h =>
        ok.small w
          (by
            simp only [cur, hw] at h
            exact List.mem_of_mem_drop h)
      below := by
        show e.hiddenCount + (paramWords e.conv e.words).length ≤ e.conv.argWords
        omega
      targets := fun k c h => by
        change (targetCells e.fn.sig.params e.vals e.args.spans)[k]? = some c at h
        rw [cellsOf_scope, Nat.zero_add, ← List.nil_append (List.reverse _),
          cellAt_targets (List.getElem?_eq_some_iff.1 h).1]
        exact h }
  obtain ⟨varTys, readOnly, hReach⟩ := ParamsAt.entry cur rfl at_ lowered hen fits
  obtain ⟨fst', reach, inv⟩ := hReach
  have g :=
    (grows_lowerParams width e.fn.body e.fn.sig.params e.conv.params e.hiddenCount
        e.fn.sig.params.length { nextSlot := e.conv.argWords } spec.params spec.after lowered).slots
  rw [show e.scope.vars = [] from rfl, List.append_nil] at inv
  have gSlots : e.conv.argWords ≤ spec.after.nextSlot := g
  exact
    ⟨varTys, readOnly, fst', reach,
      inv.realloc
        (inv.allocated.grow
          ⟨show e.hiddenCount + (paramWords e.conv e.words).length ≤ spec.after.nextSlot by omega,
            Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)⟩

end Millipede.Lower.Sim
