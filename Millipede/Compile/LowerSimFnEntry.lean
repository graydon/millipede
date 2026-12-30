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

/-- What a call shows of the target of one reference or slice parameter: its cell lies at the
span the caller passed, which holds the encoding of the target's value, a value of a type that
holds no reference, and ends below `2 ^ bits`. This is proof-only evidence. -/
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

/-- Inputs for inspecting one parameter's `paramView`. This is data. -/
private structure ParamViewIn (width : Width) where
  /-- memory inspected by `paramView` -/
  mem : Memory
  /-- ABI class of the parameter -/
  cls : ParamClass
  /-- Core type of the parameter -/
  ty : Ty
  /-- Core value of the parameter -/
  val : Val
  /-- machine words passed for the parameter -/
  words : List Nat

/-- A parameter not passed by reference passes no span. -/
private theorem paramView_span {width : Width} (inp : ParamViewIn width)
    (byRef : inp.ty.isByRef = false) :
    (paramView width inp.mem inp.cls inp.ty inp.val inp.words).span = none := by
  generalize inp.ty = ty at byRef ⊢
  generalize inp.cls = cls
  generalize inp.val = val
  generalize inp.words = words
  unfold paramView
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | cases byRef

/-- A parameter not passed by reference adds no cell to the targets. -/
private theorem targetCells_plain {width : Width} (inp : ParamViewIn width)
    (byRef : inp.ty.isByRef = false) {tys : List Ty} {vals : List Val} {spans : List Span} :
    targetCells (inp.ty :: tys) (inp.val :: vals)
        ((paramView width inp.mem inp.cls inp.ty inp.val inp.words).span.toList ++ spans) =
      [] ++ targetCells tys vals spans := by
  rw [paramView_span inp byRef]
  cases hty : inp.ty with
  | ref
  | slice =>
    rw [hty] at byRef
    cases byRef
  | _ => rfl

/-- Inputs for stepping `entryCells` past one parameter. This is data. -/
private structure EntryCellsStep where
  /-- head parameter type -/
  headTy : Ty
  /-- remaining parameter types -/
  tailTys : List Ty
  /-- head argument value -/
  headVal : Val
  /-- remaining argument values -/
  tailVals : List Val
  /-- next target cell level -/
  nextLevel : Nat

/-- A parameter not passed by reference adds its value to the parameters' values and no target. -/
private theorem entryCells_plain (step : EntryCellsStep) {en : EntryCells}
    (byRef : step.headTy.isByRef = false)
    (h :
      entryCells (step.headTy :: step.tailTys) (step.headVal :: step.tailVals) step.nextLevel =
        some en) :
    ∃ later,
      entryCells step.tailTys step.tailVals step.nextLevel = some later ∧
        en = ⟨step.headVal :: later.params, later.targets⟩ := by
  cases hty : step.headTy <;> simp only [hty, Ty.isByRef] at byRef h
  case ref | slice => cases byRef
  all_goals
    obtain ⟨later, hl, hEq⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
    exact ⟨later, hl, hEq.symm⟩

/-- A reference parameter adds its value as a target and a reference to its level. -/
private theorem entryCells_ref_step (step : EntryCellsStep) {ex : Bool} {target : Ty}
    {en : EntryCells} (hTy : step.headTy = .ref ex target)
    (h :
      entryCells (step.headTy :: step.tailTys) (step.headVal :: step.tailVals) step.nextLevel =
        some en) :
    ∃ later,
      entryCells step.tailTys step.tailVals (step.nextLevel + 1) = some later ∧
        en = ⟨.ref ⟨step.nextLevel, []⟩ :: later.params, step.headVal :: later.targets⟩ := by
  rw [hTy] at h
  obtain ⟨later, hl, hEq⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
  exact ⟨later, hl, hEq.symm⟩

/-- Unpacked result of `entryCells` on a slice parameter. This is proof-only evidence. -/
private structure EntrySliceOut (step : EntryCellsStep) (en : EntryCells) (elems : List Val)
    (later : EntryCells) : Prop where
  /-- head value is the slice aggregate -/
  valEq : step.headVal = .agg elems
  /-- remaining parameters produce `later` -/
  laterOk : entryCells step.tailTys step.tailVals (step.nextLevel + 1) = some later
  /-- entry cells prepend the slice value and aggregate target -/
  cellsEq :
    en = ⟨.slice ⟨step.nextLevel, []⟩ 0 elems.length :: later.params, .agg elems :: later.targets⟩

/-- A slice parameter adds its aggregate as a target and a slice to its level. -/
private theorem entryCells_slice_step (step : EntryCellsStep) {ex : Bool} {target : Ty}
    {en : EntryCells} (hTy : step.headTy = .slice ex target)
    (h :
      entryCells (step.headTy :: step.tailTys) (step.headVal :: step.tailVals) step.nextLevel =
        some en) :
    ∃ elems later, EntrySliceOut step en elems later := by
  rw [hTy] at h
  cases hval : step.headVal with
  | agg elems =>
    rw [hval] at h
    obtain ⟨later, hl, hEq⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
    exact ⟨elems, later, hval, hl, hEq.symm⟩
  | _ =>
    rw [hval] at h
    simp only [entryCells, reduceCtorEq] at h

/-- Words that represent a parameter are as many as its class takes. -/
private theorem paramView_length {width : Width} (inp : ParamViewIn width)
    (h : (paramView width inp.mem inp.cls inp.ty inp.val inp.words).represents = true) :
    inp.words.length = inp.cls.wordCount := by
  generalize hCls : inp.cls = cls at h ⊢
  generalize hTy : inp.ty = ty at h ⊢
  generalize hVal : inp.val = val at h ⊢
  generalize hWords : inp.words = words at h ⊢
  unfold paramView at h
  split at h <;>
    first
    | rfl
    | cases h

/-- Result of unpacking `paramClasses` on a non-empty parameter type list. This is proof-only
evidence. -/
private structure ParamConsOut (width : Width) (index : Nat) (ty : Ty) (tys : List Ty)
    (classes : List ParamClass) (head : ParamClass) (tail : List ParamClass) : Prop where
  /-- class list decomposes as `head :: tail` -/
  eq : classes = head :: tail
  /-- head parameter has class `head` -/
  headOk : ParamClass.ofTy width index ty = .ok head
  /-- remaining parameters have classes `tail` -/
  tailOk : paramClasses width (index + 1) tys = .ok tail

/-- The classes of a list of parameters are the first one's and then the others'. -/
private theorem paramClasses_cons {width : Width} {index : Nat} {ty : Ty} {tys : List Ty}
    {classes : List ParamClass} (h : paramClasses width index (ty :: tys) = .ok classes) :
    ∃ head tail, ParamConsOut width index ty tys classes head tail := by
  simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨head, hHead, hTail⟩ := h
  obtain ⟨tail, hRest, hEq⟩ := hTail
  exact ⟨head, tail, hEq.symm, hHead, hRest⟩

/-- Inputs for proving `TargetOk` for a reference parameter. This is data. -/
private structure RefTargetIn where
  /-- target machine width -/
  width : Width
  /-- entry memory -/
  mem : Memory
  /-- whether the reference is exclusive -/
  exclusive : Bool
  /-- referenced target type -/
  target : Ty
  /-- target value -/
  val : Val
  /-- remaining argument words -/
  words : List Nat
  /-- parameter index -/
  index : Nat

/-- Target cell validity for a reference parameter in `targets_ok`. -/
private theorem targetOk_of_ref {inp : RefTargetIn}
    (hc : ParamClass.ofTy inp.width inp.index (.ref inp.exclusive inp.target) = .ok .ref)
    (here :
      (paramView inp.width inp.mem .ref (.ref inp.exclusive inp.target) inp.val
            (inp.words.take ParamClass.ref.wordCount)).represents =
        true) :
    ∃ span,
      (paramView inp.width inp.mem .ref (.ref inp.exclusive inp.target) inp.val
              (inp.words.take ParamClass.ref.wordCount)).span =
          some span ∧
        TargetOk inp.width inp.mem ⟨inp.target, .mem span.addr, span.exclusive⟩ span inp.val := by
  cases inp with
  | mk width mem ex target val words index =>
    dsimp only at hc here ⊢
    simp only [ParamClass.ofTy] at hc
    split at hc
    · cases hc
    · rename_i hnr
      cases words with
      | nil => simp [paramView, ParamClass.wordCount] at here
      | cons addr
        ws =>
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
        split at here
        · rename_i bytes henc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at here
          refine ⟨⟨addr, bytes.length, ex⟩, rfl, ?_⟩
          exact
            ⟨rfl, rfl, by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using hnr,
              (Layout.roundTrip width _ _ _ henc).1, ⟨bytes, henc, here.1⟩, here.2⟩
        · cases here

/-- Inputs for proving `TargetOk` for a slice parameter. This is data. -/
private structure SliceTargetIn where
  /-- target machine width -/
  width : Width
  /-- entry memory -/
  mem : Memory
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- slice element type -/
  elem : Ty
  /-- slice elements -/
  elems : List Val
  /-- remaining argument words -/
  words : List Nat
  /-- parameter index -/
  index : Nat

/-- Target cell validity for a slice parameter in `targets_ok`. -/
private theorem targetOk_of_slice {inp : SliceTargetIn}
    (hc : ParamClass.ofTy inp.width inp.index (.slice inp.exclusive inp.elem) = .ok .slice)
    (here :
      (paramView inp.width inp.mem .slice (.slice inp.exclusive inp.elem) (.agg inp.elems)
            (inp.words.take ParamClass.slice.wordCount)).represents =
        true) :
    ∃ span,
      (paramView inp.width inp.mem .slice (.slice inp.exclusive inp.elem) (.agg inp.elems)
              (inp.words.take ParamClass.slice.wordCount)).span =
          some span ∧
        TargetOk inp.width inp.mem ⟨.arr inp.elem inp.elems.length, .mem span.addr, span.exclusive⟩
          span (.agg inp.elems) := by
  cases inp with
  | mk width mem ex elem elems words index =>
    dsimp only at hc here ⊢
    simp only [ParamClass.ofTy] at hc
    split at hc
    · cases hc
    · rename_i hnr
      rcases words with _ | ⟨addr, _ | ⟨len, ws⟩⟩
      · simp [paramView, ParamClass.wordCount] at here
      · simp [paramView, ParamClass.wordCount] at here
      · simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
        split at here
        · rename_i bytes henc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at here
          refine ⟨⟨addr, bytes.length, ex⟩, rfl, ?_⟩
          exact
            ⟨rfl, rfl, by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using hnr,
              (Layout.roundTrip width _ _ _ henc).1, ⟨bytes, henc, here.1.2⟩, here.2⟩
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
    obtain ⟨rfl, hHead, hTail⟩ := hCons
    simp only [argsView, Bool.and_eq_true] at rep ⊢
    obtain ⟨here, rest⟩ := rep
    cases byRef : ty.isByRef with
    | false =>
      obtain ⟨later, laterOk, rfl⟩ := entryCells_plain ⟨ty, tys, v, vals, next⟩ byRef entry
      rw [targetCells_plain ⟨mem, headCls, ty, v, words.take headCls.wordCount⟩ byRef,
        paramView_span ⟨mem, headCls, ty, v, words.take headCls.wordCount⟩ byRef]
      exact targets_ok (en := later) hTail rest laterOk
    | true =>
      cases ty <;> simp only [Ty.isByRef, Bool.false_eq_true] at byRef
      · rename_i ex target
        have hRef : headCls = .ref := by
          have hc := hHead
          simp only [ParamClass.ofTy] at hc
          split at hc <;> cases hc
          rfl
        subst hRef
        obtain ⟨later, laterOk, rfl⟩ :=
          entryCells_ref_step ⟨.ref ex target, tys, v, vals, next⟩ rfl entry
        obtain ⟨span, hSpan, tok⟩ :=
          targetOk_of_ref (inp := ⟨width, mem, ex, target, v, words, index⟩) hHead here
        rw [hSpan]
        exact ⟨tok, targets_ok hTail rest laterOk⟩
      · rename_i ex elem
        have hSl : headCls = .slice := by
          have hc := hHead
          simp only [ParamClass.ofTy] at hc
          split at hc <;> cases hc
          rfl
        subst hSl
        obtain ⟨elems, later, hOut⟩ :=
          entryCells_slice_step ⟨.slice ex elem, tys, v, vals, next⟩ rfl entry
        have hValEq := hOut.valEq
        have hCellsEq := hOut.cellsEq
        dsimp only at hValEq
        subst hValEq hCellsEq
        obtain ⟨span, hSpan, tok⟩ :=
          targetOk_of_slice (inp := ⟨width, mem, ex, elem, elems, words, index⟩) hHead here
        rw [hSpan]
        exact ⟨tok, targets_ok hTail rest hOut.laterOk⟩

/-- Witness for one indexed entry of `TargetsOk`. This is proof-only evidence. -/
private structure TargetAtIdx (width : Width) (mem : Memory) (spans : List Span) (vals : List Val)
    (idx : Nat) (cell : Cell) (span : Span) (val : Val) : Prop where
  /-- span at index `idx` -/
  spanAt : spans[idx]? = some span
  /-- value at index `idx` -/
  valAt : vals[idx]? = some val
  /-- target validity for the entry -/
  ok : TargetOk width mem cell span val

/-- Indexed view of `TargetsOk`. This is proof-only evidence. -/
private structure TargetsOkView (width : Width) (mem : Memory) (cells : List Cell)
    (spans : List Span) (vals : List Val) : Prop where
  /-- cells and values have the same length -/
  cellsLen : cells.length = vals.length
  /-- spans and values have the same length -/
  spansLen : spans.length = vals.length
  /-- every cell index has a matching valid span and value -/
  atIdx :
    ∀ idx cell,
      cells[idx]? = some cell → ∃ span val, TargetAtIdx width mem spans vals idx cell span val

/-- `TargetsOk` at each position of its lists, which have one length. -/
private theorem TargetsOk.view {width : Width} {mem : Memory} :
    ∀ {cs : List Cell} {ss : List Span} {vs : List Val},
      TargetsOk width mem cs ss vs → TargetsOkView width mem cs ss vs
  | [], [], [], _ => ⟨rfl, rfl, fun _ _ h => by simp at h⟩
  | c :: cs, s :: ss, v :: vs, ⟨here, rest⟩ => by
    have sub := TargetsOk.view rest
    refine ⟨congrArg (· + 1) sub.cellsLen, congrArg (· + 1) sub.spansLen, fun idx cell h => ?_⟩
    cases idx with
    | zero =>
      cases h
      exact ⟨s, v, ⟨rfl, rfl, here⟩⟩
    | succ idx =>
      obtain ⟨span, val, hAt⟩ := sub.atIdx idx cell h
      exact ⟨span, val, hAt.spanAt, hAt.valAt, hAt.ok⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- A target's cell spans exactly the span its parameter passes. -/
private theorem TargetOk.span {width : Width} {mem : Memory} {cell : Cell} {span : Span} {val : Val}
    (h : TargetOk width mem cell span val) : cell.span width = some span := by
  simp only [Cell.span, h.place, h.writable, ← h.len]

/-- Query for pairwise disjointness of two spans in an `exclusiveApart` list. This is data. -/
private structure ApartQuery where
  /-- span list -/
  spans : List Span
  /-- first index -/
  idx1 : Nat
  /-- second index -/
  idx2 : Nat
  /-- first span -/
  span1 : Span
  /-- second span -/
  span2 : Span

/-- Proof obligations for `exclusiveApart_get`. This is proof-only evidence. -/
private structure ApartQueryOk (query : ApartQuery) : Prop where
  /-- list satisfies `exclusiveApart` -/
  apart : exclusiveApart query.spans = true
  /-- indices are distinct -/
  ne : query.idx1 ≠ query.idx2
  /-- first span is at `idx1` -/
  at1 : query.spans[query.idx1]? = some query.span1
  /-- second span is at `idx2` -/
  at2 : query.spans[query.idx2]? = some query.span2
  /-- at least one span is exclusive -/
  either : (query.span1.exclusive || query.span2.exclusive) = true

/-- Two spans of a list whose exclusive spans are apart are apart when either is exclusive. -/
private theorem exclusiveApart_get (query : ApartQuery) (ok : ApartQueryOk query) :
    query.span1.disjoint query.span2 = true := by
  have apart := ok.apart
  simp only [exclusiveApart, List.all_eq_true, List.mem_range] at apart
  have hPair :=
    apart query.idx1 (List.getElem?_eq_some_iff.1 ok.at1).1 query.idx2
      (List.getElem?_eq_some_iff.1 ok.at2).1
  simp only [List.getD_eq_getElem?_getD, ok.at1, ok.at2, Bool.or_eq_true] at hPair
  rcases hPair with h | h
  · cases hx : query.span1.exclusive <;> cases hy : query.span2.exclusive
    · have either := ok.either
      simp only [hx, hy, Bool.false_or, Bool.false_eq_true] at either
    all_goals
      simp only [Option.getD_some, hx, hy, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, or_false, beq_iff_eq] at h
      exact absurd h ok.ne
  · exact h

/-- The bytes of a target's span may be read, and written when the span is exclusive. -/
private theorem TargetOk.access {width : Width} {mem : Memory} {cell : Cell} {span : Span}
    {val : Val} (h : TargetOk width mem cell span val) :
    mem.readable span.addr span.len = true ∧
      (span.exclusive = true → mem.writable span.addr span.len = true) := by
  obtain ⟨bytes, enc, held⟩ := h.holds
  have hLen := h.len
  rw [hLen, ← (Layout.roundTrip width _ _ _ enc).1]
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

/-- One call of a lowered function: the contexts, the function and its lowering, where its data
block lies, the free stack, the function's convention, and the arguments, world, words and memory
the caller passes. This is data. -/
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

/-- The Flat state at entry: the words in the first slots and the data block a new region. -/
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
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h ⊢
  revert h
  simp only [and_imp]
  intro hLen hRep hHid hApart
  exact ⟨hLen, hRep, fun span hs => by simpa [hs] using hHid, hApart, rfl⟩

/-- Entry view spans equal the argument spans followed by the optional hidden span. -/
public theorem Ok.spansEq (ok : e.Ok) :
    e.view.spans = e.args.spans ++ (hiddenSpan e.conv e.words).toList := by
  have h := ok.represents
  simp only [view, callView] at h ⊢
  rfl

/-- Any hidden return span at entry is writable and ends within the address space. -/
private theorem Ok.hiddenOk (ok : e.Ok) :
    ∀ span,
      hiddenSpan e.conv e.words = some span →
        e.mem.writable span.addr span.len = true ∧ span.addr + span.len ≤ 2 ^ width.bits := by
  have h := ok.represents
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h
  revert h
  simp only [and_imp]
  intro _ _ hHid _ span hs
  simpa [hs] using hHid

/-- All exclusive spans at entry lie apart. -/
private theorem Ok.apart (ok : e.Ok) :
    exclusiveApart (e.args.spans ++ (hiddenSpan e.conv e.words).toList) = true := by
  have h := ok.represents
  simp only [view, callView, Bool.and_eq_true] at h
  exact h.2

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
  have tv := (ok.targets hen).view
  rw [cellsOf_scope] at hc
  have hi : idx < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
    simpa using (List.getElem?_eq_some_iff.1 hc).1
  rw [List.getElem?_reverse hi] at hc
  obtain ⟨span, val, hAt⟩ := tv.atIdx _ cell hc
  refine ⟨span, val, ⟨hi, hAt.spanAt, ?_, hAt.ok⟩⟩
  have hLen := tv.cellsLen
  rw [List.getElem?_reverse (by omega), ← hLen]
  exact hAt.valAt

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
  have spansEq := ok.spansEq
  simp only [run, spansEq, List.mem_append, List.mem_of_getElem? ta.spanAt, true_or]

/-- The hidden result buffer at entry satisfies `HiddenOk`. -/
private theorem Ok.baseHiddenOk (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) : HiddenOk e.run e.scope e.start.mem := by
  have hiddenOk := ok.hiddenOk
  have apart := ok.apart
  have spansEq := ok.spansEq
  intro bytes h
  obtain ⟨_, _, hs⟩ := ok.hiddenSpan h
  obtain ⟨writable, fits⟩ := hiddenOk _ hs
  refine ⟨fits, access_cons.2 writable, fun a lo hi => ?_, fun cell hc span' hs' => ?_⟩
  · refine
      ⟨ok.baseNotFree (Memory.readable_of_writable writable) lo hi, ⟨e.run.hidden, bytes, true⟩, ?_,
        rfl, by simp [Span.contains, lo, hi]⟩
    show _ ∈ e.view.spans
    rw [spansEq, hs]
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
      exclusiveApart_get
        ⟨e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList,
          (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - idx, e.args.spans.length,
          span', ⟨e.run.hidden, bytes, true⟩⟩
        ⟨apart,
          show
            (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - idx ≠ e.args.spans.length
            by omega,
          app, by simp [hs], by simp⟩

/-- Two distinct target cells at entry are apart whenever either is exclusive. -/
private theorem Ok.baseApart (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    ∀ (i j : Nat),
      i ≠ j →
        ∀ s t,
          ((cellsOf e.run e.scope)[i]?.bind (Cell.span width)) = some s →
            ((cellsOf e.run e.scope)[j]?.bind (Cell.span width)) = some t →
            (s.exclusive || t.exclusive) = true → s.disjoint t = true := by
  have apart := ok.apart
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
    exclusiveApart_get
      ⟨e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList,
        (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - i,
        (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - j, s, t⟩
      ⟨apart,
        show
          (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - i ≠
            (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - j
          by omega,
        appA, appB, either⟩

/-- At entry, with only the targets' cells in scope, `Inv` holds. -/
private theorem Ok.baseInv (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    Inv e.run e.scope { nextSlot := e.hiddenCount }
      { cells := en.targets.reverse, world := e.world, steps := 0 } e.start := by
  have tv := (ok.targets hen).view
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
        ⟨by simp [cellsOf_scope, tv.cellsLen], fun idx cell v hc hv => by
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
            simpa [cellsOf_scope, tv.cellsLen] using (List.getElem?_eq_some_iff.1 hv).1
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

/-- Where the code of the parameters stands at cursor `cur`: the parameters before are bound,
`Inv` holds with the slots from `cur.slot` not yet in use, and those slots hold `cur.words`.
This is proof-only evidence. -/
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

/-- What binding one parameter of `wordCount` words leaves after its code: `Inv` before it is
bound, a new home that holds its value, which points below its cell, and the slots of the words
after it kept. This is proof-only evidence. -/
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

/-- Transition step advancing a `ParamsCursor` by one bound parameter. This is data. -/
private structure ParamAdvance (width : Width) where
  /-- head parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- head ABI class -/
  cls : ParamClass
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- head Core argument value -/
  argVal : Val
  /-- bound Core parameter value -/
  paramVal : Val
  /-- remaining Core argument values -/
  vals : List Val
  /-- post-parameter allocator -/
  nextAlloc : Alloc
  /-- post-parameter Flat state -/
  fstNext : Flat.State width.bits
  /-- bound variable -/
  var : Var
  /-- target cells consumed by this parameter -/
  preTargets : List Cell

/-- Proof obligations for `ParamsAt.next`. This is proof-only evidence. -/
private structure ParamAdvanceOk {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (adv : ParamAdvance width) : Prop where
  /-- cursor types start with `adv.ty` -/
  tysEq : cur.tys = adv.ty :: adv.tys
  /-- cursor classes start with `adv.cls` -/
  classesEq : cur.classes = adv.cls :: adv.classes
  /-- cursor values start with `adv.argVal` -/
  valsEq : cur.vals = adv.argVal :: adv.vals
  /-- parameter binding evidence -/
  bound : Bound e cur adv.cls.wordCount adv.nextAlloc adv.fstNext adv.var adv.paramVal
  /-- word list is long enough for `adv.cls` -/
  wcLe : adv.cls.wordCount ≤ cur.words.length
  /-- allocator nextSlot did not shrink -/
  grows : cur.alloc.nextSlot ≤ adv.nextAlloc.nextSlot
  /-- target cells shift by `adv.preTargets` -/
  shift :
    ∀ spans,
      targetCells (adv.ty :: adv.tys) (adv.argVal :: adv.vals)
          ((paramView width e.mem adv.cls adv.ty adv.argVal
                (cur.words.take adv.cls.wordCount)).span.toList ++
            spans) =
        adv.preTargets ++ targetCells adv.tys adv.vals spans

/-- Binding a parameter moves `ParamsAt` to the parameters after it. -/
private theorem ParamsAt.next {width : Width} {e : Entry width} {cur : ParamsCursor width}
    {adv : ParamAdvance width} (at_ : ParamsAt e cur) (ok : ParamAdvanceOk e cur adv) :
    ParamsAt e
      { tys := adv.tys, classes := adv.classes, vals := adv.vals,
        words := cur.words.drop adv.cls.wordCount, slot := cur.slot + adv.cls.wordCount,
        nextLevel := cur.nextLevel + adv.preTargets.length, alloc := adv.nextAlloc,
        scope := cur.scope.push adv.var, st := cur.st.push adv.paramVal, fst := adv.fstNext } := by
  have inv := at_.inv
  obtain ⟨index, cls'⟩ := at_.classOk
  rw [ok.tysEq, ok.classesEq] at cls'
  obtain ⟨_, _, hCons⟩ := paramClasses_cons cls'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hCons.eq
  have rep := at_.represents
  have targets := at_.targets
  rw [ok.tysEq, ok.classesEq, ok.valsEq] at rep targets
  simp only [argsView, Bool.and_eq_true] at rep targets
  have down : Borrow.NoAlias.pointsDown (cur.st.push adv.paramVal) = true :=
    pointsDown_iff.2 fun i w h => by
      have hdown := pointsDown_iff.1 inv.refsDown
      cases i with
      | zero =>
        simp only [State.push, List.getElem?_cons_zero, Option.some.injEq] at h
        rw [← h]
        exact ok.bound.below
      | succ
        i =>
        simp only [State.push, List.length_cons, List.getElem?_cons_succ, Nat.add_sub_cancel] at h ⊢
        rw [Nat.add_comm i 1, ← Nat.sub_sub]
        exact hdown i w h
  refine
    ⟨ok.bound.inv.push ok.bound.home ok.bound.holds down, ⟨_, hCons.tailOk⟩, rep.2, fun j h => ?_,
      fun w h => at_.small w (List.mem_of_mem_drop h), by
      have := at_.below
      have := ok.grows
      have := ok.wcLe
      simp only [List.length_drop]
      omega, fun k c h => ?_⟩
  · simp only [List.length_drop] at h
    have := at_.below
    have := ok.wcLe
    rw [Nat.add_assoc, ok.bound.slots _ (by omega) (by omega), at_.held _ (by omega),
      List.getElem_drop]
  · have whole :=
      targets (adv.preTargets.length + k) c
        (by
          rw [ok.shift, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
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

/-- Context for `FreshHome.ofSlots`. This is data. -/
private structure SlotHomeCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current allocator state -/
  alloc : Alloc
  /-- starting slot index -/
  slot : Nat
  /-- number of slots occupied by the parameter -/
  wordCount : Nat
  /-- variable being bound -/
  var : Var

/-- A parameter kept in its own slots, which are the slots from its first word's, has a new
home and allocates nothing. -/
private theorem FreshHome.ofSlots {width : Width} {ctx : SlotHomeCtx width}
    (fits : ctx.alloc.dataMax ≤ ctx.run.dataBytes)
    (slots :
      ∀ n ∈ (varCell width ctx.run.dataAddr ctx.var).slots,
        ctx.slot ≤ n ∧ n < ctx.slot + ctx.wordCount)
    (notFrame : ∀ off, ctx.var.home ≠ .frame off) :
    FreshHome ctx.run { ctx.alloc with nextSlot := ctx.slot }
      { ctx.alloc with nextSlot := ctx.slot + ctx.wordCount } ctx.var :=
  ⟨⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩, fits, slots,
    fun off h => absurd h (notFrame off)⟩

/-- Lowered pieces of a single-word parameter stored into the data block. This is data. -/
private structure FrameParamSpec where
  /-- parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- byte count passed in the word -/
  byteCount : Nat
  /-- remaining parameter classes -/
  classes : List ParamClass
  /-- argument value -/
  val : Val
  /-- remaining argument values -/
  vals : List Val
  /-- frame offset allocated for the parameter -/
  off : Nat
  /-- allocator after `allocData` -/
  allocDataOut : Alloc
  /-- allocator after `wordToBytes` -/
  allocStoreOut : Alloc
  /-- statement storing the word's bytes -/
  storeStmt : Flat.Stmt

/-- Proof obligations for `ParamsAt.frame`. This is proof-only evidence. -/
private structure FrameParamReady {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (spec : FrameParamSpec) : Prop where
  /-- cursor types match -/
  tysEq : cur.tys = spec.ty :: spec.tys
  /-- cursor classes match -/
  classesEq : cur.classes = .word spec.byteCount :: spec.classes
  /-- cursor values match -/
  valsEq : cur.vals = spec.val :: spec.vals
  /-- byte count equals type size -/
  sized : spec.byteCount = spec.ty.size width
  /-- type fits in a machine word -/
  small : spec.ty.size width ≤ width.bytes
  /-- type holds no reference -/
  noRef : Ty.holdsRef spec.ty = false
  /-- type is passed by value -/
  byRef : spec.ty.isByRef = false
  /-- type is not `Unit` -/
  notUnit : spec.ty ≠ .unit
  /-- frame allocation succeeds -/
  allocOk : allocData width spec.ty cur.alloc = .ok (spec.off, spec.allocDataOut)
  /-- byte store lowers -/
  writeOk :
    wordToBytes width.bytes spec.byteCount (.slot cur.slot) spec.allocDataOut.nextSlot 0
        { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 } =
      .ok (spec.storeStmt, spec.allocStoreOut)
  /-- data block fits post-store allocation -/
  fits : spec.allocStoreOut.dataMax ≤ e.flatFn.dataBytes

/-- Outcome of allocating and storing a single-word parameter into the data block. This is
proof-only evidence. -/
private structure FrameStoreOut {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (spec : FrameParamSpec) (fstNext : Flat.State width.bits) : Prop where
  /-- frame setup and byte store reach `fstNext` -/
  reach :
    Reaches e.flat (seqs [.frameAddr spec.allocDataOut.nextSlot spec.off, spec.storeStmt]) cur.fst
      fstNext
  /-- state invariant holds at `fstNext` -/
  inv : Inv e.run cur.scope { cur.alloc with nextSlot := cur.slot } cur.st fstNext
  /-- fresh home for the frame-stored parameter -/
  freshHome :
    FreshHome e.run { cur.alloc with nextSlot := cur.slot }
      { spec.allocStoreOut with nextSlot := cur.slot + 1 } ⟨spec.ty, .frame spec.off, false⟩
  /-- frame cell holds `spec.val` -/
  holds :
    Holds width (homeIn e.run cur.scope) fstNext
      (varCell width e.run.dataAddr ⟨spec.ty, .frame spec.off, false⟩) spec.val
  /-- allocated slots below `cur.alloc.nextSlot` are unchanged -/
  keptSlots : ∀ n, n < cur.alloc.nextSlot → fstNext.frame.slots n = cur.fst.frame.slots n
  /-- slot counter grew to `spec.allocStoreOut.nextSlot` -/
  slotsLe : cur.alloc.nextSlot ≤ spec.allocStoreOut.nextSlot

/-- Inputs for storing a decoded word parameter into its frame home. This is data. -/
private structure FrameStoreWord (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- current parameter cursor -/
  cur : ParamsCursor width
  /-- lowered frame parameter specification -/
  spec : FrameParamSpec
  /-- argument word value -/
  wordVal : Nat
  /-- encoded bytes of the value -/
  bytes : List UInt8

/-- Proof obligations for `ParamsAt.frame_store`. This is proof-only evidence. -/
private structure FrameStoreIn {width : Width} (w : FrameStoreWord width) : Prop where
  /-- `ParamsAt` holds at `w.cur` -/
  at_ : ParamsAt w.entry w.cur
  /-- frame parameter lowering obligations -/
  ready : FrameParamReady w.entry w.cur w.spec
  /-- `w.bytes` encodes `w.spec.val` -/
  enc : w.spec.ty.encode width w.spec.val = some w.bytes
  /-- low bits of `w.wordVal` match `bytesToNat w.bytes` -/
  rep : w.wordVal % 2 ^ (8 * w.bytes.length) = Layout.bytesToNat w.bytes
  /-- parameter slot holds `w.wordVal` -/
  word : w.cur.fst.frame.slots w.cur.slot = BitVec.ofNat width.bits w.wordVal
  /-- `w.wordVal` fits in a machine word -/
  wSmall : w.wordVal < 2 ^ width.bits
  /-- parameter slot is below `w.cur.alloc.nextSlot` -/
  slotBelow : w.cur.slot < w.cur.alloc.nextSlot

/-- Preconditions for writing a single-word parameter into its allocated frame home. This is
proof-only evidence. -/
private structure FrameStoreWriteIn {width : Width} (w : FrameStoreWord width)
    (fstQ : Flat.State width.bits) : Prop where
  /-- parameter store inputs -/
  storeIn : FrameStoreIn w
  /-- `wordToBytes` lowering equation -/
  writeSized :
    wordToBytes width.bytes (w.spec.ty.size width) (.slot w.cur.slot) w.spec.allocDataOut.nextSlot 0
        { w.spec.allocDataOut with nextSlot := w.spec.allocDataOut.nextSlot + 1 } =
      .ok (w.spec.storeStmt, w.spec.allocStoreOut)
  /-- `fstQ` only touched fresh slots -/
  freshQ : OnlyFresh w.cur.alloc w.cur.fst fstQ
  /-- destination is ready to store `w.spec.ty` -/
  storeReady :
    StoreReady w.entry.run w.cur.scope
      { w.spec.allocDataOut with nextSlot := w.spec.allocDataOut.nextSlot + 1 } w.cur.st fstQ
      w.spec.ty (.mem w.spec.allocDataOut.nextSlot 0)

/-- Post-write outcome of storing a single-word parameter into its frame home. This is proof-only
evidence. -/
private structure FrameStoreWriteOut {width : Width} (w : FrameStoreWord width)
    (fstQ fst' : Flat.State width.bits) : Prop where
  /-- store statement reaches `fst'` -/
  reach : Reaches w.entry.flat w.spec.storeStmt fstQ fst'
  /-- slots below `allocDataOut.nextSlot + 1` keep their values -/
  slots : ∀ n, n < w.spec.allocDataOut.nextSlot + 1 → fst'.frame.slots n = fstQ.frame.slots n
  /-- state invariant holds after the store -/
  inv :
    Inv w.entry.run w.cur.scope
      { w.spec.allocDataOut with nextSlot := w.spec.allocDataOut.nextSlot + 1 } w.cur.st fst'
  /-- frame home holds `w.spec.val` -/
  holds :
    ∀ cell,
      destCell fst' w.spec.ty (.mem w.spec.allocDataOut.nextSlot 0) = some cell →
        Holds width (homeIn w.entry.run w.cur.scope) fst' cell w.spec.val

/-- Execute `wordToBytes` into an allocated frame home for a single-word parameter. -/
private theorem ParamsAt.frame_store_write {width : Width} {w : FrameStoreWord width}
    {fstQ : Flat.State width.bits} (wr : FrameStoreWriteIn w fstQ) :
    ∃ fst', FrameStoreWriteOut w fstQ fst' := by
  have inp := wr.storeIn
  have len := (Layout.roundTrip width _ _ _ inp.enc).1
  have g0 :=
    grows_allocData width w.spec.ty w.cur.alloc w.spec.off w.spec.allocDataOut inp.ready.allocOk
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  obtain ⟨fst', reach, fresh⟩ :=
    wordToBytes_reaches (ctx := w.entry.flat) (by simpa [wb] using wr.writeSized)
      { bits := width.valid, small := inp.ready.small, dstBelow := by simp,
        wordBelow := fun n h => by
          cases h
          have hSlots : w.cur.alloc.nextSlot ≤ w.spec.allocDataOut.nextSlot := g0.slots
          have hBelow : w.cur.slot < w.cur.alloc.nextSlot := inp.slotBelow
          show w.cur.slot < w.spec.allocDataOut.nextSlot + 1
          omega
        fits := by
          rcases Nat.eq_zero_or_pos (w.spec.ty.size width) with zero | pos
          · have := (fstQ.frame.slots w.spec.allocDataOut.nextSlot).isLt
            simp [zero]
            omega
          · exact (DestOk.room wr.storeReady pos).1
        writable := by
          rcases Nat.eq_zero_or_pos (w.spec.ty.size width) with zero | pos
          · simp [zero, Memory.writable]
          · exact (DestOk.room wr.storeReady pos).2 }
  rw [show (Flat.Operand.slot w.cur.slot).eval fstQ.frame = BitVec.ofNat width.bits w.wordVal by
      simp [wr.freshQ.slots w.cur.slot inp.slotBelow, inp.word],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt inp.wSmall, ← len, ←
    natBytes_bytesToNat (Memory.natBytes w.wordVal w.bytes.length), Layout.bytesToNat_natBytes,
    Memory.natBytes_length,
    show (256 : Nat) ^ w.bytes.length = 2 ^ (8 * w.bytes.length) by rw [Nat.pow_mul], inp.rep,
    natBytes_bytesToNat] at fresh
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh wr.storeReady
      ⟨w.bytes, by simpa [Ty.encodeIn_eq width _ _ inp.ready.noRef] using inp.enc, by
        simpa [effectiveAddr] using fresh⟩
  exact ⟨fst', reach, fun n hi => fresh.slots n hi, invS, holdsS⟩

/-- Allocate the frame home and store a single-word parameter's bytes into it. -/
private theorem ParamsAt.frame_store {width : Width} {w : FrameStoreWord width}
    (inp : FrameStoreIn w) : ∃ fstNext, FrameStoreOut w.entry w.cur w.spec fstNext := by
  have writeSized :
    wordToBytes width.bytes (w.spec.ty.size width) (.slot w.cur.slot) w.spec.allocDataOut.nextSlot 0
        { w.spec.allocDataOut with nextSlot := w.spec.allocDataOut.nextSlot + 1 } =
      .ok (w.spec.storeStmt, w.spec.allocStoreOut) := by
    rw [← inp.ready.sized]
    exact inp.ready.writeOk
  have g2 :=
    grows_wordToBytes width.bytes (w.spec.ty.size width) (.slot w.cur.slot)
      w.spec.allocDataOut.nextSlot 0 _ w.spec.storeStmt w.spec.allocStoreOut writeSized
  have invA : Inv w.entry.run w.cur.scope w.cur.alloc w.cur.st w.cur.fst :=
    inp.at_.inv.realloc
      (inp.at_.inv.allocated.grow
        ⟨Nat.le_of_lt inp.slotBelow, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _,
          Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans g2.size inp.ready.fits
  obtain ⟨fstQ, reachQ, hHome⟩ :=
    letHome invA (nv := ⟨w.spec.ty, .frame w.spec.off, false⟩)
      (.frame w.spec.off w.spec.allocDataOut
        (fun _ _ h => by
          dsimp only at h
          have := inp.ready.byRef
          rw [h] at this
          simp [Ty.isByRef] at this)
        inp.ready.notUnit (by simpa [inp.at_.inv.scopeWidth] using inp.ready.allocOk))
      fitsQ
  have freshQ := hHome.fresh
  have home := hHome.home
  have gH := (home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have storeReady :
    StoreReady w.entry.run w.cur.scope
      { w.spec.allocDataOut with nextSlot := w.spec.allocDataOut.nextSlot + 1 } w.cur.st fstQ
      w.spec.ty (.mem w.spec.allocDataOut.nextSlot 0) :=
    ⟨(freshQ.inv invA).realloc (invA.allocated.grow gH), home.dest, fitsQ⟩
  obtain ⟨fst', wrOut⟩ := ParamsAt.frame_store_write ⟨inp, writeSized, freshQ, storeReady⟩
  have fh := home.fresh w.spec.allocStoreOut g2 inp.ready.fits
  exact
    ⟨fst', reachQ.seqs_cons wrOut.reach, wrOut.inv.realloc inp.at_.inv.allocated,
      ⟨⟨by simp, fh.grows.top, fh.grows.size, fh.grows.fit, fh.grows.align, fh.grows.work⟩, fh.fits,
        by simp [varCell, Cell.slots], fh.bytes⟩,
      home.holds _ fst' w.spec.val
        (by simp [destReads, wrOut.slots w.spec.allocDataOut.nextSlot (by simp)])
        (fun h => absurd h inp.ready.notUnit) wrOut.holds,
      fun n hi => by rw [wrOut.slots n (Nat.lt_of_lt_of_le hi gH.slots), freshQ.slots n hi],
      Nat.le_trans gH.slots g2.slots⟩

/-- A parameter passed in one word and kept in the data block is bound by its code, leaving
`ParamsAt` for the parameters after it. -/
private theorem ParamsAt.frame {width : Width} {e : Entry width} {cur : ParamsCursor width}
    {spec : FrameParamSpec} (at_ : ParamsAt e cur) (ready : FrameParamReady e cur spec) :
    ∃ fstNext,
      Reaches e.flat (seqs [.frameAddr spec.allocDataOut.nextSlot spec.off, spec.storeStmt]) cur.fst
          fstNext ∧
        ParamsAt e
          { tys := spec.tys, classes := spec.classes, vals := spec.vals, words := cur.words.drop 1,
            slot := cur.slot + 1, nextLevel := cur.nextLevel + ([] : List Cell).length,
            alloc := spec.allocStoreOut, scope := cur.scope.push ⟨spec.ty, .frame spec.off, false⟩,
            st := cur.st.push spec.val, fst := fstNext } := by
  have here :
    (paramView width e.mem (.word (spec.ty.size width)) spec.ty spec.val
          (cur.words.take 1)).represents =
      true := by
    have hRep := at_.represents
    rw [ready.tysEq, ready.classesEq, ready.valsEq, ready.sized] at hRep
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  cases hw : cur.words with
  | nil =>
    have hLen :=
      paramView_length ⟨e.mem, .word (spec.ty.size width), spec.ty, spec.val, []⟩
        (by simpa [hw] using here)
    simp [ParamClass.wordCount] at hLen
  | cons wordVal
    ws =>
    obtain ⟨bytes, enc, rep⟩ :
      ∃ bytes,
        spec.ty.encode width spec.val = some bytes ∧
          wordVal % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes :=
      by
      simp only [hw, paramView, List.take_succ_cons, List.take_zero] at here
      split at here <;> try cases here
      exact ⟨_, ‹_›, by simpa [← (Layout.roundTrip width _ _ _ ‹_›).1] using here⟩
    have word : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits wordVal := by
      simpa [hw] using at_.held 0 (by simp [hw])
    have wSmall : wordVal < 2 ^ width.bits := at_.small wordVal (by simp [hw])
    have slotBelow : cur.slot < cur.alloc.nextSlot := by
      have := at_.below
      simp [hw] at this
      omega
    obtain ⟨fst', stOut⟩ :=
      ParamsAt.frame_store (w := ⟨e, cur, spec, wordVal, bytes⟩)
        ⟨at_, ready, enc, rep, word, wSmall, slotBelow⟩
    refine ⟨fst', stOut.reach, ?_⟩
    simpa [ParamClass.wordCount, hw] using
      at_.next (adv :=
        ⟨spec.ty, spec.tys, .word spec.byteCount, spec.classes, spec.val, spec.val, spec.vals,
          spec.allocStoreOut, fst', ⟨spec.ty, .frame spec.off, false⟩, []⟩)
        ⟨ready.tysEq, ready.classesEq, ready.valsEq,
          ⟨stOut.inv, stOut.freshHome, stOut.holds,
            Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
              (Borrow.NoAlias.encode_refFree width _ _ _ enc),
            fun n _ hi => stOut.keptSlots n hi⟩,
          by simp [hw, ParamClass.wordCount], stOut.slotsLe, fun spans =>
          targetCells_plain ⟨e.mem, .word spec.byteCount, spec.ty, spec.val, cur.words.take 1⟩
            ready.byRef⟩

/-- Inputs for unpacking `lowerParams` on a frame-stored word parameter. This is data. -/
private structure FrameLowerIn where
  /-- target machine width -/
  width : Width
  /-- function body -/
  body : Exp
  /-- head parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- byte count passed in the word -/
  byteCount : Nat
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- parameter slot index -/
  slot : Nat
  /-- total parameter count -/
  count : Nat
  /-- allocator before lowering -/
  before : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered parameters result -/
  params : Params

/-- Unpacked pieces of `lowerParams` storing a single-word parameter into the frame. This is data. -/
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

/-- Proof obligations linking `FrameLowered` to `lowerParams`. This is proof-only evidence. -/
private structure FrameLoweredOk (inp : FrameLowerIn) (fl : FrameLowered) : Prop where
  /-- `allocData` succeeds -/
  allocOk : allocData inp.width inp.ty inp.before = .ok (fl.off, fl.allocDataOut)
  /-- `wordToBytes` succeeds -/
  writeOk :
    wordToBytes inp.width.bytes inp.byteCount (.slot inp.slot) fl.allocDataOut.nextSlot 0
        { fl.allocDataOut with nextSlot := fl.allocDataOut.nextSlot + 1 } =
      .ok (fl.storeStmt, fl.allocStoreOut)
  /-- remaining parameters lower -/
  restOk :
    lowerParams inp.width inp.body inp.tys inp.classes (inp.slot + 1) inp.count fl.allocStoreOut =
      .ok (fl.rest, inp.after)
  /-- `inp.params` matches the unpacked components -/
  paramsEq :
    inp.params =
      ⟨⟨inp.ty, .frame fl.off, false⟩ :: fl.rest.vars,
        .seq (seqs [.frameAddr fl.allocDataOut.nextSlot fl.off, fl.storeStmt]) fl.rest.entry⟩

/-- Unpack the monadic bind chain of `lowerParams` for a frame-stored word parameter. -/
private theorem lowerParams_frame_ok {inp : FrameLowerIn}
    (h :
      (do
            let off ← allocData inp.width inp.ty
            let t ← freshSlot
            let store ← wordToBytes inp.width.bytes inp.byteCount (.slot inp.slot) t 0
            let nv : Var := ⟨inp.ty, .frame off, false⟩
            let rest ← lowerParams inp.width inp.body inp.tys inp.classes (inp.slot + 1) inp.count
            pure ⟨nv :: rest.vars, .seq (seqs [.frameAddr t off, store]) rest.entry⟩ : M Params)
          inp.before =
        .ok (inp.params, inp.after)) :
    ∃ fl : FrameLowered, FrameLoweredOk inp fl := by
  obtain ⟨off, a1, h1⟩ := M.bind_ok.1 h
  obtain ⟨t, a2, h2⟩ := M.bind_ok.1 h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨store, a3, h3⟩ := M.bind_ok.1 h2.2
  obtain ⟨rest, a4, h4⟩ := M.bind_ok.1 h3.2
  obtain ⟨hEq, rfl⟩ := M.pure_ok.1 h4.2
  exact ⟨⟨off, a1, store, a3, rest⟩, h1.1, h3.1, h4.1, hEq.symm⟩

/-- Inputs for decoding a 64-bit scalar value from a `.wide` `paramView`. This is data. -/
private structure ParamViewWideIn where
  /-- entry memory -/
  mem : Memory
  /-- 64-bit scalar type -/
  scalar : Scalar
  /-- Core argument value -/
  val : Val
  /-- low 32-bit word -/
  wordLo : Nat
  /-- high 32-bit word -/
  wordHi : Nat
  /-- remaining argument words -/
  restWords : List Nat

/-- Decoded 64-bit scalar value from two 32-bit argument words. This is proof-only evidence. -/
private structure WideParamVal (s : Scalar) (v : Val) (wLo wHi n : Nat) : Prop where
  /-- value is `.scalar s n` -/
  valEq : v = .scalar s n
  /-- value fits in scalar `s` -/
  inRange : n < s.size .w32
  /-- low 32-bit word matches `n % 2 ^ 32` -/
  loEq : wLo % 2 ^ 32 = n % 2 ^ 32
  /-- high 32-bit word matches `n / 2 ^ 32` -/
  hiEq : wHi % 2 ^ 32 = n / 2 ^ 32

/-- Decode a 64-bit scalar value from a valid `.wide` `paramView`. -/
private theorem paramView_wide {inp : ParamViewWideIn}
    (hs64 : inp.scalar = .u64 ∨ inp.scalar = .i64)
    (h :
      (paramView .w32 inp.mem .wide (.scalar inp.scalar) inp.val
            ((inp.wordLo :: inp.wordHi :: inp.restWords).take
              ParamClass.wide.wordCount)).represents =
        true) :
    ∃ n, WideParamVal inp.scalar inp.val inp.wordLo inp.wordHi n := by
  cases inp with
  | mk mem s v wLo wHi ws =>
    dsimp only at hs64 h ⊢
    simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at h
    cases v <;> simp [Ty.encode] at h
    rename_i s' n
    by_cases ok : s = s' ∧ n < s.size .w32
    · obtain ⟨rfl, lt⟩ := ok
      have hcut :
        Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 = Memory.natBytes n 8 := by
        rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide,
          ← natBytes_add n 4 4]
      rcases hs64 with rfl | rfl <;>
        simp [Scalar.bytes, Width.bytes, Width.w32, Scalar.size] at lt h
      all_goals
        simp only [lt] at h
        rw [← hcut] at h
        simp [List.take_left', List.drop_left', Memory.natBytes_length,
          Layout.bytesToNat_natBytes] at h
        exact
          ⟨n, rfl, by simpa [Scalar.size] using lt, h.1, by
            simpa [Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using h.2⟩
    · simp [ok] at h

/-- Lowered pieces of a wide scalar parameter stored into the data block. This is data. -/
private structure FrameWideSpec where
  /-- wide scalar type -/
  scalar : Scalar
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- argument value -/
  val : Val
  /-- remaining argument values -/
  vals : List Val
  /-- frame byte offset -/
  off : Nat
  /-- allocator after `allocData` -/
  allocDataOut : Alloc
  /-- allocator after first `wordToBytes` -/
  allocLoOut : Alloc
  /-- allocator after second `wordToBytes` -/
  allocHiOut : Alloc
  /-- statement storing the low 32-bit word -/
  loStmt : Flat.Stmt
  /-- statement storing the high 32-bit word -/
  hiStmt : Flat.Stmt

/-- Proof obligations for `ParamsAt.frameWide`. This is proof-only evidence. -/
private structure FrameWideReady {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (spec : FrameWideSpec) : Prop where
  /-- cursor types match -/
  tysEq : cur.tys = .scalar spec.scalar :: spec.tys
  /-- cursor classes match -/
  classesEq : cur.classes = .wide :: spec.classes
  /-- cursor values match -/
  valsEq : cur.vals = spec.val :: spec.vals
  /-- scalar is wider than a machine word -/
  wide : width.bytes < spec.scalar.bytes width
  /-- frame allocation succeeds -/
  allocOk : allocData width (.scalar spec.scalar) cur.alloc = .ok (spec.off, spec.allocDataOut)
  /-- low-word store lowers -/
  loOk :
    wordToBytes width.bytes width.bytes (.slot cur.slot) spec.allocDataOut.nextSlot 0
        { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 } =
      .ok (spec.loStmt, spec.allocLoOut)
  /-- high-word store lowers -/
  hiOk :
    wordToBytes width.bytes width.bytes (.slot (cur.slot + 1)) spec.allocDataOut.nextSlot
        width.bytes spec.allocLoOut =
      .ok (spec.hiStmt, spec.allocHiOut)
  /-- data block fits post-store allocation -/
  fits : spec.allocHiOut.dataMax ≤ e.flatFn.dataBytes

/-- Input bundle for writing the two 32-bit halves of a wide parameter into memory. This is
proof-only evidence. -/
private structure WidePairWriteOk (e : Entry .w32) (cur : ParamsCursor .w32) (spec : FrameWideSpec)
    (fstQ : Flat.State Width.w32.bits) (n wLo wHi : Nat) : Prop where
  /-- low word matches `n % 2 ^ 32` -/
  repLo : wLo % 2 ^ 32 = n % 2 ^ 32
  /-- high word matches `n / 2 ^ 32` -/
  repHi : wHi % 2 ^ 32 = n / 2 ^ 32
  /-- low word fits in 32 bits -/
  wLoSmall : wLo < 2 ^ 32
  /-- high word fits in 32 bits -/
  wHiSmall : wHi < 2 ^ 32
  /-- low slot holds `wLo` in `fstQ` -/
  slotLo : fstQ.frame.slots cur.slot = BitVec.ofNat Width.w32.bits wLo
  /-- high slot holds `wHi` in `fstQ` -/
  slotHi : fstQ.frame.slots (cur.slot + 1) = BitVec.ofNat Width.w32.bits wHi
  /-- both parameter slots lie below `cur.alloc.nextSlot` -/
  slotBelow : cur.slot + 1 < cur.alloc.nextSlot
  /-- allocator grew from `cur.alloc` to `spec.allocDataOut` -/
  g0 : Alloc.Grows cur.alloc spec.allocDataOut
  /-- destination has 8 writable bytes without wraparound -/
  roomFits : (fstQ.frame.slots spec.allocDataOut.nextSlot).toNat + 8 ≤ 2 ^ 32
  /-- destination bytes are writable -/
  roomWr : fstQ.mem.writable (fstQ.frame.slots spec.allocDataOut.nextSlot).toNat 8 = true
  /-- low-word store lowers -/
  w1 :
    wordToBytes 4 4 (.slot cur.slot) spec.allocDataOut.nextSlot 0
        { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 } =
      .ok (spec.loStmt, spec.allocLoOut)
  /-- high-word store lowers -/
  w2 :
    wordToBytes 4 4 (.slot (cur.slot + 1)) spec.allocDataOut.nextSlot 4 spec.allocLoOut =
      .ok (spec.hiStmt, spec.allocHiOut)

/-- Inputs for combining two 4-byte writes of a 64-bit parameter into one 8-byte write. This is
data. -/
private structure FrameWideMemCtx where
  /-- function entry context -/
  entry : Entry .w32
  /-- current parameter cursor -/
  cur : ParamsCursor .w32
  /-- frame-wide parameter spec -/
  spec : FrameWideSpec
  /-- state before both writes -/
  fstQ : Flat.State Width.w32.bits
  /-- state after low-word write -/
  fst1 : Flat.State Width.w32.bits
  /-- state after high-word write -/
  fst2 : Flat.State Width.w32.bits
  /-- decoded natural value -/
  valNat : Nat
  /-- low 32-bit word -/
  wordLo : Nat
  /-- high 32-bit word -/
  wordHi : Nat

/-- Proof obligations for `frameWide_write_mem`. This is proof-only evidence. -/
private structure FrameWideMemIn (m : FrameWideMemCtx) : Prop where
  /-- wide pair write preconditions -/
  ok : WidePairWriteOk m.entry m.cur m.spec m.fstQ m.valNat m.wordLo m.wordHi
  /-- first write updated memory with low word -/
  mem1 :
    m.fst1.mem =
      m.fstQ.mem.writeBytes ((m.fstQ.frame.slots m.spec.allocDataOut.nextSlot).toNat + 0)
        (Memory.natBytes ((Flat.Operand.slot m.cur.slot).eval m.fstQ.frame).toNat 4)
  /-- second write updated memory with high word -/
  mem2 :
    m.fst2.mem =
      m.fst1.mem.writeBytes ((m.fst1.frame.slots m.spec.allocDataOut.nextSlot).toNat + 4)
        (Memory.natBytes ((Flat.Operand.slot (m.cur.slot + 1)).eval m.fst1.frame).toNat 4)
  /-- base address slot is unchanged by first write -/
  addrSlot :
    m.fst1.frame.slots m.spec.allocDataOut.nextSlot =
      m.fstQ.frame.slots m.spec.allocDataOut.nextSlot
  /-- high word slot is unchanged by first write -/
  hiSlot : m.fst1.frame.slots (m.cur.slot + 1) = m.fstQ.frame.slots (m.cur.slot + 1)

/-- Writing the low 4 bytes and then high 4 bytes of a wide parameter equals writing
`Memory.natBytes m.valNat 8`. -/
private theorem frameWide_write_mem {m : FrameWideMemCtx} (inp : FrameWideMemIn m) :
    m.fst2.mem =
      m.fstQ.mem.writeBytes (effectiveAddr (m.fstQ.frame.slots m.spec.allocDataOut.nextSlot) 0)
        (Memory.natBytes m.valNat 8) := by
  have wLoSmall : m.wordLo < 2 ^ Width.w32.bits := inp.ok.wLoSmall
  have wHiSmall : m.wordHi < 2 ^ Width.w32.bits := inp.ok.wHiSmall
  have h1 :
    m.fst1.mem =
      m.fstQ.mem.writeBytes (effectiveAddr (m.fstQ.frame.slots m.spec.allocDataOut.nextSlot) 0)
        (Memory.natBytes (m.valNat % 2 ^ 32) 4) := by
    rw [inp.mem1,
      show (Flat.Operand.slot m.cur.slot).eval m.fstQ.frame = BitVec.ofNat Width.w32.bits m.wordLo
        from inp.ok.slotLo,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt wLoSmall, ←
      natBytes_bytesToNat (Memory.natBytes m.wordLo 4), Layout.bytesToNat_natBytes,
      Memory.natBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, inp.ok.repLo]
    simp only [effectiveAddr, BitVec.add_zero, Nat.add_zero]
  have h2 :
    m.fst2.mem =
      m.fst1.mem.writeBytes (effectiveAddr (m.fstQ.frame.slots m.spec.allocDataOut.nextSlot) 0 + 4)
        (Memory.natBytes (m.valNat / 2 ^ 32) 4) := by
    rw [inp.mem2, inp.addrSlot,
      show
        (Flat.Operand.slot (m.cur.slot + 1)).eval m.fst1.frame =
          BitVec.ofNat Width.w32.bits m.wordHi
        by simp [Flat.Operand.eval, inp.hiSlot, inp.ok.slotHi],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt wHiSmall, ←
      natBytes_bytesToNat (Memory.natBytes m.wordHi 4), Layout.bytesToNat_natBytes,
      Memory.natBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, inp.ok.repHi]
    simp only [effectiveAddr, BitVec.add_zero]
  have hcut :
    Memory.natBytes (m.valNat % 2 ^ 32) 4 ++ Memory.natBytes (m.valNat / 2 ^ 32) 4 =
      Memory.natBytes m.valNat 8 := by
    rw [natBytes_mod 32 (.inl rfl) m.valNat 4 (Nat.le_refl 4),
      show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add m.valNat 4 4]
  rw [h2, h1,
    show
      effectiveAddr (m.fstQ.frame.slots m.spec.allocDataOut.nextSlot) 0 + 4 =
        effectiveAddr (m.fstQ.frame.slots m.spec.allocDataOut.nextSlot) 0 +
          (Memory.natBytes (m.valNat % 2 ^ 32) 4).length
      from by simp [Memory.natBytes_length],
    writeBytes_append, hcut]

/-- Running the two 4-byte stores for a 64-bit parameter writes `Memory.natBytes n 8` and keeps
every allocated slot below `spec.allocDataOut.nextSlot + 1`. -/
private theorem frameWide_write_bytes {e : Entry .w32} {cur : ParamsCursor .w32}
    {spec : FrameWideSpec} {fstQ : Flat.State Width.w32.bits} {n wLo wHi : Nat}
    (ok : WidePairWriteOk e cur spec fstQ n wLo wHi) :
    ∃ fst2,
      Reaches e.flat (seqs [spec.loStmt, spec.hiStmt]) fstQ fst2 ∧
        OnlyFresh { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 }
          { fstQ with
            mem :=
              fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots spec.allocDataOut.nextSlot) 0)
                (Memory.natBytes n 8) }
          fst2 := by
  have g1s :=
    (grows_wordToBytes 4 4 (.slot cur.slot) spec.allocDataOut.nextSlot 0 _ spec.loStmt
        spec.allocLoOut ok.w1).slots
  dsimp only at g1s
  have g0s := ok.g0.slots
  have slotLt := ok.slotBelow
  have hFits := ok.roomFits
  obtain ⟨fst1, reach1, fresh1⟩ :=
    wordToBytes_reaches (ctx := e.flat) ok.w1
      { bits := Or.inl rfl, small := by decide,
        dstBelow := show spec.allocDataOut.nextSlot < spec.allocDataOut.nextSlot + 1 by omega,
        wordBelow := fun _ h => by
          cases h
          exact show cur.slot < spec.allocDataOut.nextSlot + 1 by omega
        fits := show (fstQ.frame.slots spec.allocDataOut.nextSlot).toNat + 0 + 4 ≤ 2 ^ 32 by omega,
        writable := by
          simpa [effectiveAddr] using writable_within ok.roomWr (start := 0) (len := 4) (by omega) }
  have addr1 :
    fst1.frame.slots spec.allocDataOut.nextSlot = fstQ.frame.slots spec.allocDataOut.nextSlot :=
    fresh1.slots spec.allocDataOut.nextSlot
      (show spec.allocDataOut.nextSlot < spec.allocDataOut.nextSlot + 1 by omega)
  have slotHi1 : fst1.frame.slots (cur.slot + 1) = fstQ.frame.slots (cur.slot + 1) :=
    fresh1.slots (cur.slot + 1) (show cur.slot + 1 < spec.allocDataOut.nextSlot + 1 by omega)
  obtain ⟨fst2, reach2, fresh2⟩ :=
    wordToBytes_reaches (ctx := e.flat) ok.w2
      { bits := Or.inl rfl, small := by decide, dstBelow := by omega,
        wordBelow := fun _ h => by
          cases h
          omega
        fits := by
          rw [addr1]
          exact show (fstQ.frame.slots spec.allocDataOut.nextSlot).toNat + 4 + 4 ≤ 2 ^ 32 by omega
        writable := by
          rw [addr1, fresh1.mem, writable_writeBytes]
          simpa [effectiveAddr] using writable_within ok.roomWr (start := 4) (len := 4) (by omega) }
  refine ⟨fst2, reach1.seqs_cons reach2, ?_⟩
  exact
    { slots := fun m hm => by
        dsimp at hm
        rw [fresh2.slots m (by omega),
          fresh1.slots m (show m < spec.allocDataOut.nextSlot + 1 by omega)]
      dataAddr := by rw [fresh2.dataAddr, fresh1.dataAddr]
      mem :=
        frameWide_write_mem (m := ⟨e, cur, spec, fstQ, fst1, fst2, n, wLo, wHi⟩)
          ⟨ok, fresh1.mem, fresh2.mem, addr1, slotHi1⟩
      world := by rw [fresh2.world, fresh1.world]
      cost := by rw [fresh2.cost, fresh1.cost] }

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

/-- Inputs for storing a decoded 64-bit wide parameter into its frame home. This is data. -/
private structure FrameWideStoreCtx where
  /-- function entry context -/
  entry : Entry .w32
  /-- current parameter cursor -/
  cur : ParamsCursor .w32
  /-- lowered frame-wide specification -/
  spec : FrameWideSpec
  /-- decoded natural value -/
  valNat : Nat
  /-- low 32-bit word -/
  wordLo : Nat
  /-- high 32-bit word -/
  wordHi : Nat

/-- Outcome of storing a wide scalar parameter into its frame home. This is proof-only evidence. -/
private structure FrameWideStoreOut (c : FrameWideStoreCtx) (fstNext : Flat.State Width.w32.bits) :
    Prop where
  /-- frame setup and two byte stores reach `fstNext` -/
  reach :
    Reaches c.entry.flat
      (seqs [.frameAddr c.spec.allocDataOut.nextSlot c.spec.off, c.spec.loStmt, c.spec.hiStmt])
      c.cur.fst fstNext
  /-- state invariant holds at `fstNext` -/
  inv : Inv c.entry.run c.cur.scope { c.cur.alloc with nextSlot := c.cur.slot } c.cur.st fstNext
  /-- fresh home for the frame-stored wide parameter -/
  freshHome :
    FreshHome c.entry.run { c.cur.alloc with nextSlot := c.cur.slot }
      { c.spec.allocHiOut with nextSlot := c.cur.slot + 2 }
      ⟨.scalar c.spec.scalar, .frame c.spec.off, false⟩
  /-- frame cell holds `c.spec.val` -/
  holds :
    Holds .w32 (homeIn c.entry.run c.cur.scope) fstNext
      (varCell .w32 c.entry.run.dataAddr ⟨.scalar c.spec.scalar, .frame c.spec.off, false⟩)
      c.spec.val
  /-- allocated slots below `c.cur.alloc.nextSlot` are unchanged -/
  keptSlots : ∀ m, m < c.cur.alloc.nextSlot → fstNext.frame.slots m = c.cur.fst.frame.slots m
  /-- slot counter grew to `c.spec.allocHiOut.nextSlot` -/
  slotsLe : c.cur.alloc.nextSlot ≤ c.spec.allocHiOut.nextSlot

/-- Proof obligations for `ParamsAt.frameWide_store`. This is proof-only evidence. -/
private structure FrameWideStoreIn (c : FrameWideStoreCtx) : Prop where
  /-- `ParamsAt` holds at `c.cur` -/
  at_ : ParamsAt c.entry c.cur
  /-- frame-wide lowering obligations -/
  ready : FrameWideReady c.entry c.cur c.spec
  /-- scalar is 64-bit -/
  hs64 : c.spec.scalar = .u64 ∨ c.spec.scalar = .i64
  /-- decoded wide parameter value facts -/
  wideVal : WideParamVal c.spec.scalar c.spec.val c.wordLo c.wordHi c.valNat
  /-- low word fits in 32 bits -/
  wLoSmall : c.wordLo < 2 ^ 32
  /-- high word fits in 32 bits -/
  wHiSmall : c.wordHi < 2 ^ 32
  /-- low parameter slot holds `c.wordLo` -/
  slotLo : c.cur.fst.frame.slots c.cur.slot = BitVec.ofNat Width.w32.bits c.wordLo
  /-- high parameter slot holds `c.wordHi` -/
  slotHi : c.cur.fst.frame.slots (c.cur.slot + 1) = BitVec.ofNat Width.w32.bits c.wordHi
  /-- both parameter slots lie below `c.cur.alloc.nextSlot` -/
  slotBelow : c.cur.slot + 1 < c.cur.alloc.nextSlot

/-- Post-write outcome of storing both 32-bit halves of a wide parameter into its frame home.
This is proof-only evidence. -/
private structure FrameWideWriteOut (c : FrameWideStoreCtx)
    (fstQ fst2 : Flat.State Width.w32.bits) : Prop where
  /-- both store statements reach `fst2` -/
  reach : Reaches c.entry.flat (seqs [c.spec.loStmt, c.spec.hiStmt]) fstQ fst2
  /-- slots below `allocDataOut.nextSlot + 1` keep their values -/
  slots : ∀ n, n < c.spec.allocDataOut.nextSlot + 1 → fst2.frame.slots n = fstQ.frame.slots n
  /-- state invariant holds after the stores -/
  inv :
    Inv c.entry.run c.cur.scope
      { c.spec.allocDataOut with nextSlot := c.spec.allocDataOut.nextSlot + 1 } c.cur.st fst2
  /-- frame home holds `.scalar c.spec.scalar c.valNat` -/
  holds :
    ∀ cell,
      destCell fst2 (.scalar c.spec.scalar) (.mem c.spec.allocDataOut.nextSlot 0) = some cell →
        Holds .w32 (homeIn c.entry.run c.cur.scope) fst2 cell (.scalar c.spec.scalar c.valNat)

/-- Execute the two 32-bit `wordToBytes` stores for a wide parameter into its frame home. -/
private theorem ParamsAt.frameWide_store_write {c : FrameWideStoreCtx}
    {fstQ : Flat.State Width.w32.bits} (inp : FrameWideStoreIn c)
    (freshQ : OnlyFresh c.cur.alloc c.cur.fst fstQ)
    (storeReady :
      StoreReady c.entry.run c.cur.scope
        { c.spec.allocDataOut with nextSlot := c.spec.allocDataOut.nextSlot + 1 } c.cur.st fstQ
        (.scalar c.spec.scalar) (.mem c.spec.allocDataOut.nextSlot 0)) :
    ∃ fst2, FrameWideWriteOut c fstQ fst2 := by
  have sBytes : c.spec.scalar.bytes .w32 = 8 := by
    rcases inp.hs64 with h | h <;> simp [h, Scalar.bytes]
  have slotBelow := inp.slotBelow
  have g0 :=
    grows_allocData .w32 (.scalar c.spec.scalar) c.cur.alloc c.spec.off c.spec.allocDataOut
      inp.ready.allocOk
  have room := DestOk.room storeReady (by simp [Ty.size, Ty.shape, sBytes])
  obtain ⟨fst2, reach12, fresh12⟩ :=
    frameWide_write_bytes (ok :=
      { repLo := inp.wideVal.loEq, repHi := inp.wideVal.hiEq, wLoSmall := inp.wLoSmall,
        wHiSmall := inp.wHiSmall,
        slotLo := by
          rw [freshQ.slots c.cur.slot (by omega)]
          exact inp.slotLo
        slotHi := by
          rw [freshQ.slots (c.cur.slot + 1) (by omega)]
          exact inp.slotHi
        slotBelow, g0,
        roomFits := by
          have h1 := room.1
          simp only [Ty.size, Ty.shape, sBytes, Nat.add_zero] at h1
          exact h1
        roomWr := by
          have h2 := room.2
          simp only [Ty.size, Ty.shape, sBytes, Nat.add_zero] at h2
          exact h2
        w1 := inp.ready.loOk, w2 := inp.ready.hiOk })
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh storeReady (v := .scalar c.spec.scalar c.valNat)
      ⟨Memory.natBytes c.valNat 8, by
        rcases inp.hs64 with h | h <;>
          simpa [h, Ty.encodeIn, Ty.encode, Scalar.size, Scalar.bytes] using inp.wideVal.inRange,
        fresh12⟩
  exact ⟨fst2, reach12, fun n hi => fresh12.slots n hi, invS, holdsS⟩

/-- Allocate the frame home and store both 32-bit halves of a wide parameter into it. -/
private theorem ParamsAt.frameWide_store {c : FrameWideStoreCtx} (inp : FrameWideStoreIn c) :
    ∃ fstNext, FrameWideStoreOut c fstNext := by
  have slotBelow := inp.slotBelow
  have g0 :=
    grows_allocData .w32 (.scalar c.spec.scalar) c.cur.alloc c.spec.off c.spec.allocDataOut
      inp.ready.allocOk
  have g1 :=
    grows_wordToBytes 4 4 (.slot c.cur.slot) c.spec.allocDataOut.nextSlot 0 _ c.spec.loStmt
      c.spec.allocLoOut inp.ready.loOk
  have g2 :=
    grows_wordToBytes 4 4 (.slot (c.cur.slot + 1)) c.spec.allocDataOut.nextSlot 4 c.spec.allocLoOut
      c.spec.hiStmt c.spec.allocHiOut inp.ready.hiOk
  have g12 := g1.trans g2
  have invA : Inv c.entry.run c.cur.scope c.cur.alloc c.cur.st c.cur.fst :=
    inp.at_.inv.realloc
      (inp.at_.inv.allocated.grow
        ⟨show c.cur.slot ≤ c.cur.alloc.nextSlot by omega, Nat.le_refl _, Nat.le_refl _, id,
          Nat.le_refl _, Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans g12.size inp.ready.fits
  obtain ⟨fstQ, reachQ, hHome⟩ :=
    letHome invA (nv := ⟨.scalar c.spec.scalar, .frame c.spec.off, false⟩)
      (.frame c.spec.off c.spec.allocDataOut (by simp) (by simp)
        (by simpa [inp.at_.inv.scopeWidth] using inp.ready.allocOk))
      fitsQ
  have freshQ := hHome.fresh
  have home := hHome.home
  have gH := (home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have storeReady :
    StoreReady c.entry.run c.cur.scope
      { c.spec.allocDataOut with nextSlot := c.spec.allocDataOut.nextSlot + 1 } c.cur.st fstQ
      (.scalar c.spec.scalar) (.mem c.spec.allocDataOut.nextSlot 0) :=
    ⟨(freshQ.inv invA).realloc (invA.allocated.grow gH), home.dest, fitsQ⟩
  obtain ⟨fst2, wrOut⟩ := ParamsAt.frameWide_store_write inp freshQ storeReady
  have fh := home.fresh c.spec.allocHiOut g12 inp.ready.fits
  have g0s := g0.slots
  have hValEq := inp.wideVal.valEq
  exact
    ⟨fst2, reachQ.seqs_cons wrOut.reach, wrOut.inv.realloc inp.at_.inv.allocated,
      ⟨⟨by simp, fh.grows.top, fh.grows.size, fh.grows.fit, fh.grows.align, fh.grows.work⟩, fh.fits,
        by simp [varCell, Cell.slots], fh.bytes⟩,
      home.holds _ fst2 c.spec.val
        (by
          simp [destReads,
            wrOut.slots c.spec.allocDataOut.nextSlot
                (show c.spec.allocDataOut.nextSlot < c.spec.allocDataOut.nextSlot + 1 by omega)])
        nofun (by simpa [hValEq] using wrOut.holds),
      fun m hi => by
      rw [wrOut.slots m (show m < c.spec.allocDataOut.nextSlot + 1 by omega), freshQ.slots m hi],
      Nat.le_trans gH.slots g12.slots⟩

/-- A wide scalar parameter passed in two 32-bit words and kept in the data block is bound by
its code, which stores the low and high words there. -/
private theorem ParamsAt.frameWide {width : Width} {e : Entry width} {cur : ParamsCursor width}
    {spec : FrameWideSpec} (at_ : ParamsAt e cur) (ready : FrameWideReady e cur spec) :
    ∃ fstNext,
      Reaches e.flat
          (seqs [.frameAddr spec.allocDataOut.nextSlot spec.off, spec.loStmt, spec.hiStmt]) cur.fst
          fstNext ∧
        ParamsAt e
          { tys := spec.tys, classes := spec.classes, vals := spec.vals, words := cur.words.drop 2,
            slot := cur.slot + 2, nextLevel := cur.nextLevel + ([] : List Cell).length,
            alloc := spec.allocHiOut,
            scope := cur.scope.push ⟨.scalar spec.scalar, .frame spec.off, false⟩,
            st := cur.st.push spec.val, fst := fstNext } := by
  obtain ⟨hw32, hs64⟩ := width_w32_of_wide ready.wide
  subst hw32
  have here :
    (paramView .w32 e.mem .wide (.scalar spec.scalar) spec.val (cur.words.take 2)).represents =
      true := by
    have hRep := at_.represents
    rw [ready.tysEq, ready.classesEq, ready.valsEq] at hRep
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  cases hw : cur.words with
  | nil => simp [hw, paramView] at here
  | cons wLo restW =>
    cases restW with
    | nil => simp [hw, paramView] at here
    | cons wHi
      ws =>
      obtain ⟨n, hWide⟩ :=
        paramView_wide (inp := ⟨e.mem, spec.scalar, spec.val, wLo, wHi, ws⟩) hs64
          (by simpa [hw, ParamClass.wordCount] using here)
      have slotBelow : cur.slot + 1 < cur.alloc.nextSlot := by
        have := at_.below
        simp [hw] at this
        omega
      obtain ⟨fst2, stOut⟩ :=
        ParamsAt.frameWide_store (c := ⟨e, cur, spec, n, wLo, wHi⟩)
          ⟨at_, ready, hs64, hWide, at_.small wLo (by simp [hw]), at_.small wHi (by simp [hw]), by
            simpa [hw] using at_.held 0 (by simp [hw]), by
            simpa [hw] using at_.held 1 (by simp [hw]), slotBelow⟩
      have hValEq : spec.val = .scalar spec.scalar n := hWide.valEq
      refine ⟨fst2, stOut.reach, ?_⟩
      simpa [ParamClass.wordCount, hw] using
        at_.next (adv :=
          ⟨.scalar spec.scalar, spec.tys, .wide, spec.classes, spec.val, spec.val, spec.vals,
            spec.allocHiOut, fst2, ⟨.scalar spec.scalar, .frame spec.off, false⟩, []⟩)
          ⟨ready.tysEq, ready.classesEq, ready.valsEq,
            ⟨stOut.inv, stOut.freshHome, stOut.holds, by simp [hValEq, Borrow.NoAlias.pointsBelow],
              fun m _ hi => stOut.keptSlots m hi⟩,
            by simp [hw, ParamClass.wordCount], stOut.slotsLe, fun spans =>
            targetCells_plain ⟨e.mem, .wide, .scalar spec.scalar, spec.val, cur.words.take 2⟩ rfl⟩

/-- Inputs for unpacking `lowerParams` on a frame-stored wide scalar parameter. This is data. -/
private structure FrameWideLowerIn where
  /-- target machine width -/
  width : Width
  /-- function body -/
  body : Exp
  /-- wide scalar type -/
  scalar : Scalar
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- parameter slot index -/
  slot : Nat
  /-- total parameter count -/
  count : Nat
  /-- allocator before lowering -/
  before : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered parameters result -/
  params : Params

/-- Unpacked pieces of `lowerParams` storing a wide scalar parameter into the frame. This is data. -/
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

/-- Proof obligations linking `FrameWideLowered` to `lowerParams`. This is proof-only evidence. -/
private structure FrameWideLoweredOk (inp : FrameWideLowerIn) (fw : FrameWideLowered) : Prop where
  /-- `allocData` succeeds -/
  allocOk : allocData inp.width (.scalar inp.scalar) inp.before = .ok (fw.off, fw.allocDataOut)
  /-- low-word `wordToBytes` succeeds -/
  loOk :
    wordToBytes inp.width.bytes inp.width.bytes (.slot inp.slot) fw.allocDataOut.nextSlot 0
        { fw.allocDataOut with nextSlot := fw.allocDataOut.nextSlot + 1 } =
      .ok (fw.loStmt, fw.allocLoOut)
  /-- high-word `wordToBytes` succeeds -/
  hiOk :
    wordToBytes inp.width.bytes inp.width.bytes (.slot (inp.slot + 1)) fw.allocDataOut.nextSlot
        inp.width.bytes fw.allocLoOut =
      .ok (fw.hiStmt, fw.allocHiOut)
  /-- remaining parameters lower -/
  restOk :
    lowerParams inp.width inp.body inp.tys inp.classes (inp.slot + 2) inp.count fw.allocHiOut =
      .ok (fw.rest, inp.after)
  /-- `inp.params` matches the unpacked components -/
  paramsEq :
    inp.params =
      ⟨⟨.scalar inp.scalar, .frame fw.off, false⟩ :: fw.rest.vars,
        .seq (seqs [.frameAddr fw.allocDataOut.nextSlot fw.off, fw.loStmt, fw.hiStmt])
          fw.rest.entry⟩

/-- Unpack the monadic bind chain of `lowerParams` for a frame-stored wide scalar parameter. -/
private theorem lowerParams_frameWide_ok {inp : FrameWideLowerIn}
    (h :
      (do
            let off ← allocData inp.width (.scalar inp.scalar)
            let t ← freshSlot
            let s1 ← wordToBytes inp.width.bytes inp.width.bytes (.slot inp.slot) t 0
            let s2 ←
              wordToBytes inp.width.bytes inp.width.bytes (.slot (inp.slot + 1)) t inp.width.bytes
            let nv : Var := ⟨.scalar inp.scalar, .frame off, false⟩
            let rest ← lowerParams inp.width inp.body inp.tys inp.classes (inp.slot + 2) inp.count
            pure ⟨nv :: rest.vars, .seq (seqs [.frameAddr t off, s1, s2]) rest.entry⟩ : M Params)
          inp.before =
        .ok (inp.params, inp.after)) :
    ∃ fw : FrameWideLowered, FrameWideLoweredOk inp fw := by
  obtain ⟨off, a1, h1⟩ := M.bind_ok.1 h
  obtain ⟨t, a2, h2⟩ := M.bind_ok.1 h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨s1, a3, h3⟩ := M.bind_ok.1 h2.2
  obtain ⟨s2, a4, h4⟩ := M.bind_ok.1 h3.2
  obtain ⟨rest, a5, h5⟩ := M.bind_ok.1 h4.2
  obtain ⟨hEq, rfl⟩ := M.pure_ok.1 h5.2
  exact ⟨⟨off, a1, s1, a3, s2, a4, rest⟩, h1.1, h3.1, h4.1, h5.1, hEq.symm⟩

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

/-- Bundled data for stepping `ParamsAt` past one head parameter. This is data. -/
private structure StepHeadData where
  /-- target machine width -/
  width : Width
  /-- function entry context -/
  entry : Entry width
  /-- current parameter cursor -/
  cur : ParamsCursor width
  /-- head parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- head parameter ABI class -/
  cls : ParamClass
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- head argument value -/
  val : Val
  /-- remaining argument values -/
  vals : List Val
  /-- total parameter count -/
  count : Nat
  /-- allocator after all remaining parameters -/
  after : Alloc
  /-- entry cells for `ty :: tys` -/
  cells : EntryCells
  /-- lowered parameters for `ty :: tys` -/
  params : Params

/-- Proof obligations for one parameter step in `ParamsAt.step`. This is proof-only evidence. -/
private structure ParamStepOut (d : StepHeadData) (step : ParamStepData d.width) : Prop where
  /-- lowered `d.params` splits into this parameter and `step.rest` -/
  paramsEq : d.params = ⟨step.var :: step.rest.vars, .seq step.code step.rest.entry⟩
  /-- remaining parameters lower from `step.nextAlloc` -/
  restOk :
    lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + d.cls.wordCount) d.count
        step.nextAlloc =
      .ok (step.rest, d.after)
  /-- enough words remain for `d.cls` -/
  wcLe : d.cls.wordCount ≤ d.cur.words.length
  /-- bound variable has type `d.ty` -/
  varTy : step.var.ty = d.ty
  /-- bound variable is read-only -/
  varWritable : step.var.writable = false
  /-- entry code reaches `step.fstNext` -/
  reach : Reaches d.entry.flat step.code d.cur.fst step.fstNext
  /-- remaining entry cells match `step.later` -/
  laterOk : entryCells d.tys d.vals (d.cur.nextLevel + step.preTargets.length) = some step.later
  /-- parameter values prepend `step.paramVal` -/
  paramsList : d.cells.params = step.paramVal :: step.later.params
  /-- `ParamsAt` advances to the remaining parameters -/
  nextAt :
    ParamsAt d.entry
      { tys := d.tys, classes := d.classes, vals := d.vals,
        words := d.cur.words.drop d.cls.wordCount, slot := d.cur.slot + d.cls.wordCount,
        nextLevel := d.cur.nextLevel + step.preTargets.length, alloc := step.nextAlloc,
        scope := d.cur.scope.push step.var, st := d.cur.st.push step.paramVal, fst := step.fstNext }

/-- Common context for stepping one head parameter in `ParamsAt.step`. This is proof-only evidence. -/
private structure StepHeadCtx (d : StepHeadData) : Prop where
  /-- cursor types match -/
  tysEq : d.cur.tys = d.ty :: d.tys
  /-- cursor classes match -/
  classesEq : d.cur.classes = d.cls :: d.classes
  /-- cursor values match -/
  valsEq : d.cur.vals = d.val :: d.vals
  /-- `ParamsAt` holds at `d.cur` -/
  at_ : ParamsAt d.entry d.cur
  /-- head class comes from `ParamClass.ofTy` -/
  classEq : ∃ index, ParamClass.ofTy d.width index d.ty = .ok d.cls
  /-- head parameter's `paramView` represents `d.val` -/
  here :
    (paramView d.width d.entry.mem d.cls d.ty d.val (d.cur.words.take d.cls.wordCount)).represents =
      true
  /-- word list is long enough -/
  wcLe : d.cls.wordCount ≤ d.cur.words.length
  /-- current allocator fits in `dataBytes` -/
  fitsA : d.cur.alloc.dataMax ≤ d.entry.flatFn.dataBytes
  /-- any post-parameter allocator fits in `dataBytes` -/
  fitsRest :
    ∀ {a1 : Alloc} {rest : Params},
      lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + d.cls.wordCount) d.count
            a1 =
          .ok (rest, d.after) →
        a1.dataMax ≤ d.entry.flatFn.dataBytes
  /-- lowering of `d.ty :: d.tys` succeeds -/
  lowered :
    lowerParams d.width d.entry.fn.body (d.ty :: d.tys) (d.cls :: d.classes) d.cur.slot d.count
        d.cur.alloc =
      .ok (d.params, d.after)
  /-- `entryCells` succeeds -/
  entry : entryCells (d.ty :: d.tys) (d.val :: d.vals) d.cur.nextLevel = some d.cells

/-- Inputs for unpacking a non-frame `lowerParams` bind step. This is data. -/
private structure SkipLowerIn where
  /-- target machine width -/
  width : Width
  /-- function body -/
  body : Exp
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- next parameter slot -/
  slot : Nat
  /-- total parameter count -/
  count : Nat
  /-- allocator before lowering -/
  before : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered parameters result -/
  params : Params
  /-- head variable -/
  var : Var
  /-- head parameter statement -/
  headCode : Flat.Stmt

/-- Unpack a non-frame `lowerParams` bind step with a fixed head statement. -/
private theorem lowerParams_skip_ok {inp : SkipLowerIn}
    (h :
      (do
            let rest ← lowerParams inp.width inp.body inp.tys inp.classes inp.slot inp.count
            pure ⟨inp.var :: rest.vars, .seq inp.headCode rest.entry⟩ : M Params)
          inp.before =
        .ok (inp.params, inp.after)) :
    ∃ rest,
      lowerParams inp.width inp.body inp.tys inp.classes inp.slot inp.count inp.before =
          .ok (rest, inp.after) ∧
        inp.params = ⟨inp.var :: rest.vars, .seq inp.headCode rest.entry⟩ := by
  obtain ⟨rest, a1, h1⟩ := M.bind_ok.1 h
  obtain ⟨hEq, rfl⟩ := M.pure_ok.1 h1.2
  exact ⟨rest, h1.1, hEq.symm⟩

/-- Inputs for decoding a narrow scalar parameter from one argument word. This is data. -/
private structure ParamViewNarrowIn where
  /-- target machine width -/
  width : Width
  /-- entry memory -/
  mem : Memory
  /-- scalar type -/
  scalar : Scalar
  /-- Core argument value -/
  val : Val
  /-- argument word -/
  wordVal : Nat
  /-- remaining argument words -/
  restWords : List Nat

/-- Decoded narrow scalar value from one argument word. This is proof-only evidence. -/
private structure NarrowParamVal (width : Width) (s : Scalar) (val : Val) (wordVal valNat : Nat) :
    Prop where
  /-- argument value is `.scalar s valNat` -/
  valEq : val = .scalar s valNat
  /-- `valNat` fits in scalar `s` -/
  inRange : valNat < s.size width
  /-- low bits of `wordVal` equal `valNat` -/
  rep : wordVal % 2 ^ (8 * s.bytes width) = valNat

/-- Decode a narrow scalar parameter value from its single-word `paramView`. -/
private theorem paramView_narrow {inp : ParamViewNarrowIn}
    (here :
      (paramView inp.width inp.mem (.word (inp.scalar.bytes inp.width)) (.scalar inp.scalar) inp.val
            ((inp.wordVal :: inp.restWords).take
              (ParamClass.word (inp.scalar.bytes inp.width)).wordCount)).represents =
        true) :
    ∃ n, NarrowParamVal inp.width inp.scalar inp.val inp.wordVal n := by
  cases inp with
  | mk width mem s val wordVal ws =>
    dsimp only at here ⊢
    simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
    cases val <;> simp [Ty.encode] at here
    rename_i s' n
    by_cases ok : s = s' ∧ n < s.size width
    · obtain ⟨rfl, lt⟩ := ok
      simp only [lt, and_self, ↓reduceIte, beq_iff_eq, Layout.bytesToNat_natBytes] at here
      exact
        ⟨n, rfl, lt,
          here.trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)))⟩
    · simp [ok] at here

/-- Context for stepping past a slot-kept narrow scalar parameter. This is data. -/
private structure NarrowSlotData where
  /-- head step data -/
  head : StepHeadData
  /-- scalar type -/
  scalar : Scalar
  /-- raw argument word -/
  word : Nat
  /-- remaining argument words -/
  restWords : List Nat
  /-- canonical scalar value -/
  valNat : Nat
  /-- lowered remaining parameters -/
  rest : Params
  /-- remaining entry cells -/
  later : EntryCells

/-- Preconditions for `ParamsAt.step_scalar_narrow_slot`. This is proof-only evidence. -/
private structure NarrowSlotExtra (d : NarrowSlotData) : Prop where
  /-- head type is `.scalar d.scalar` -/
  tyEq : d.head.ty = .scalar d.scalar
  /-- head class is `.word (d.scalar.bytes d.head.width)` -/
  clsEq : d.head.cls = .word (d.scalar.bytes d.head.width)
  /-- scalar fits in one machine word -/
  small : d.scalar.bytes d.head.width ≤ d.head.width.bytes
  /-- words start with `d.word :: d.restWords` -/
  wordsEq : d.head.cur.words = d.word :: d.restWords
  /-- narrow view holds for `d.valNat` -/
  view : NarrowParamVal d.head.width d.scalar d.head.val d.word d.valNat
  /-- remaining parameters lower -/
  restOk :
    lowerParams d.head.width d.head.entry.fn.body d.head.tys d.head.classes (d.head.cur.slot + 1)
        d.head.count d.head.cur.alloc =
      .ok (d.rest, d.head.after)
  /-- lowered params prepend the slot variable with `canonOf` -/
  paramsEq :
    d.head.params =
      ⟨⟨.scalar d.scalar, .slot d.head.cur.slot, false⟩ :: d.rest.vars,
        .seq (canonOf d.head.width d.scalar d.head.cur.slot) d.rest.entry⟩
  /-- remaining entry cells match `d.later` -/
  laterOk : entryCells d.head.tys d.head.vals d.head.cur.nextLevel = some d.later
  /-- entry cells prepend `d.head.val` -/
  enEq : d.head.cells = ⟨d.head.val :: d.later.params, d.later.targets⟩

/-- Step `ParamsAt` past a slot-kept narrow scalar parameter. -/
private theorem ParamsAt.step_scalar_narrow_slot {d : NarrowSlotData} (ctx : StepHeadCtx d.head)
    (extra : NarrowSlotExtra d) : ∃ step, ParamStepOut d.head step := by
  cases d with
  | mk hd s w ws n rest later =>
    cases hd with
    | mk width e cur ty tys cls classes val vals count after en
      params =>
      dsimp only at ctx extra ⊢
      have hTy : ty = .scalar s := extra.tyEq
      have hCls : cls = .word (s.bytes width) := extra.clsEq
      have hle : s.bytes width ≤ width.bytes := extra.small
      have hw : cur.words = w :: ws := extra.wordsEq
      subst hTy hCls
      have hnot : Ty.isWide width (.scalar s) = false := by simpa [Ty.isWide] using hle
      have slotWord : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits w := by
        simpa [hw] using ctx.at_.held 0 (by simp [hw])
      have wSmall := ctx.at_.small w (by simp [hw])
      have hValEq : val = .scalar s n := extra.view.valEq
      have hEn : en = ⟨val :: later.params, later.targets⟩ := extra.enEq
      let fstC : Flat.State width.bits :=
        { cur.fst with
          frame := cur.fst.frame.set cur.slot (BitVec.ofNat width.bits (s.word width n)) }
      have hNext :=
        ctx.at_.next (adv :=
          ⟨.scalar s, tys, .word (s.bytes width), classes, val, .scalar s n, vals, cur.alloc, fstC,
            ⟨.scalar s, .slot cur.slot, false⟩, []⟩)
          ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq,
            ⟨(OnlyFresh.set (by simp) _).inv ctx.at_.inv,
              .ofSlots (ctx := ⟨e.run, cur.alloc, cur.slot, 1, ⟨.scalar s, .slot cur.slot, false⟩⟩)
                ctx.fitsA (by simp [varCell, hnot, Cell.slots]) (by simp),
              by simp [fstC, varCell, hnot, Holds, Ty.admits, wordOf, hle, extra.view.inRange], rfl,
              fun m lo _ => by
              simp [fstC, ParamClass.wordCount] at lo ⊢
              omega⟩,
            ctx.wcLe, Nat.le_refl _, fun spans =>
            targetCells_plain ⟨e.mem, .word (s.bytes width), .scalar s, val, cur.words.take 1⟩ rfl⟩
      exact
        ⟨⟨⟨.scalar s, .slot cur.slot, false⟩, canonOf width s cur.slot, rest, cur.alloc, fstC,
            .scalar s n, [], later⟩,
          extra.paramsEq, extra.restOk, ctx.wcLe, rfl, rfl,
          ⟨2,
            exec_canonOf_word _ 0 s cur.slot n cur.fst
              (by rw [slotWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wSmall, extra.view.rep])⟩,
          extra.laterOk, by simp [hEn, hValEq], hNext⟩

/-- Step `ParamsAt` past a narrow scalar parameter. -/
private theorem ParamsAt.step_scalar_narrow {d : StepHeadData} {s : Scalar} (ctx : StepHeadCtx d)
    (hTy : d.ty = .scalar s) (hle : s.bytes d.width ≤ d.width.bytes) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at hTy hle ctx ⊢
    subst hTy
    obtain ⟨_, hc⟩ := ctx.classEq
    simp only [ParamClass.ofTy, hle, ↓reduceIte, Except.ok.injEq] at hc
    subst hc
    obtain ⟨later, laterOk, hEnEq⟩ :=
      entryCells_plain ⟨.scalar s, tys, val, vals, cur.nextLevel⟩ rfl ctx.entry
    cases hw : cur.words with
    | nil =>
      have := ctx.wcLe
      simp [hw, ParamClass.wordCount] at this
    | cons w
      ws =>
      obtain ⟨n, nv⟩ :=
        paramView_narrow (inp := ⟨width, e.mem, s, val, w, ws⟩) (by simpa [hw] using ctx.here)
      have lowered := ctx.lowered
      simp only [lowerParams] at lowered
      split at lowered
      · obtain ⟨fl, flOk⟩ :=
          lowerParams_frame_ok (inp :=
            ⟨width, e.fn.body, .scalar s, tys, s.bytes width, classes, cur.slot, count, cur.alloc,
              after, params⟩)
            lowered
        have hEn : en = ⟨val :: later.params, later.targets⟩ := hEnEq
        obtain ⟨fstNext, reach, nextAt⟩ :=
          ctx.at_.frame (spec :=
            ⟨.scalar s, tys, s.bytes width, classes, val, vals, fl.off, fl.allocDataOut,
              fl.allocStoreOut, fl.storeStmt⟩)
            ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq, by simp [Ty.size, Ty.shape], by
              simpa [Ty.size, Ty.shape] using hle, rfl, rfl, nofun, flOk.allocOk, flOk.writeOk,
              ctx.fitsRest flOk.restOk⟩
        exact
          ⟨⟨⟨.scalar s, .frame fl.off, false⟩,
              seqs [.frameAddr fl.allocDataOut.nextSlot fl.off, fl.storeStmt], fl.rest,
              fl.allocStoreOut, fstNext, val, [], later⟩,
            flOk.paramsEq, flOk.restOk, ctx.wcLe, rfl, rfl, reach, laterOk, by simp [hEn], nextAt⟩
      · obtain ⟨rest, restOk, paramsEq⟩ :=
          lowerParams_skip_ok (inp :=
            ⟨width, e.fn.body, tys, classes, cur.slot + 1, count, cur.alloc, after, params,
              ⟨.scalar s, .slot cur.slot, false⟩, canonOf width s cur.slot⟩)
            lowered
        exact
          ParamsAt.step_scalar_narrow_slot (d :=
            ⟨⟨width, e, cur, .scalar s, tys, .word (s.bytes width), classes, val, vals, count,
                after, en, params⟩,
              s, w, ws, n, rest, later⟩)
            ctx ⟨rfl, rfl, hle, hw, nv, restOk, paramsEq, laterOk, hEnEq⟩

/-- Extra preconditions for stepping past a slot-kept wide scalar parameter. This is proof-only
evidence. -/
private structure WideSlotExtra (d : StepHeadData) (s : Scalar) (rest : Params)
    (later : EntryCells) : Prop where
  /-- head type is `.scalar s` -/
  tyEq : d.ty = .scalar s
  /-- head class is `.wide` -/
  clsEq : d.cls = .wide
  /-- scalar is wider than a machine word -/
  wide : d.width.bytes < s.bytes d.width
  /-- remaining parameters lower -/
  restOk :
    lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + 2) d.count d.cur.alloc =
      .ok (rest, d.after)
  /-- lowered params prepend the slot variable with `.skip` -/
  paramsEq : d.params = ⟨⟨.scalar s, .slot d.cur.slot, false⟩ :: rest.vars, .seq .skip rest.entry⟩
  /-- remaining entry cells match `later` -/
  laterOk : entryCells d.tys d.vals d.cur.nextLevel = some later
  /-- entry cells prepend `d.val` -/
  enEq : d.cells = ⟨d.val :: later.params, later.targets⟩

/-- Step `ParamsAt` past a slot-kept wide scalar parameter on a 32-bit target. -/
private theorem ParamsAt.step_scalar_wide_slot {d : StepHeadData} {s : Scalar} {rest : Params}
    {later : EntryCells} (ctx : StepHeadCtx d) (extra : WideSlotExtra d s rest later) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at ctx extra ⊢
    have hTy : ty = .scalar s := extra.tyEq
    have hCls : cls = .wide := extra.clsEq
    subst hTy hCls
    obtain ⟨hw32, hs64⟩ := width_w32_of_wide extra.wide
    subst hw32
    cases hw : cur.words with
    | nil =>
      have := ctx.wcLe
      simp [hw, ParamClass.wordCount] at this
    | cons wLo restW =>
      cases restW with
      | nil =>
        have := ctx.wcLe
        simp [hw, ParamClass.wordCount] at this
      | cons wHi
        ws =>
        have slotLo : cur.fst.frame.slots cur.slot = BitVec.ofNat Width.w32.bits wLo := by
          simpa [hw] using ctx.at_.held 0 (by simp [hw])
        have slotHi : cur.fst.frame.slots (cur.slot + 1) = BitVec.ofNat Width.w32.bits wHi := by
          simpa [hw] using ctx.at_.held 1 (by simp [hw])
        obtain ⟨n, hWide⟩ :=
          paramView_wide (inp := ⟨e.mem, s, val, wLo, wHi, ws⟩) hs64
            (by simpa [hw, ParamClass.wordCount] using ctx.here)
        have wLo32 : wLo < 2 ^ 32 := ctx.at_.small wLo (by simp [hw])
        have wHi32 : wHi < 2 ^ 32 := ctx.at_.small wHi (by simp [hw])
        have hwLoEq : wLo = n % 2 ^ 32 := by simpa [Nat.mod_eq_of_lt wLo32] using hWide.loEq
        have hwHiEq : wHi = n / 2 ^ 32 := by simpa [Nat.mod_eq_of_lt wHi32] using hWide.hiEq
        have nLt : n < 2 ^ 64 := by
          have hR := hWide.inRange
          rcases hs64 with rfl | rfl <;> simpa [Scalar.size] using hR
        have hValEq : val = .scalar s n := hWide.valEq
        have hEn : en = ⟨val :: later.params, later.targets⟩ := extra.enEq
        exact
          ⟨⟨⟨.scalar s, .slot cur.slot, false⟩, .skip, rest, cur.alloc, cur.fst, .scalar s n, [],
              later⟩,
            extra.paramsEq, extra.restOk, ctx.wcLe, rfl, rfl, Reaches.skip cur.fst, extra.laterOk,
            by simp [hEn, hValEq],
            ctx.at_.next (adv :=
              ⟨.scalar s, tys, .wide, classes, val, .scalar s n, vals, cur.alloc, cur.fst,
                ⟨.scalar s, .slot cur.slot, false⟩, []⟩)
              ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq,
                ⟨ctx.at_.inv,
                  .ofSlots (ctx :=
                    ⟨e.run, cur.alloc, cur.slot, 2, ⟨.scalar s, .slot cur.slot, false⟩⟩) ctx.fitsA
                    (by
                      rcases hs64 with rfl | rfl <;>
                        simp [varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Cell.slots])
                    (by simp),
                  by
                  rcases hs64 with rfl | rfl <;>
                    simp [varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Holds,
                      Ty.admits, Scalar.size, nLt, slotLo, slotHi, hwLoEq, hwHiEq],
                  rfl, fun _ _ _ => rfl⟩,
                ctx.wcLe, Nat.le_refl _, fun spans =>
                targetCells_plain ⟨e.mem, .wide, .scalar s, val, cur.words.take 2⟩ rfl⟩⟩

/-- Step `ParamsAt` past a wide scalar parameter. -/
private theorem ParamsAt.step_scalar_wide {d : StepHeadData} {s : Scalar} (ctx : StepHeadCtx d)
    (hTy : d.ty = .scalar s) (hgt : d.width.bytes < s.bytes d.width) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at hTy hgt ctx ⊢
    subst hTy
    have hnotle : ¬s.bytes width ≤ width.bytes := Nat.not_le_of_gt hgt
    obtain ⟨_, hc⟩ := ctx.classEq
    simp only [ParamClass.ofTy, hnotle, ↓reduceIte, Except.ok.injEq] at hc
    subst hc
    obtain ⟨later, laterOk, hEnEq⟩ :=
      entryCells_plain ⟨.scalar s, tys, val, vals, cur.nextLevel⟩ rfl ctx.entry
    have lowered := ctx.lowered
    simp only [lowerParams] at lowered
    split at lowered
    · obtain ⟨fw, fwOk⟩ :=
        lowerParams_frameWide_ok (inp :=
          ⟨width, e.fn.body, s, tys, classes, cur.slot, count, cur.alloc, after, params⟩) lowered
      have hEn : en = ⟨val :: later.params, later.targets⟩ := hEnEq
      obtain ⟨fstNext, reach, nextAt⟩ :=
        ctx.at_.frameWide (spec :=
          ⟨s, tys, classes, val, vals, fw.off, fw.allocDataOut, fw.allocLoOut, fw.allocHiOut,
            fw.loStmt, fw.hiStmt⟩)
          ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq, hgt, fwOk.allocOk, fwOk.loOk, fwOk.hiOk,
            ctx.fitsRest fwOk.restOk⟩
      exact
        ⟨⟨⟨.scalar s, .frame fw.off, false⟩,
            seqs [.frameAddr fw.allocDataOut.nextSlot fw.off, fw.loStmt, fw.hiStmt], fw.rest,
            fw.allocHiOut, fstNext, val, [], later⟩,
          fwOk.paramsEq, fwOk.restOk, ctx.wcLe, rfl, rfl, reach, laterOk, by simp [hEn], nextAt⟩
    · obtain ⟨rest, restOk, paramsEq⟩ :=
        lowerParams_skip_ok (inp :=
          ⟨width, e.fn.body, tys, classes, cur.slot + 2, count, cur.alloc, after, params,
            ⟨.scalar s, .slot cur.slot, false⟩, .skip⟩)
          lowered
      exact
        ParamsAt.step_scalar_wide_slot (d :=
          ⟨width, e, cur, .scalar s, tys, .wide, classes, val, vals, count, after, en, params⟩) ctx
          ⟨rfl, rfl, hgt, restOk, paramsEq, laterOk, hEnEq⟩

/-- Decoded target cell and encoding for a reference parameter. This is proof-only evidence. -/
private structure RefStepView {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (ex : Bool) (target : Ty) (val : Val) (addr : Nat) (bytes : List UInt8) : Prop where
  /-- target value encodes to `bytes` -/
  enc : target.encode width val = some bytes
  /-- target cell exists at `cur.nextLevel` -/
  cellLookup : cellAt (cellsOf e.run cur.scope) cur.nextLevel = some ⟨target, .mem addr, ex⟩
  /-- `homeIn` resolves to the target cell -/
  home : homeIn e.run cur.scope ⟨cur.nextLevel, []⟩ = some ⟨addr, target, ex⟩
  /-- target cell level is in bounds of `cur.st.cells` -/
  lt : cur.nextLevel < cur.st.cells.length

/-- Inputs for decoding a reference parameter's target cell and encoding. This is data. -/
private structure RefStepQuery where
  /-- head step data -/
  head : StepHeadData
  /-- whether the reference is exclusive -/
  exclusive : Bool
  /-- target type -/
  target : Ty
  /-- address word -/
  addr : Nat
  /-- remaining argument words -/
  restWords : List Nat

/-- Preconditions for `ref_step_view`. This is proof-only evidence. -/
private structure RefStepExtra (q : RefStepQuery) : Prop where
  /-- head type is `.ref q.exclusive q.target` -/
  tyEq : q.head.ty = .ref q.exclusive q.target
  /-- head class is `.ref` -/
  clsEq : q.head.cls = .ref
  /-- remaining words start with `q.addr :: q.restWords` -/
  wordsEq : q.head.cur.words = q.addr :: q.restWords

/-- Extract `RefStepView` for a reference parameter whose words are `q.addr :: q.restWords`. -/
private theorem ref_step_view {q : RefStepQuery} (ctx : StepHeadCtx q.head)
    (extra : RefStepExtra q) :
    ∃ bytes, RefStepView q.head.entry q.head.cur q.exclusive q.target q.head.val q.addr bytes := by
  cases q with
  | mk d ex target addr ws =>
    cases d with
    | mk width e cur ty tys cls classes val vals count after en
      params =>
      dsimp only at ctx extra ⊢
      have hTy : ty = .ref ex target := extra.tyEq
      have hCls : cls = .ref := extra.clsEq
      have hw : cur.words = addr :: ws := extra.wordsEq
      subst hTy hCls
      have here := ctx.here
      rw [hw] at here
      obtain ⟨bytes, henc⟩ : ∃ bytes, target.encode width val = some bytes := by
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
        split at here
        · exact ⟨_, ‹_›⟩
        · simp only [Bool.false_eq_true] at here
      have cellLookup :
        cellAt (cellsOf e.run cur.scope) cur.nextLevel = some ⟨target, .mem addr, ex⟩ := by
        have hT := ctx.at_.targets 0 ⟨target, .mem addr, ex⟩
        rw [ctx.tysEq, ctx.classesEq, ctx.valsEq, hw] at hT
        simpa [argsView, paramView, henc, targetCells, ParamClass.wordCount] using hT
      exact
        ⟨bytes, henc, cellLookup, by simp [homeIn, pathHome, cellLookup, selAddr], by
          rw [ctx.at_.inv.cells.1]
          exact (cellAt_index cellLookup).1⟩

/-- Step `ParamsAt` past a reference parameter. -/
private theorem ParamsAt.step_ref {d : StepHeadData} {ex : Bool} {target : Ty} (ctx : StepHeadCtx d)
    (hTy : d.ty = .ref ex target) : ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at hTy ctx ⊢
    subst hTy
    obtain ⟨_, hc⟩ := ctx.classEq
    simp only [ParamClass.ofTy] at hc
    split at hc
    · cases hc
    · cases hc
      have lowered := ctx.lowered
      simp only [lowerParams] at lowered
      obtain ⟨rest, restOk, paramsEq⟩ :=
        lowerParams_skip_ok (inp :=
          ⟨width, e.fn.body, tys, classes, cur.slot + 1, count, cur.alloc, after, params,
            ⟨.ref ex target, .slot cur.slot, false⟩, .skip⟩)
          lowered
      obtain ⟨later, laterOk, hEnEq⟩ :=
        entryCells_ref_step ⟨.ref ex target, tys, val, vals, cur.nextLevel⟩ rfl ctx.entry
      have hEn : en = ⟨.ref ⟨cur.nextLevel, []⟩ :: later.params, val :: later.targets⟩ := hEnEq
      cases hw : cur.words with
      | nil =>
        have := ctx.wcLe
        simp [hw, ParamClass.wordCount] at this
      | cons addr
        ws =>
        have slotWord : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits addr := by
          simpa [hw] using ctx.at_.held 0 (by simp [hw])
        obtain ⟨bytes, rv⟩ :=
          ref_step_view (q :=
            ⟨⟨width, e, cur, .ref ex target, tys, .ref, classes, val, vals, count, after, en,
                params⟩,
              ex, target, addr, ws⟩)
            ctx ⟨rfl, rfl, hw⟩
        exact
          ⟨⟨⟨.ref ex target, .slot cur.slot, false⟩, .skip, rest, cur.alloc, cur.fst,
              .ref ⟨cur.nextLevel, []⟩, [⟨target, .mem addr, ex⟩], later⟩,
            paramsEq, restOk, ctx.wcLe, rfl, rfl, Reaches.skip cur.fst, laterOk, by simp [hEn],
            ctx.at_.next (adv :=
              ⟨.ref ex target, tys, .ref, classes, val, .ref ⟨cur.nextLevel, []⟩, vals, cur.alloc,
                cur.fst, ⟨.ref ex target, .slot cur.slot, false⟩, [⟨target, .mem addr, ex⟩]⟩)
              ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq,
                ⟨ctx.at_.inv,
                  .ofSlots (ctx :=
                    ⟨e.run, cur.alloc, cur.slot, 1, ⟨.ref ex target, .slot cur.slot, false⟩⟩)
                    ctx.fitsA (by simp [varCell, Ty.isWide, Cell.slots]) (by simp),
                  by
                  simpa [varCell, Ty.isWide, Holds, Ty.admits, wordOf, refAddr, rv.home] using
                    slotWord,
                  by simpa [Borrow.NoAlias.pointsBelow] using rv.lt, fun _ _ _ => rfl⟩,
                ctx.wcLe, Nat.le_refl _, fun spans => by
                simp [hw, paramView, rv.enc, targetCells, ParamClass.wordCount]⟩⟩

/-- Decoded target cell and encoding for a slice parameter. This is proof-only evidence. -/
private structure SliceStepView {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (ex : Bool) (target : Ty) (elems : List Val) (addr : Nat) (bytes : List UInt8) : Prop where
  /-- aggregate encodes to `bytes` -/
  enc : (Ty.arr target elems.length).encode width (.agg elems) = some bytes
  /-- target cell exists at `cur.nextLevel` -/
  cellLookup :
    cellAt (cellsOf e.run cur.scope) cur.nextLevel = some ⟨.arr target elems.length, .mem addr, ex⟩
  /-- `homeIn` resolves to the target cell -/
  home : homeIn e.run cur.scope ⟨cur.nextLevel, []⟩ = some ⟨addr, .arr target elems.length, ex⟩
  /-- target cell level is in bounds of `cur.st.cells` -/
  lt : cur.nextLevel < cur.st.cells.length

/-- Inputs for decoding a slice parameter's target cell and encoding. This is data. -/
private structure SliceStepQuery where
  /-- head step data -/
  head : StepHeadData
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- slice element type -/
  target : Ty
  /-- slice elements -/
  elems : List Val
  /-- slice data pointer word -/
  addr : Nat
  /-- slice length word -/
  len : Nat
  /-- remaining argument words -/
  restWords : List Nat

/-- Preconditions for `slice_step_view`. This is proof-only evidence. -/
private structure SliceStepExtra (q : SliceStepQuery) : Prop where
  /-- head type is `.slice q.exclusive q.target` -/
  tyEq : q.head.ty = .slice q.exclusive q.target
  /-- head class is `.slice` -/
  clsEq : q.head.cls = .slice
  /-- head argument value is `.agg q.elems` -/
  valEq : q.head.val = .agg q.elems
  /-- remaining words start with `q.addr :: q.len :: q.restWords` -/
  wordsEq : q.head.cur.words = q.addr :: q.len :: q.restWords

/-- Extract `SliceStepView` for a slice parameter whose words are `q.addr :: q.len :: q.restWords`. -/
private theorem slice_step_view {q : SliceStepQuery} (ctx : StepHeadCtx q.head)
    (extra : SliceStepExtra q) :
    q.len = q.elems.length ∧
      ∃ bytes, SliceStepView q.head.entry q.head.cur q.exclusive q.target q.elems q.addr bytes := by
  cases q with
  | mk d ex target elems addr len ws =>
    cases d with
    | mk width e cur ty tys cls classes val vals count after en
      params =>
      dsimp only at ctx extra ⊢
      have hTy : ty = .slice ex target := extra.tyEq
      have hCls : cls = .slice := extra.clsEq
      have hVal : val = .agg elems := extra.valEq
      have hw : cur.words = addr :: len :: ws := extra.wordsEq
      subst hTy hCls
      have here := ctx.here
      rw [hVal, hw] at here
      obtain ⟨bytes, henc⟩ :
        ∃ bytes, (Ty.arr target elems.length).encode width (.agg elems) = some bytes := by
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
        split at here
        · exact ⟨_, ‹_›⟩
        · simp only [Bool.false_eq_true] at here
      obtain rfl : len = elems.length := by
        simp [paramView, henc, ParamClass.wordCount] at here
        exact here.1.1
      have cellLookup :
        cellAt (cellsOf e.run cur.scope) cur.nextLevel =
          some ⟨.arr target elems.length, .mem addr, ex⟩ := by
        have hT := ctx.at_.targets 0 ⟨.arr target elems.length, .mem addr, ex⟩
        rw [ctx.tysEq, ctx.classesEq, ctx.valsEq, hVal, hw] at hT
        simpa [argsView, paramView, henc, targetCells, ParamClass.wordCount] using hT
      exact
        ⟨rfl, bytes, henc, cellLookup, by simp [homeIn, pathHome, cellLookup, selAddr], by
          rw [ctx.at_.inv.cells.1]
          exact (cellAt_index cellLookup).1⟩

/-- Advance `ParamsAt` after decoding a slice parameter's target cell and encoding. -/
private theorem slice_step_next {q : SliceStepQuery} {bytes : List UInt8} (ctx : StepHeadCtx q.head)
    (extra : SliceStepExtra q) (hLen : q.len = q.elems.length)
    (sv : SliceStepView q.head.entry q.head.cur q.exclusive q.target q.elems q.addr bytes) :
    ParamsAt q.head.entry
      { q.head.cur with
        tys := q.head.tys
        classes := q.head.classes
        vals := q.head.vals
        slot := q.head.cur.slot + (ParamClass.slice).wordCount
        words := q.head.cur.words.drop (ParamClass.slice).wordCount
        scope := q.head.cur.scope.push ⟨.slice q.exclusive q.target, .slot q.head.cur.slot, false⟩
        st := q.head.cur.st.push (.slice ⟨q.head.cur.nextLevel, []⟩ 0 q.elems.length)
        nextLevel := q.head.cur.nextLevel + 1 } := by
  cases q with
  | mk d ex target elems addr len ws =>
    cases d with
    | mk width e cur ty tys cls classes val vals count after en
      params =>
      dsimp only at ctx extra hLen sv ⊢
      have hTy : ty = .slice ex target := extra.tyEq
      have hCls : cls = .slice := extra.clsEq
      have hValEq : val = .agg elems := extra.valEq
      have hw : cur.words = addr :: len :: ws := extra.wordsEq
      subst hTy hCls
      have h0 : cur.fst.frame.slots cur.slot = BitVec.ofNat width.bits addr := by
        simpa [hw] using ctx.at_.held 0 (by simp [hw])
      have h1 : cur.fst.frame.slots (cur.slot + 1) = BitVec.ofNat width.bits elems.length := by
        rw [← hLen]
        simpa [hw] using ctx.at_.held 1 (by simp [hw])
      have hSmall : elems.length < 2 ^ width.bits := by
        rw [← hLen]
        exact ctx.at_.small len (by simp [hw])
      exact
        ctx.at_.next (adv :=
          ⟨.slice ex target, tys, .slice, classes, val, .slice ⟨cur.nextLevel, []⟩ 0 elems.length,
            vals, cur.alloc, cur.fst, ⟨.slice ex target, .slot cur.slot, false⟩,
            [⟨.arr target elems.length, .mem addr, ex⟩]⟩)
          ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq,
            ⟨ctx.at_.inv,
              .ofSlots (ctx :=
                ⟨e.run, cur.alloc, cur.slot, 2, ⟨.slice ex target, .slot cur.slot, false⟩⟩)
                ctx.fitsA (by simp [varCell, Ty.isWide, Cell.slots]) (by simp),
              by simpa [varCell, Ty.isWide, Holds, SliceHolds, sv.home] using ⟨hSmall, h0, h1⟩, by
              simpa [Borrow.NoAlias.pointsBelow] using sv.lt, fun _ _ _ => rfl⟩,
            ctx.wcLe, Nat.le_refl _, fun spans => by
            simp [hValEq, hw, hLen, paramView, sv.enc, targetCells, ParamClass.wordCount]⟩

/-- Step `ParamsAt` past a slice parameter. -/
private theorem ParamsAt.step_slice {d : StepHeadData} {ex : Bool} {target : Ty}
    (ctx : StepHeadCtx d) (hTy : d.ty = .slice ex target) : ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at hTy ctx ⊢
    subst hTy
    obtain ⟨_, hc⟩ := ctx.classEq
    simp only [ParamClass.ofTy] at hc
    split at hc
    · cases hc
    · cases hc
      have lowered := ctx.lowered
      simp only [lowerParams] at lowered
      obtain ⟨rest, restOk, paramsEq⟩ :=
        lowerParams_skip_ok (inp :=
          ⟨width, e.fn.body, tys, classes, cur.slot + 2, count, cur.alloc, after, params,
            ⟨.slice ex target, .slot cur.slot, false⟩, .skip⟩)
          lowered
      obtain ⟨elems, later, hOut⟩ :=
        entryCells_slice_step ⟨.slice ex target, tys, val, vals, cur.nextLevel⟩ rfl ctx.entry
      have hValEq : val = .agg elems := hOut.valEq
      have hEn :
        en =
          ⟨.slice ⟨cur.nextLevel, []⟩ 0 elems.length :: later.params,
            .agg elems :: later.targets⟩ :=
        hOut.cellsEq
      have laterOk : entryCells tys vals (cur.nextLevel + 1) = some later := hOut.laterOk
      cases hw : cur.words with
      | nil =>
        have := ctx.wcLe
        simp [hw, ParamClass.wordCount] at this
      | cons addr restW =>
        cases restW with
        | nil =>
          have := ctx.wcLe
          simp [hw, ParamClass.wordCount] at this
        | cons len
          ws =>
          let q : SliceStepQuery :=
            ⟨⟨width, e, cur, .slice ex target, tys, .slice, classes, val, vals, count, after, en,
                params⟩,
              ex, target, elems, addr, len, ws⟩
          have extra : SliceStepExtra q := ⟨rfl, rfl, hValEq, hw⟩
          obtain ⟨hLen, bytes, sv⟩ := slice_step_view (q := q) ctx extra
          exact
            ⟨⟨⟨.slice ex target, .slot cur.slot, false⟩, .skip, rest, cur.alloc, cur.fst,
                .slice ⟨cur.nextLevel, []⟩ 0 elems.length,
                [⟨.arr target elems.length, .mem addr, ex⟩], later⟩,
              paramsEq, restOk, ctx.wcLe, rfl, rfl, Reaches.skip cur.fst, laterOk, by simp [hEn],
              slice_step_next (q := q) ctx extra hLen sv⟩

/-- Unpacked class and frame-lowering facts for a small aggregate parameter. This is proof-only
evidence. -/
private structure AggStepView (d : StepHeadData) (fl : FrameLowered) : Prop where
  /-- class is a single word of `d.ty.size d.width` bytes -/
  clsEq : d.cls = .word (d.ty.size d.width)
  /-- aggregate type holds no reference -/
  noRef : Ty.holdsRef d.ty = false
  /-- aggregate fits in one machine word -/
  small : d.ty.size d.width ≤ d.width.bytes
  /-- `lowerParams` unpacked into `fl` -/
  flOk :
    FrameLoweredOk
      ⟨d.width, d.entry.fn.body, d.ty, d.tys, d.ty.size d.width, d.classes, d.cur.slot, d.count,
        d.cur.alloc, d.after, d.params⟩
      fl

/-- Unpack class and lowering obligations for a small aggregate parameter. -/
private theorem agg_step_view {d : StepHeadData} (ctx : StepHeadCtx d)
    (hByRef : d.ty.isByRef = false) (hNotUnit : d.ty ≠ .unit) (hNotScalar : ∀ s, d.ty ≠ .scalar s) :
    ∃ fl : FrameLowered, AggStepView d fl := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at ctx hByRef hNotUnit hNotScalar ⊢
    obtain ⟨_, hc⟩ := ctx.classEq
    have lowered := ctx.lowered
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
        · cases hc
          simp only [lowerParams] at lowered
          obtain ⟨fl, flOk⟩ :=
            lowerParams_frame_ok (inp :=
              ⟨width, e.fn.body, _, tys, _, classes, cur.slot, count, cur.alloc, after, params⟩)
              lowered
          exact
            ⟨fl, rfl, by simpa [Lower.Ty.holdsRef, Bool.not_eq_true] using hNoRef, by omega, flOk⟩
        · cases hc

/-- Step `ParamsAt` past a small aggregate parameter passed in one word and stored in the frame. -/
private theorem ParamsAt.step_agg {d : StepHeadData} (ctx : StepHeadCtx d)
    (hByRef : d.ty.isByRef = false) (hNotUnit : d.ty ≠ .unit) (hNotScalar : ∀ s, d.ty ≠ .scalar s) :
    ∃ step, ParamStepOut d step := by
  obtain ⟨fl, av⟩ := agg_step_view ctx hByRef hNotUnit hNotScalar
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at ctx hByRef hNotUnit hNotScalar av ⊢
    have hClsEq : cls = .word (ty.size width) := av.clsEq
    subst hClsEq
    obtain ⟨later, laterOk, hEnEq⟩ :=
      entryCells_plain ⟨ty, tys, val, vals, cur.nextLevel⟩ hByRef ctx.entry
    have hEn : en = ⟨val :: later.params, later.targets⟩ := hEnEq
    obtain ⟨fstNext, reach, nextAt⟩ :=
      ctx.at_.frame (spec :=
        ⟨ty, tys, ty.size width, classes, val, vals, fl.off, fl.allocDataOut, fl.allocStoreOut,
          fl.storeStmt⟩)
        ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq, rfl, av.small, av.noRef, hByRef, hNotUnit,
          av.flOk.allocOk, av.flOk.writeOk, ctx.fitsRest av.flOk.restOk⟩
    exact
      ⟨⟨⟨ty, .frame fl.off, false⟩, seqs [.frameAddr fl.allocDataOut.nextSlot fl.off, fl.storeStmt],
          fl.rest, fl.allocStoreOut, fstNext, val, [], later⟩,
        av.flOk.paramsEq, av.flOk.restOk, ctx.wcLe, rfl, rfl, reach, laterOk, by simp [hEn], nextAt⟩

/-- Proof obligations for calling `ParamsAt.step`. This is proof-only evidence. -/
private structure StepCallIn (d : StepHeadData) : Prop where
  /-- `ParamsAt` holds at `d.cur` -/
  at_ : ParamsAt d.entry d.cur
  /-- cursor types match -/
  tysEq : d.cur.tys = d.ty :: d.tys
  /-- cursor classes match -/
  classesEq : d.cur.classes = d.cls :: d.classes
  /-- cursor values match -/
  valsEq : d.cur.vals = d.val :: d.vals
  /-- lowering of `d.ty :: d.tys` succeeds -/
  lowered :
    lowerParams d.width d.entry.fn.body (d.ty :: d.tys) (d.cls :: d.classes) d.cur.slot d.count
        d.cur.alloc =
      .ok (d.params, d.after)
  /-- `entryCells` succeeds -/
  entry : entryCells (d.ty :: d.tys) (d.val :: d.vals) d.cur.nextLevel = some d.cells
  /-- final allocator fits in `dataBytes` -/
  fits : d.after.dataMax ≤ d.entry.flatFn.dataBytes

/-- Step `ParamsAt` past a unit parameter. -/
private theorem ParamsAt.step_unit {d : StepHeadData} (ctx : StepHeadCtx d) (hTy : d.ty = .unit) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at hTy ctx ⊢
    subst hTy
    obtain ⟨_, hc⟩ := ctx.classEq
    cases hc
    have hLowUnit := ctx.lowered
    simp only [lowerParams] at hLowUnit
    obtain ⟨rest, restOk, paramsEq⟩ :=
      lowerParams_skip_ok (inp :=
        ⟨width, e.fn.body, tys, classes, cur.slot, count, cur.alloc, after, params,
          ⟨.unit, .none, false⟩, .skip⟩)
        hLowUnit
    obtain ⟨later, laterOk, hEnEq⟩ :=
      entryCells_plain ⟨.unit, tys, val, vals, cur.nextLevel⟩ rfl ctx.entry
    have hEn : en = ⟨val :: later.params, later.targets⟩ := hEnEq
    obtain rfl : val = .unit := by simpa [ParamClass.wordCount, paramView] using ctx.here
    exact
      ⟨⟨⟨.unit, .none, false⟩, .skip, rest, cur.alloc, cur.fst, .unit, [], later⟩, paramsEq, restOk,
        ctx.wcLe, rfl, rfl, Reaches.skip cur.fst, laterOk, by simp [hEn],
        ctx.at_.next (adv :=
          ⟨.unit, tys, .none, classes, .unit, .unit, vals, cur.alloc, cur.fst,
            ⟨.unit, .none, false⟩, []⟩)
          ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq,
            ⟨ctx.at_.inv,
              .ofSlots (ctx := ⟨e.run, cur.alloc, cur.slot, 0, ⟨.unit, .none, false⟩⟩) ctx.fitsA
                (by simp [varCell, Cell.slots]) (by simp),
              by simp [varCell, Holds], rfl, fun _ _ _ => rfl⟩,
            Nat.zero_le _, Nat.le_refl _, fun spans =>
            targetCells_plain ⟨e.mem, .none, .unit, .unit, []⟩ rfl⟩⟩

/-- The code of one parameter binds it, leaving `ParamsAt` for the parameters after it, whose
code is lowered from there. -/
private theorem ParamsAt.step {d : StepHeadData} (inp : StepCallIn d) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width e cur ty tys cls classes val vals count after en
    params =>
    dsimp only at inp ⊢
    obtain ⟨index, clsOk⟩ := inp.at_.classOk
    rw [inp.tysEq, inp.classesEq] at clsOk
    obtain ⟨_, _, hCons⟩ := paramClasses_cons clsOk
    obtain ⟨rfl, rfl⟩ := List.cons.inj hCons.eq
    have here :
      (paramView width e.mem cls ty val (cur.words.take cls.wordCount)).represents = true := by
      have hRep := inp.at_.represents
      rw [inp.tysEq, inp.classesEq, inp.valsEq] at hRep
      simp only [argsView, Bool.and_eq_true] at hRep
      exact hRep.1
    have wcLe : cls.wordCount ≤ cur.words.length := by
      have := paramView_length ⟨e.mem, cls, ty, val, cur.words.take cls.wordCount⟩ here
      simp at this
      omega
    have fitsA : cur.alloc.dataMax ≤ e.flatFn.dataBytes :=
      Nat.le_trans
        (grows_lowerParams width e.fn.body (ty :: tys) (cls :: classes) cur.slot count cur.alloc
            params after inp.lowered).size
        inp.fits
    have fitsRest :
      ∀ {a1 : Alloc} {rest : Params},
        lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 =
            .ok (rest, after) →
          a1.dataMax ≤ e.flatFn.dataBytes :=
      fun {a1 rest} h =>
      Nat.le_trans
        (grows_lowerParams width e.fn.body tys classes (cur.slot + cls.wordCount) count a1 rest
            after h).size
        inp.fits
    let hd : StepHeadData :=
      ⟨width, e, cur, ty, tys, cls, classes, val, vals, count, after, en, params⟩
    have ctx : StepHeadCtx hd :=
      ⟨inp.tysEq, inp.classesEq, inp.valsEq, inp.at_, ⟨index, hCons.headOk⟩, here, wcLe, fitsA,
        fitsRest, inp.lowered, inp.entry⟩
    cases ty with
    | unit => exact ParamsAt.step_unit (d := hd) ctx rfl
    | scalar s =>
      by_cases hle : s.bytes width ≤ width.bytes
      · exact ParamsAt.step_scalar_narrow (d := hd) ctx rfl hle
      · exact ParamsAt.step_scalar_wide (d := hd) ctx rfl (Nat.lt_of_not_ge hle)
    | ref ex target => exact ParamsAt.step_ref (d := hd) ctx rfl
    | slice ex target => exact ParamsAt.step_slice (d := hd) ctx rfl
    | arr _ _
    | struct _ _
    | enum _ _
    | slots _ _ => exact ParamsAt.step_agg (d := hd) ctx rfl (by simp) (by simp)

/-- Output of running all parameter entry code via `ParamsAt.entry`. This is proof-only evidence. -/
private structure ParamsEntryOut {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (after : Alloc) (params : Params) (en : EntryCells) : Prop where
  /-- parameter variable types match `cur.tys` -/
  varTys : params.vars.map (·.ty) = cur.tys
  /-- all parameter variables are read-only -/
  readOnly : ∀ v ∈ params.vars, v.writable = false
  /-- entry code reaches a post-entry state with `Inv` -/
  reachesInv :
    ∃ fst',
      Reaches e.flat params.entry cur.fst fst' ∧
        Inv e.run { cur.scope with vars := params.vars.reverse ++ cur.scope.vars }
          { after with nextSlot := cur.slot + cur.words.length }
          { cur.st with cells := en.params.reverse ++ cur.st.cells } fst'

/-- Inputs for the base case `ParamsAt.entry_nil`. This is data. -/
private structure EntryNilCtx where
  /-- target machine width -/
  width : Width
  /-- function entry context -/
  entry : Entry width
  /-- current parameter cursor -/
  cur : ParamsCursor width
  /-- total parameter count -/
  count : Nat
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered parameters result -/
  params : Params
  /-- entry cells -/
  cells : EntryCells

/-- Base case of `ParamsAt.entry` when no parameters remain. -/
private theorem ParamsAt.entry_nil {c : EntryNilCtx} (hTys : c.cur.tys = [])
    (at_ : ParamsAt c.entry c.cur)
    (lowered :
      lowerParams c.width c.entry.fn.body c.cur.tys c.cur.classes c.cur.slot c.count c.cur.alloc =
        .ok (c.params, c.after))
    (entry : entryCells c.cur.tys c.cur.vals c.cur.nextLevel = some c.cells) :
    ParamsEntryOut c.entry c.cur c.after c.params c.cells := by
  cases c with
  | mk width e cur count after params
    en =>
    dsimp only at hTys at_ lowered entry ⊢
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
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
        obtain rfl : en = ⟨[], []⟩ := by simpa only [entryCells, Option.some.injEq] using entry.symm
        have hWords : cur.words = [] := by
          have rep := at_.represents
          rw [hTys, hCls, hVals] at rep
          cases hw : cur.words with
          | nil => rfl
          | cons _ _ =>
            rw [hw] at rep
            simp only [argsView, Bool.false_eq_true] at rep
        exact
          ⟨by simp [hTys], (fun _ h => nomatch h),
            ⟨cur.fst, Reaches.skip cur.fst, by
              simpa only [hWords, List.reverse_nil, List.nil_append, List.length_nil,
                Nat.add_zero] using at_.inv⟩⟩

/-- The code of the parameters binds each of them, as `Inv.push` binds a variable. -/
private theorem ParamsAt.entry {width : Width} {e : Entry width} :
    ∀ {tys : List Ty} (cur : ParamsCursor width) {count : Nat} {after : Alloc} {params : Params}
      {en : EntryCells},
      cur.tys = tys →
        ParamsAt e cur →
        lowerParams width e.fn.body cur.tys cur.classes cur.slot count cur.alloc =
          .ok (params, after) →
        entryCells cur.tys cur.vals cur.nextLevel = some en →
        after.dataMax ≤ e.flatFn.dataBytes → ParamsEntryOut e cur after params en
  | [], cur, count, after, params, en, hTys, at_, lowered, entry, _ =>
    ParamsAt.entry_nil (c := ⟨width, e, cur, count, after, params, en⟩) hTys at_ lowered entry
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
        obtain ⟨step, stepOut⟩ :=
          ParamsAt.step (d :=
            ⟨width, e, cur, ty, tys, cls, classes, val, vals, count, after, en, params⟩)
            ⟨at_, hTys, hCls, hVals, lowered, entry, fits⟩
        have sub :=
          ParamsAt.entry
            { tys, classes, vals, words := cur.words.drop cls.wordCount,
              slot := cur.slot + cls.wordCount, nextLevel := cur.nextLevel + step.preTargets.length,
              alloc := step.nextAlloc, scope := cur.scope.push step.var,
              st := cur.st.push step.paramVal, fst := step.fstNext }
            rfl stepOut.nextAt stepOut.restOk stepOut.laterOk fits
        obtain ⟨fst', reachRest, inv⟩ := sub.reachesInv
        have hParamsEq : params = ⟨step.var :: step.rest.vars, step.code.seq step.rest.entry⟩ :=
          stepOut.paramsEq
        rw [hParamsEq]
        refine
          ⟨by simp only [hTys, List.map_cons, stepOut.varTy, sub.varTys], fun u hu =>
            (List.mem_cons.1 hu).elim (fun h => by simpa [h] using stepOut.varWritable)
              (sub.readOnly u),
            fst', stepOut.reach.seq reachRest, ?_⟩
        have hWcLe : cls.wordCount ≤ cur.words.length := stepOut.wcLe
        have hParamsList : en.params = step.paramVal :: step.later.params := stepOut.paramsList
        rw [show
            cur.slot + cls.wordCount + (cur.words.drop cls.wordCount).length =
              cur.slot + cur.words.length
            by
            simp only [List.length_drop]
            omega] at inv
        simpa [Scope.push, State.push, hParamsList] using inv

/-- At the end of the parameters' code, every parameter is bound and `Inv` holds of the scope
of the function's body, with the parameters' types. -/
-- readability-allow: binders (public LowerSimFnEntry API called by LowerCt)
public theorem Entry.Ok.paramsInv {width : Width} {e : Entry width} (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) {params : Params} {a' : Alloc}
    (lowered :
      lowerParams width e.fn.body e.fn.sig.params e.conv.params e.hiddenCount e.fn.sig.params.length
          { nextSlot := e.conv.argWords } =
        .ok (params, a'))
    (fits : a'.dataMax ≤ e.flatFn.dataBytes) :
    params.vars.map (·.ty) = e.fn.sig.params ∧
      (∀ v ∈ params.vars, v.writable = false) ∧
      ∃ fst',
        Reaches e.flat params.entry e.start fst' ∧
          Inv e.run { e.scope with vars := params.vars.reverse } a'
            { cells := en.params.reverse ++ en.targets.reverse, world := e.world, steps := 0 }
            fst' := by
  have len := ok.parts.1
  have rep := ok.parts.2.1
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
      st := { cells := en.targets.reverse, world := e.world, steps := 0 }, fst := e.start }
  have at_ : ParamsAt e cur :=
    { inv := ok.baseInv hen, classOk := ⟨0, (ofSig_parts ok.conv).1⟩, represents := rep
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
  have out := ParamsAt.entry cur rfl at_ lowered hen fits
  obtain ⟨fst', reach, inv⟩ := out.reachesInv
  have g :=
    (grows_lowerParams width e.fn.body e.fn.sig.params e.conv.params e.hiddenCount
        e.fn.sig.params.length { nextSlot := e.conv.argWords } params a' lowered).slots
  rw [show e.scope.vars = [] from rfl, List.append_nil] at inv
  have gSlots : e.conv.argWords ≤ a'.nextSlot := g
  exact
    ⟨out.varTys, out.readOnly, fst', reach,
      inv.realloc
        (inv.allocated.grow
          ⟨show e.hiddenCount + (paramWords e.conv e.words).length ≤ a'.nextSlot by omega,
            Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)⟩

end Millipede.Lower.Sim
