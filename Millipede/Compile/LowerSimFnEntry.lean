module

public import Millipede.Compile.LowerSimAbi

/-!
# The entry of a lowered function

A call of a lowered function starts its body from the words and memory the caller passes. This
file builds the run of such a call and the relation `Inv` at the start of its body. The run's
cells below the parameters are the targets of the reference and slice parameters, at the spans
the caller passed, `targetCells`, and `Inv` holds of them alone at entry, `Ok.baseInv`.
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
private theorem paramView_span {width : Width} {mem : Memory} {ty : Ty}
    (byRef : ty.isByRef = false) :
    ∀ cls val words, (paramView width mem cls ty val words).span = none := by
  intro cls val words
  unfold paramView
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | cases byRef

/-- A parameter not passed by reference adds no cell to the targets. -/
private theorem targetCells_plain {width : Width} {mem : Memory} {ty : Ty}
    (byRef : ty.isByRef = false) :
    ∀ cls val words tys vals spans,
      targetCells (ty :: tys) (val :: vals)
          ((paramView width mem cls ty val words).span.toList ++ spans) =
        [] ++ targetCells tys vals spans := by
  intro cls val words tys vals spans
  rw [paramView_span byRef]
  cases ty <;>
    first
    | rfl
    | cases byRef

/-- A parameter not passed by reference adds its value to the parameters' values and no target. -/
private theorem entryCells_plain {ty : Ty} {tys : List Ty} {val : Val} {vals : List Val}
    {next : Nat} (byRef : ty.isByRef = false) :
    entryCells (ty :: tys) (val :: vals) next =
      (entryCells tys vals next).map fun later => ⟨val :: later.params, later.targets⟩ := by
  cases ty <;> simp only [Ty.isByRef] at byRef
  case ref | slice => cases byRef
  all_goals rfl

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
    obtain ⟨headCls, tailCls, pc⟩ := paramClasses_cons_view cls
    have hClsEq := pc.classesEq
    subst hClsEq
    simp only [argsView, Bool.and_eq_true] at rep ⊢
    obtain ⟨here, rest⟩ := rep
    by_cases byRef : ty.isByRef = false
    · obtain ⟨later, laterOk, rfl⟩ := by
        simpa only [entryCells_plain byRef, Option.map_eq_some_iff] using entry
      rw [targetCells_plain byRef, paramView_span byRef]
      exact targets_ok (en := later) pc.tailOk rest laterOk
    · rcases ofTy_class pc.headOk with ⟨_, hUnit⟩ | ⟨_, cw⟩ | ⟨_, _, cw⟩ | ⟨ex, target, cr⟩ |
        ⟨ex, elem, cs⟩
      · simp [hUnit, Ty.isByRef] at byRef
      · exact absurd cw.byVal byRef
      · exact absurd cw.byVal byRef
      · rw [cr.tyEq] at here entry ⊢
        rw [cr.clsEq] at here rest ⊢
        obtain ⟨later, laterOk, rfl⟩ := by
          simpa only [entryCells, Option.map_eq_some_iff] using entry
        match words with
        | [] => simp [paramView, ParamClass.wordCount] at here
        |
        addr ::
            ws =>
          simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
          cases hEnc : target.encode width v <;> simp only [hEnc, Bool.false_eq_true] at here ⊢
          rename_i bytes
          simp only [Bool.and_eq_true, decide_eq_true_eq] at here
          exact
            ⟨⟨rfl, rfl, cr.noRef, (Layout.roundTrip width _ _ _ hEnc).1, ⟨bytes, hEnc, here.1⟩,
                here.2⟩,
              targets_ok pc.tailOk rest laterOk⟩
      · rw [cs.tyEq] at here entry ⊢
        rw [cs.clsEq] at here rest ⊢
        match v, words with
        | .agg elems,
          addr ::
            len ::
            ws =>
          obtain ⟨later, laterOk, rfl⟩ := by
            simpa only [entryCells, Option.map_eq_some_iff] using entry
          simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
          cases hEnc : (Ty.arr elem elems.length).encode width (.agg elems) <;>
            simp only [hEnc, Bool.false_eq_true] at here ⊢
          rename_i bytes
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at here
          exact
            ⟨⟨rfl, rfl, by simpa [Lower.Ty.holdsRef] using cs.noRef,
                (Layout.roundTrip width _ _ _ hEnc).1, ⟨bytes, hEnc, here.1.2⟩, here.2⟩,
              targets_ok pc.tailOk rest laterOk⟩
        | .agg _, [] | .agg _, [_] => simp [paramView, ParamClass.wordCount] at here
        | .unit, _ | .scalar _ _, _ | .ref _, _ | .slice _ _ _, _ => simp [entryCells] at entry

/-- Witness for one indexed entry of `TargetsOk`. This is proof-only evidence. -/
private structure TargetAtIdx (width : Width) (mem : Memory) (spans : List Span) (vals : List Val)
    (idx : Nat) (cell : Cell) (span : Span) (val : Val) : Prop where
  /-- span at index `idx` -/
  spanAt : spans[idx]? = some span
  /-- value at index `idx` -/
  valAt : vals[idx]? = some val
  /-- target validity for the entry -/
  ok : TargetOk width mem cell span val

/-- `TargetsOk` at each position of its lists, which have one length. -/
private theorem TargetsOk.view {width : Width} {mem : Memory} {cs : List Cell} {ss : List Span}
    {vs : List Val} (h : TargetsOk width mem cs ss vs) :
    cs.length = vs.length ∧
      ss.length = vs.length ∧
      ∀ idx cell,
        cs[idx]? = some cell → ∃ span val, TargetAtIdx width mem ss vs idx cell span val := by
  induction cs generalizing ss vs with
  | nil =>
    cases ss <;> cases vs <;>
      first
      | exact ⟨rfl, rfl, fun _ _ h' => by simp at h'⟩
      | exact h.elim
  | cons c cs ih =>
    cases ss with
    | nil => exact h.elim
    | cons s ss =>
      cases vs with
      | nil => exact h.elim
      | cons v vs =>
        obtain ⟨here, rest⟩ := h
        obtain ⟨cLen, sLen, atIdx⟩ := ih rest
        refine ⟨congrArg (· + 1) cLen, congrArg (· + 1) sLen, fun idx cell hCell => ?_⟩
        cases idx with
        | zero =>
          cases hCell
          exact ⟨s, v, rfl, rfl, here⟩
        | succ idx =>
          obtain ⟨span, val, hAt⟩ := atIdx idx cell hCell
          exact ⟨span, val, hAt.spanAt, hAt.valAt, hAt.ok⟩

/-- A target's cell spans exactly the span its parameter passes. -/
private theorem TargetOk.span {width : Width} {mem : Memory} {cell : Cell} {span : Span} {val : Val}
    (h : TargetOk width mem cell span val) : cell.span width = some span := by
  simp only [Cell.span, h.place, h.writable, ← h.len]

/-- Query and proof bundle for pairwise disjointness of two spans in an `exclusiveApart` list.
This is a mix of data and proof-only evidence. -/
private structure ApartPair where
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
  /-- list satisfies `exclusiveApart` -/
  apart : exclusiveApart spans = true
  /-- indices are distinct -/
  ne : idx1 ≠ idx2
  /-- first span is at `idx1` -/
  at1 : spans[idx1]? = some span1
  /-- second span is at `idx2` -/
  at2 : spans[idx2]? = some span2
  /-- at least one span is exclusive -/
  either : (span1.exclusive || span2.exclusive) = true

/-- Two spans of a list whose exclusive spans are apart are apart when either is exclusive. -/
private theorem exclusiveApart_get (q : ApartPair) : q.span1.disjoint q.span2 = true := by
  have apart := q.apart
  simp only [exclusiveApart, List.all_eq_true, List.mem_range] at apart
  have hPair :=
    apart q.idx1 (List.getElem?_eq_some_iff.1 q.at1).1 q.idx2 (List.getElem?_eq_some_iff.1 q.at2).1
  simp only [List.getD_eq_getElem?_getD, q.at1, q.at2, Bool.or_eq_true] at hPair
  rcases hPair with h | h
  · cases hx : q.span1.exclusive <;> cases hy : q.span2.exclusive
    · have either := q.either
      simp only [hx, hy, Bool.false_or, Bool.false_eq_true] at either
    all_goals
      simp only [Option.getD_some, hx, hy, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, or_false, beq_iff_eq] at h
      exact absurd h q.ne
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
    e.view.spans = e.args.spans ++ (hiddenSpan e.conv e.words).toList := by
  have _ := ok.represents
  rfl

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

/-- The hidden result buffer at entry is writable and fits in the address space. -/
private theorem Ok.hiddenWritable (ok : e.Ok) {span : Span}
    (hs : Lower.hiddenSpan e.conv e.words = some span) :
    e.mem.writable span.addr span.len = true ∧ span.addr + span.len ≤ 2 ^ width.bits := by
  have h := ok.represents
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h
  have hHid :
    match Lower.hiddenSpan e.conv e.words with
    | none => True
    | some span =>
      e.mem.writable span.addr span.len = true ∧ span.addr + span.len ≤ 2 ^ width.bits := by
    grind
  simpa [hs] using hHid

/-- All exclusive spans at entry, covering arguments and any hidden buffer, are pairwise
disjoint. -/
private theorem Ok.exclusiveSpansApart (ok : e.Ok) :
    exclusiveApart (e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList) = true := by
  have h := ok.represents
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h
  dsimp only [args]
  grind

/-- Every cell at index `idx` of `cellsOf e.run e.scope` has matching `TargetAtIdx` evidence at
its unreversed target index. -/
private theorem Ok.baseTargetAt (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) {idx : Nat} {cell : Cell}
    (hc : (cellsOf e.run e.scope)[idx]? = some cell) :
    ∃ span val,
      TargetAtIdx width e.mem e.args.spans en.targets
        ((targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - idx) cell span val := by
  obtain ⟨-, -, atIdx⟩ := (ok.targets hen).view
  rw [cellsOf_scope] at hc
  have hi : idx < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
    simpa using (List.getElem?_eq_some_iff.1 hc).1
  rw [List.getElem?_reverse hi] at hc
  exact atIdx _ cell hc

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
  obtain ⟨sp, _, ta⟩ := ok.baseTargetAt hen hidx
  have hSpan : sp = span := Option.some.inj (ta.ok.span.symm.trans hs)
  subst hSpan
  refine ⟨ta.ok.fits, access_cons.1 ta.ok.access.1, fun hw => ?_⟩
  have hWr : sp.exclusive = true := by
    rw [← ta.ok.writable]
    exact hw
  refine ⟨access_cons.2 (ta.ok.access.2 hWr), fun a ha => .inr ⟨sp, ?_, hWr, ha⟩⟩
  simp only [run, ok.spansEq, List.mem_append, List.mem_of_getElem? ta.spanAt, true_or]

/-- The hidden result buffer at entry satisfies `HiddenOk`. -/
private theorem Ok.baseHiddenOk (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) : HiddenOk e.run e.scope e.start.mem := by
  intro bytes h
  obtain ⟨_, _, hs⟩ := ok.hiddenSpan h
  obtain ⟨writable, fits⟩ := ok.hiddenWritable hs
  refine ⟨fits, access_cons.2 writable, fun a lo hi => ?_, fun cell hc span' hs' => ?_⟩
  · refine
      ⟨ok.baseNotFree (Memory.readable_of_writable writable) lo hi, ⟨e.run.hidden, bytes, true⟩, ?_,
        rfl, by simp [Span.contains, lo, hi]⟩
    show _ ∈ e.view.spans
    rw [ok.spansEq, hs]
    simp
  · obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨sp, _, ta⟩ := ok.baseTargetAt hen hidx
    rw [ta.ok.span] at hs'
    cases hs'
    have hSpanLt := (List.getElem?_eq_some_iff.1 ta.spanAt).1
    have app :=
      (List.getElem?_append_left (l₂ := (Lower.hiddenSpan e.conv e.words).toList) hSpanLt).trans
        ta.spanAt
    exact
      exclusiveApart_get
        ⟨e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList,
          (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - idx, e.args.spans.length,
          span', ⟨e.run.hidden, bytes, true⟩, ok.exclusiveSpansApart,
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
  intro i j ne s t hs ht either
  obtain ⟨c, hc, cs'⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨d, hd, ds⟩ := Option.bind_eq_some_iff.1 ht
  have hA : i < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
    simpa [cellsOf_scope] using (List.getElem?_eq_some_iff.1 hc).1
  have hB : j < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
    simpa [cellsOf_scope] using (List.getElem?_eq_some_iff.1 hd).1
  obtain ⟨sa, _, ta⟩ := ok.baseTargetAt hen hc
  obtain ⟨sb, _, tb⟩ := ok.baseTargetAt hen hd
  rw [ta.ok.span] at cs'
  rw [tb.ok.span] at ds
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
  exact
    exclusiveApart_get
      ⟨e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList,
        (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - i,
        (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - j, s, t,
        ok.exclusiveSpansApart,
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
  obtain ⟨cLen, -, -⟩ := (ok.targets hen).view
  have noSlots : (cellsOf e.run e.scope).flatMap Cell.slots = [] :=
    List.flatMap_eq_nil_iff.2 fun cell hc => by
      obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 hc
      obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen hidx
      simp [Cell.slots, ta.ok.place]
  exact
    { runOk :=
        { coreWidth := ok.coreWidth, free := ok.free, block := ok.block, blockEnd := ok.blockEnd,
          targets := fun cell hc span hs a ha => by
            obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 (by simpa [cellsOf_scope] using hc)
            obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen hidx
            rw [ta.ok.span] at hs
            cases hs
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
            exact ok.baseNotFree ta.ok.access.1 ha.1 ha.2 },
      cells :=
        ⟨by simp [cellsOf_scope, cLen], fun idx cell v hc hv => by
          have hLt : idx < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
            simpa [cellsOf_scope] using (List.getElem?_eq_some_iff.1 hc).1
          obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen hc
          rw [List.getElem?_reverse (by omega), ← cLen, ta.valAt] at hv
          cases hv
          obtain ⟨enc, encOk, held⟩ := ta.ok.holds
          simp only [holdsBytes, Bool.and_eq_true, beq_iff_eq] at held
          unfold Holds
          rw [ta.ok.place]
          exact
            ⟨enc, by simpa [Ty.encodeIn_eq width _ _ ta.ok.noRef] using encOk, by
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
            simpa [cellsOf_scope, cLen] using (List.getElem?_eq_some_iff.1 hv).1
          obtain ⟨_, _, ta⟩ := ok.baseTargetAt hen (List.getElem?_eq_getElem hIdx)
          rw [List.getElem?_reverse (by simpa [cellsOf_scope, cLen] using hIdx), ← cLen,
            ta.valAt] at hv
          cases hv
          exact
            Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
              (Borrow.NoAlias.encode_refFree width _ _ _ ta.ok.holds.choose_spec.1) }

end Entry

/-! ## The parameters -/

/-- Cursor tracking remaining parameters, ABI classes, argument values, incoming words, slot
offset, target cell level, allocator, scope, and states during parameter entry lowering. This is
data. -/
private structure AbiFrameCursor (width : Width) where
  /-- function entry context -/
  entry : Entry width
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

/-- Prepends a head parameter `(ty, cls, val)` onto a tail cursor. -/
private abbrev AbiFrameCursor.cons {width : Width} (tail : AbiFrameCursor width) (ty : Ty)
    (cls : ParamClass) (val : Val) : AbiFrameCursor width :=
  { tail with
    tys := ty :: tail.tys, classes := cls :: tail.classes, vals := val :: tail.vals }

/-- Advances a tail cursor after binding a head parameter of `wc` words and `targetCount` target
cells. -/
private abbrev AbiFrameCursor.advance {width : Width} (tail : AbiFrameCursor width)
    (wc targetCount : Nat) (var : Var) (paramVal : Val) (nextAlloc : Alloc)
    (fstNext : Flat.State width.bits) : AbiFrameCursor width :=
  { tail with
    words := tail.words.drop wc, slot := tail.slot + wc, nextLevel := tail.nextLevel + targetCount,
    alloc := nextAlloc, scope := tail.scope.push var, st := tail.st.push paramVal, fst := fstNext }

/-- Loop invariant of parameter-entry lowering at cursor `cur`, holding `Inv` with slots from
`cur.slot` unused and initialized to `cur.words`. This is proof-only evidence. -/
private structure ParamsAt {width : Width} (cur : AbiFrameCursor width) : Prop where
  /-- the states are related -/
  inv : Inv cur.entry.run cur.scope { cur.alloc with nextSlot := cur.slot } cur.st cur.fst
  /-- the classes are the types' -/
  classOk : ∃ index, paramClasses width index cur.tys = .ok cur.classes
  /-- the words and the caller's memory represent the values -/
  represents :
    (argsView width cur.entry.mem cur.classes cur.tys cur.vals cur.words).represents = true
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
              (argsView width cur.entry.mem cur.classes cur.tys cur.vals cur.words).spans)[k]? =
          some c →
        cellAt (cellsOf cur.entry.run cur.scope) (cur.nextLevel + k) = some c

/-- Post-state and proof obligations for advancing `ParamsAt` past one bound head parameter on
`tail`. This is a mix of data and proof-only evidence. -/
private structure ParamBound {width : Width} (tail : AbiFrameCursor width) where
  /-- head parameter type -/
  ty : Ty
  /-- head parameter ABI class -/
  cls : ParamClass
  /-- head incoming argument value -/
  argVal : Val
  /-- bound Core parameter value -/
  paramVal : Val
  /-- post-parameter allocator -/
  nextAlloc : Alloc
  /-- post-parameter Flat state -/
  fstNext : Flat.State width.bits
  /-- bound variable -/
  var : Var
  /-- target cells consumed by this parameter -/
  preTargets : List Cell
  /-- the states are related before pushing `var` -/
  inv : Inv tail.entry.run tail.scope { tail.alloc with nextSlot := tail.slot } tail.st fstNext
  /-- the parameter's home is new -/
  home :
    FreshHome tail.entry.run { tail.alloc with nextSlot := tail.slot }
      { nextAlloc with nextSlot := tail.slot + cls.wordCount } var
  /-- the home holds the parameter's value -/
  holds :
    Holds width (homeIn tail.entry.run tail.scope) fstNext (varCell width tail.entry.dataAddr var)
      paramVal
  /-- the value points below its cell -/
  below : Borrow.NoAlias.pointsBelow tail.st.cells.length paramVal = true
  /-- the words after the parameter's keep their slots -/
  slots :
    ∀ n,
      tail.slot + cls.wordCount ≤ n →
        n < tail.alloc.nextSlot → fstNext.frame.slots n = tail.fst.frame.slots n
  /-- word list is long enough for `cls` -/
  wcLe : cls.wordCount ≤ tail.words.length
  /-- allocator nextSlot did not shrink -/
  grows : tail.alloc.nextSlot ≤ nextAlloc.nextSlot
  /-- target cells shift by `preTargets` -/
  shift :
    ∀ spans,
      targetCells (ty :: tail.tys) (argVal :: tail.vals)
          ((paramView width tail.entry.mem cls ty argVal
                (tail.words.take cls.wordCount)).span.toList ++
            spans) =
        preTargets ++ targetCells tail.tys tail.vals spans

/-- Binding a parameter moves `ParamsAt` from `tail.cons b.ty b.cls b.argVal` to the advanced tail
cursor. -/
private theorem ParamsAt.next {width : Width} {tail : AbiFrameCursor width} (b : ParamBound tail)
    (at_ : ParamsAt (tail.cons b.ty b.cls b.argVal)) :
    ParamsAt
      (tail.advance b.cls.wordCount b.preTargets.length b.var b.paramVal b.nextAlloc
        b.fstNext) := by
  have inv := at_.inv
  obtain ⟨index, cls'⟩ := at_.classOk
  obtain ⟨_, _, pc⟩ := paramClasses_cons_view cls'
  obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
  have rep := at_.represents
  have targets := at_.targets
  have hBelow : tail.slot + tail.words.length ≤ tail.alloc.nextSlot := at_.below
  simp only [argsView, Bool.and_eq_true] at rep targets
  have down : Borrow.NoAlias.pointsDown (tail.st.push b.paramVal) = true :=
    pointsDown_iff.2 fun i w h => by
      have hdown := pointsDown_iff.1 inv.refsDown
      cases i with
      | zero =>
        simp only [State.push, List.getElem?_cons_zero, Option.some.injEq] at h
        rw [← h]
        exact b.below
      | succ
        i =>
        simp only [State.push, List.length_cons, List.getElem?_cons_succ, Nat.add_sub_cancel] at h ⊢
        rw [Nat.add_comm i 1, ← Nat.sub_sub]
        exact hdown i w h
  refine
    ⟨Inv.push (c :=
        ⟨tail.entry.run, tail.scope, { tail.alloc with nextSlot := tail.slot }, tail.st, b.fstNext⟩)
        (p := ⟨{ b.nextAlloc with nextSlot := tail.slot + b.cls.wordCount }, b.var, b.paramVal⟩)
        b.inv ⟨b.home, b.holds, down⟩,
      ⟨_, pc.tailOk⟩, rep.2, fun j h => ?_, fun w h => at_.small w (List.mem_of_mem_drop h), by
      have := b.grows
      have := b.wcLe
      simp only [List.length_drop]
      omega, fun k c h => ?_⟩
  · simp only [List.length_drop] at h ⊢
    have := b.wcLe
    have hHeld :
      ∀ (j : Nat) (hj : j < tail.words.length),
        tail.fst.frame.slots (tail.slot + j) = BitVec.ofNat width.bits tail.words[j] :=
      at_.held
    rw [Nat.add_assoc, b.slots _ (by omega) (by omega), hHeld _ (by omega), List.getElem_drop]
  · have whole :=
      targets (b.preTargets.length + k) c
        (by
          rw [b.shift, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact h)
    rw [AbiFrameCursor.advance, cellsOf_push, Nat.add_assoc,
      cellAt_cons _
        (by
          unfold cellAt at whole
          split at whole
          · omega
          · cases whole)]
    exact whole

/-! ## Unified frame-backed parameter binding -/

/-- Specification and proof obligations for binding a one- or two-word by-value parameter into a
fresh frame home via `ParamsAt.bindFrame`. This is a mix of data and proof-only evidence. -/
private structure FrameBind {width : Width} (tail : AbiFrameCursor width) where
  /-- head parameter type -/
  ty : Ty
  /-- head parameter ABI class -/
  cls : ParamClass
  /-- head argument value -/
  val : Val
  /-- frame byte offset allocated by `allocData` -/
  off : Nat
  /-- allocator after `allocData` -/
  allocDataOut : Alloc
  /-- allocator after byte stores -/
  nextAlloc : Alloc
  /-- byte store statement -/
  writeStmt : Flat.Stmt
  /-- encoded bytes of `val` -/
  bytes : List UInt8
  /-- type is passed by value -/
  byRef : ty.isByRef = false
  /-- type is not `Unit` -/
  notUnit : ty ≠ .unit
  /-- type holds no reference -/
  noRef : Ty.holdsRef ty = false
  /-- `bytes` encodes `val` -/
  enc : ty.encode width val = some bytes
  /-- `allocData` succeeds -/
  allocOk : allocData width ty tail.alloc = .ok (off, allocDataOut)
  /-- byte stores grow the allocator from `{ allocDataOut with nextSlot := + 1 }` to `nextAlloc` -/
  growsWrite : Alloc.Grows { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } nextAlloc
  /-- data block fits post-store allocation -/
  fits : nextAlloc.dataMax ≤ tail.entry.flatFn.dataBytes
  /-- word list is long enough -/
  wcLe : cls.wordCount ≤ tail.words.length
  /-- parameter slot lies below `tail.alloc.nextSlot` -/
  slotBelow : tail.slot < tail.alloc.nextSlot
  /-- byte store writes `bytes` into the frame home while touching only fresh slots -/
  write :
    ∀ fstQ,
      OnlyFresh tail.alloc tail.fst fstQ →
        StoreReady tail.entry.run tail.scope
          { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 } tail.st fstQ ty
          (.mem allocDataOut.nextSlot 0) →
        ∃ fst',
          Reaches tail.entry.flat writeStmt fstQ fst' ∧
            OnlyFresh { allocDataOut with nextSlot := allocDataOut.nextSlot + 1 }
              { fstQ with
                mem :=
                  fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots allocDataOut.nextSlot) 0)
                    bytes }
              fst'

/-- Allocates the frame home for a one- or two-word by-value parameter, runs its byte store,
and advances `ParamsAt` to the remaining parameters. -/
private theorem ParamsAt.bindFrame {width : Width} {tail : AbiFrameCursor width}
    (fb : FrameBind tail) (at_ : ParamsAt (tail.cons fb.ty fb.cls fb.val)) :
    ∃ fstNext,
      Reaches tail.entry.flat (seqs [.frameAddr fb.allocDataOut.nextSlot fb.off, fb.writeStmt])
          tail.fst fstNext ∧
        ParamsAt
          (tail.advance fb.cls.wordCount 0 ⟨fb.ty, .frame fb.off, false⟩ fb.val fb.nextAlloc
            fstNext) := by
  have invA : Inv tail.entry.run tail.scope tail.alloc tail.st tail.fst :=
    at_.inv.realloc
      (at_.inv.allocated.grow
        ⟨Nat.le_of_lt fb.slotBelow, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans fb.growsWrite.size fb.fits
  have hScopeW : tail.scope.width = width := at_.inv.scopeWidth
  obtain ⟨fstQ, reachQ, hHome⟩ :=
    letHome (c := ⟨tail.entry.run, tail.scope, tail.alloc, tail.st, tail.fst⟩) invA
      ⟨⟨fb.ty, .frame fb.off, false⟩, .frameAddr fb.allocDataOut.nextSlot fb.off,
        .mem fb.allocDataOut.nextSlot 0,
        { fb.allocDataOut with nextSlot := fb.allocDataOut.nextSlot + 1 }⟩
      (.frame fb.off fb.allocDataOut
        (fun _ _ h => by
          dsimp only at h
          have := fb.byRef
          rw [h] at this
          simp [Ty.isByRef] at this)
        fb.notUnit (by simpa [hScopeW] using fb.allocOk))
      fitsQ
  have gH := (hHome.home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have storeReady :
    StoreReady tail.entry.run tail.scope
      { fb.allocDataOut with nextSlot := fb.allocDataOut.nextSlot + 1 } tail.st fstQ fb.ty
      (.mem fb.allocDataOut.nextSlot 0) :=
    ⟨(hHome.fresh.inv invA).realloc (invA.allocated.grow gH), hHome.home.dest, fitsQ⟩
  obtain ⟨fst', reachW, freshW⟩ := fb.write fstQ hHome.fresh storeReady
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh storeReady
      ⟨fb.bytes, by simpa [Ty.encodeIn_eq width _ _ fb.noRef] using fb.enc, freshW⟩
  have fh := hHome.home.fresh fb.nextAlloc fb.growsWrite fb.fits
  refine ⟨fst', reachQ.seqs_cons reachW, ?_⟩
  exact
    ParamsAt.next
      { ty := fb.ty, cls := fb.cls, argVal := fb.val, paramVal := fb.val, nextAlloc := fb.nextAlloc,
        fstNext := fst', var := ⟨fb.ty, .frame fb.off, false⟩, preTargets := [],
        inv := invS.realloc at_.inv.allocated,
        home :=
          ⟨⟨by simp, fh.grows.top, fh.grows.size, fh.grows.fit, fh.grows.align, fh.grows.work⟩,
            fh.fits, by simp [varCell, Cell.slots], fh.bytes⟩,
        holds :=
          hHome.home.holds _ fst' fb.val
            (by simp [destReads, freshW.slots fb.allocDataOut.nextSlot (by simp)])
            (fun h => absurd h fb.notUnit) holdsS,
        below :=
          Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
            (Borrow.NoAlias.encode_refFree width _ _ _ fb.enc),
        slots := fun n _ hi => by
          rw [freshW.slots n (Nat.lt_of_lt_of_le hi gH.slots), hHome.fresh.slots n hi],
        wcLe := fb.wcLe, grows := Nat.le_trans gH.slots fb.growsWrite.slots,
        shift :=
          targetCells_plain fb.byRef fb.cls fb.val (tail.words.take fb.cls.wordCount) tail.tys
            tail.vals }
      at_

/-! ## Per-parameter entry steps -/

/-- Entry cells, lowered parameter descriptors, and post-entry allocator for `Entry.Ok.paramsInv`.
This is data. -/
public structure ParamsInvSpec where
  /-- entry cells allocated for the parameters and targets -/
  cells : EntryCells
  /-- lowered parameter binding descriptors -/
  params : Params
  /-- allocator state after `lowerParams` -/
  after : Alloc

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

/-- Bundled head parameter, tail `AbiFrameCursor`, and target `ParamsInvSpec` for one parameter
step of `ParamsAt.entry`. This is data. -/
private structure AbiHeadStep where
  /-- target machine width -/
  width : Width
  /-- tail cursor after this parameter -/
  tail : AbiFrameCursor width
  /-- head parameter type -/
  ty : Ty
  /-- head parameter ABI class -/
  cls : ParamClass
  /-- head argument value -/
  val : Val
  /-- target entry cells, lowered parameters, and post-entry allocator -/
  spec : ParamsInvSpec

/-- Proof obligations for one parameter step in `ParamsAt.step`. This is proof-only evidence. -/
private structure ParamStepOut (d : AbiHeadStep) (step : ParamStepData d.width) : Prop where
  /-- lowered `d.spec.params` splits into this parameter and `step.rest` -/
  paramsEq : d.spec.params = ⟨step.var :: step.rest.vars, .seq step.code step.rest.entry⟩
  /-- remaining parameters lower from `step.nextAlloc` -/
  restOk :
    lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes
        (d.tail.slot + d.cls.wordCount) d.tail.entry.fn.sig.params.length step.nextAlloc =
      .ok (step.rest, d.spec.after)
  /-- enough words remain for `d.cls` -/
  wcLe : d.cls.wordCount ≤ d.tail.words.length
  /-- bound variable has type `d.ty` -/
  varTy : step.var.ty = d.ty
  /-- bound variable is read-only -/
  varWritable : step.var.writable = false
  /-- entry code reaches `step.fstNext` -/
  reach : Reaches d.tail.entry.flat step.code d.tail.fst step.fstNext
  /-- remaining entry cells match `step.later` -/
  laterOk :
    entryCells d.tail.tys d.tail.vals (d.tail.nextLevel + step.preTargets.length) = some step.later
  /-- parameter values prepend `step.paramVal` -/
  paramsList : d.spec.cells.params = step.paramVal :: step.later.params
  /-- `ParamsAt` advances to the remaining parameters -/
  nextAt :
    ParamsAt
      (d.tail.advance d.cls.wordCount step.preTargets.length step.var step.paramVal step.nextAlloc
        step.fstNext)

/-- Common context for stepping one head parameter in `ParamsAt.step`. This is proof-only evidence. -/
private structure StepHeadCtx (d : AbiHeadStep) : Prop where
  /-- `ParamsAt` holds at `d.tail.cons d.ty d.cls d.val` -/
  at_ : ParamsAt (d.tail.cons d.ty d.cls d.val)
  /-- head class comes from `ParamClass.ofTy` -/
  classEq : ∃ index, ParamClass.ofTy d.width index d.ty = .ok d.cls
  /-- head parameter's `paramView` represents `d.val` -/
  here :
    (paramView d.width d.tail.entry.mem d.cls d.ty d.val
          (d.tail.words.take d.cls.wordCount)).represents =
      true
  /-- word list is long enough -/
  wcLe : d.cls.wordCount ≤ d.tail.words.length
  /-- current allocator fits in `dataBytes` -/
  fitsA : d.tail.alloc.dataMax ≤ d.tail.entry.flatFn.dataBytes
  /-- any post-parameter allocator fits in `dataBytes` -/
  fitsRest :
    ∀ {a1 : Alloc} {rest : Params},
      lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes
            (d.tail.slot + d.cls.wordCount) d.tail.entry.fn.sig.params.length a1 =
          .ok (rest, d.spec.after) →
        a1.dataMax ≤ d.tail.entry.flatFn.dataBytes
  /-- lowering of `d.ty :: d.tail.tys` succeeds -/
  lowered :
    lowerParams d.width d.tail.entry.fn.body (d.ty :: d.tail.tys) (d.cls :: d.tail.classes)
        d.tail.slot d.tail.entry.fn.sig.params.length d.tail.alloc =
      .ok (d.spec.params, d.spec.after)
  /-- `entryCells` succeeds -/
  entry :
    entryCells (d.ty :: d.tail.tys) (d.val :: d.tail.vals) d.tail.nextLevel = some d.spec.cells

/-- Unpacks a `pure x >>= f` step in the lowering monad `M`. -/
private theorem bind_pure_ok {α β : Type} {x : α} {f : α → M β} {a after : Alloc} {out : β}
    (h : (pure x >>= f) a = .ok (out, after)) : f x a = .ok (out, after) := by
  obtain ⟨_, _, hBind⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hBind.1
  exact hBind.2

/-- A parameter kept in its own `wordCount` slots from `d.tail.slot` has a fresh home and allocates
nothing. -/
private theorem StepHeadCtx.freshHomeSlots {d : AbiHeadStep} (ctx : StepHeadCtx d) {wordCount : Nat}
    {var : Var}
    (slots :
      ∀ n ∈ (varCell d.width d.tail.entry.run.dataAddr var).slots,
        d.tail.slot ≤ n ∧ n < d.tail.slot + wordCount)
    (notFrame : ∀ off, var.home ≠ .frame off) :
    FreshHome d.tail.entry.run { d.tail.alloc with nextSlot := d.tail.slot }
      { d.tail.alloc with nextSlot := d.tail.slot + wordCount } var :=
  ⟨⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩, ctx.fitsA, slots,
    fun off h => absurd h (notFrame off)⟩

/-- Reading the `k`-th incoming argument slot after `OnlyFresh` yields the `k`-th argument word. -/
private theorem StepHeadCtx.slot_toNat_fresh {d : AbiHeadStep} (ctx : StepHeadCtx d)
    {fstQ : Flat.State d.width.bits} {k : Nat} (freshQ : OnlyFresh d.tail.alloc d.tail.fst fstQ)
    (hk : k < d.tail.words.length) :
    (fstQ.frame.slots (d.tail.slot + k)).toNat = d.tail.words[k] := by
  have hBelow : d.tail.slot + d.tail.words.length ≤ d.tail.alloc.nextSlot := ctx.at_.below
  rw [freshQ.slots (d.tail.slot + k) (by omega), ctx.at_.held k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ctx.at_.small d.tail.words[k] (List.getElem_mem hk))]

/-- A unit parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_unit {d : AbiHeadStep} (ctx : StepHeadCtx d) (hCls : d.cls = .none)
    (hTy : d.ty = .unit) : ∃ step, ParamStepOut d step := by
  have hLow := ctx.lowered
  rw [hTy, hCls] at hLow
  simp only [lowerParams] at hLow
  obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 (bind_pure_ok hLow)
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [entryCells_plain (ty := d.ty) (by simp [hTy, Ty.isByRef]),
      Option.map_eq_some_iff] using ctx.entry
  have hValUnit : d.val = .unit := by
    have here := ctx.here
    rw [hTy, hCls] at here
    simpa [ParamClass.wordCount, paramView] using here
  have hNext :=
    ParamsAt.next (tail := d.tail)
      { ty := d.ty, cls := d.cls, argVal := d.val, paramVal := .unit, nextAlloc := d.tail.alloc,
        fstNext := d.tail.fst, var := ⟨.unit, .none, false⟩, preTargets := [], inv := ctx.at_.inv,
        home := ctx.freshHomeSlots (by simp [varCell, Cell.slots]) (by simp),
        holds := by simp [varCell, Holds], below := rfl, slots := fun _ _ _ => rfl,
        wcLe := by simp [hCls, ParamClass.wordCount], grows := Nat.le_refl _,
        shift := by
          simpa [hTy, hCls, hValUnit, ParamClass.wordCount] using
            targetCells_plain rfl .none .unit [] d.tail.tys d.tail.vals }
      ctx.at_
  exact
    ⟨⟨⟨.unit, .none, false⟩, .skip, rest, d.tail.alloc, d.tail.fst, .unit, [], later⟩, hPar.symm, by
      simpa [hCls, ParamClass.wordCount] using hBind.1, ctx.wcLe, hTy.symm, rfl,
      Reaches.skip d.tail.fst, laterOk, by simp [← hEnEq, hValUnit], hNext⟩

/-- A memory destination that is `StoreReady` fits in the address space and is writable even for
zero-sized types. -/
private theorem storeReady_mem_room {width : Width} {c : InvStateCtx width} {ty : Ty} {t : Nat}
    (ready : StoreReady c.run c.scope c.alloc c.state c.flatState ty (.mem t 0)) :
    (c.flatState.frame.slots t).toNat + ty.size width ≤ 2 ^ width.bits ∧
      c.flatState.mem.writable (c.flatState.frame.slots t).toNat (ty.size width) = true := by
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · have := (c.flatState.frame.slots t).isLt
    exact ⟨by omega, by simp [zero, Memory.writable]⟩
  · simpa using DestOk.room ready pos

/-- Decodes a single-word parameter's encoded bytes from its `paramView`. -/
private theorem paramView_word_decode {width : Width} {mem : Memory} {ty : Ty} {val : Val}
    {wordVal : Nat}
    (here : (paramView width mem (.word (ty.size width)) ty val [wordVal]).represents = true) :
    ∃ bytes,
      ty.encode width val = some bytes ∧
        wordVal % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes := by
  simp only [paramView] at here
  split at here <;> try cases here
  exact ⟨_, ‹_›, by simpa [← (Layout.roundTrip width _ _ _ ‹_›).1] using here⟩

/-- Replacing a word by its byte encoding when their low `bytes.length` bytes agree. -/
private theorem natBytes_of_word_mod {wordVal : Nat} {bytes : List UInt8}
    (rep : wordVal % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes) :
    Memory.natBytes wordVal bytes.length = bytes := by
  rw [← natBytes_bytesToNat (Memory.natBytes wordVal bytes.length), Layout.bytesToNat_natBytes,
    Memory.natBytes_length,
    show (256 : Nat) ^ bytes.length = 2 ^ (8 * bytes.length) by rw [Nat.pow_mul], rep,
    natBytes_bytesToNat]

/-- Executes a single-word frame-stored parameter step using `ParamsAt.bindFrame`. -/
private theorem ParamsAt.step_word_frame {d : AbiHeadStep} {size : Nat} (ctx : StepHeadCtx d)
    (cw : ParamClassWord d.width d.ty d.cls size)
    (hLow :
      (do
            let off ← allocData d.width d.ty
            let t ← freshSlot
            let store ← wordToBytes d.width.bytes size (.slot d.tail.slot) t 0
            let rest ←
              lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes (d.tail.slot + 1)
                  d.tail.entry.fn.sig.params.length
            pure
                ⟨⟨d.ty, .frame off, false⟩ :: rest.vars,
                  .seq (seqs [.frameAddr t off, store]) rest.entry⟩ :
            M Params)
          d.tail.alloc =
        .ok (d.spec.params, d.spec.after)) :
    ∃ step, ParamStepOut d step := by
  obtain ⟨off, a1, h1⟩ := M.bind_ok.1 hLow
  obtain ⟨_, a2, h2⟩ := M.bind_ok.1 h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨store, a3, h3⟩ := M.bind_ok.1 h2.2
  obtain ⟨rest, _, h4⟩ := M.bind_ok.1 h3.2
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 h4.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [entryCells_plain cw.byVal, Option.map_eq_some_iff] using ctx.entry
  match hw : d.tail.words with
  | [] => exact absurd ctx.wcLe (by simp [hw, cw.clsEq, ParamClass.wordCount])
  |
  wordVal ::
      ws =>
    obtain ⟨bytes, enc, rep⟩ :=
      paramView_word_decode
        (by simpa [cw.clsEq, ← cw.sizeEq, hw, ParamClass.wordCount] using ctx.here)
    have hBelow := ctx.at_.below
    simp [hw] at hBelow
    obtain ⟨fstNext, reach, nextAt⟩ :=
      ParamsAt.bindFrame
        ⟨d.ty, d.cls, d.val, off, a1, a3, store, bytes, cw.byVal, fun (hUnit : d.ty = .unit) => by
          obtain ⟨_, hc⟩ := ctx.classEq
          simp [hUnit, cw.clsEq, ParamClass.ofTy] at hc, cw.noRef, enc, h1.1,
          grows_wordToBytes d.width.bytes (d.ty.size d.width) (.slot d.tail.slot) a1.nextSlot 0 _
            store a3 (by simpa [cw.sizeEq] using h3.1),
          ctx.fitsRest (by simpa [cw.clsEq, ParamClass.wordCount] using h4.1), ctx.wcLe, by omega,
          fun fstQ freshQ storeReady => by
          obtain ⟨hFits, hWr⟩ :=
            storeReady_mem_room (c :=
              ⟨d.tail.entry.run, d.tail.scope, { a1 with nextSlot := a1.nextSlot + 1 }, d.tail.st,
                fstQ⟩)
              storeReady
          obtain ⟨fst', reachW, freshW⟩ :=
            wordToBytes_reaches
              ⟨d.tail.entry.flat, { a1 with nextSlot := a1.nextSlot + 1 }, a3, d.ty.size d.width,
                a1.nextSlot, 0, .slot d.tail.slot, store, fstQ⟩
              (by simpa [cw.sizeEq, width_bytes_eq d.width] using h3.1)
              { bits := d.width.valid
                small := by simpa [cw.sizeEq, width_bytes_eq d.width] using cw.small
                dstBelow := by simp
                wordBelow := fun _ h => by
                  cases h
                  have := (grows_allocData d.width d.ty d.tail.alloc off a1 h1.1).slots
                  exact Nat.lt_succ_of_le (by omega)
                fits := hFits, writable := hWr }
          rw [show ((Flat.Operand.slot d.tail.slot).eval fstQ.frame).toNat = wordVal by
              simpa [hw] using ctx.slot_toNat_fresh freshQ (k := 0) (by simp [hw]),
            ← (Layout.roundTrip d.width _ _ _ enc).1, natBytes_of_word_mod rep] at freshW
          exact ⟨fst', reachW, by simpa [effectiveAddr] using freshW⟩⟩
        ctx.at_
    exact
      ⟨⟨⟨d.ty, .frame off, false⟩, seqs [.frameAddr a1.nextSlot off, store], rest, a3, fstNext,
          d.val, [], later⟩,
        hPar.symm, by simpa [cw.clsEq, ParamClass.wordCount] using h4.1, ctx.wcLe, rfl, rfl, reach,
        laterOk, by simp [← hEnEq], nextAt⟩

/-- Executes a narrow scalar slot-stored parameter step using `canonOf`. -/
private theorem ParamsAt.step_word_slot {d : AbiHeadStep} {s : Scalar} (ctx : StepHeadCtx d)
    (cw : ParamClassWord d.width d.ty d.cls (s.bytes d.width)) (hTy : d.ty = .scalar s)
    (hLow :
      (do
            let rest ←
              lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes (d.tail.slot + 1)
                  d.tail.entry.fn.sig.params.length
            pure
                ⟨⟨.scalar s, .slot d.tail.slot, false⟩ :: rest.vars,
                  .seq (canonOf d.width s d.tail.slot) rest.entry⟩ :
            M Params)
          d.tail.alloc =
        .ok (d.spec.params, d.spec.after)) :
    ∃ step, ParamStepOut d step := by
  obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 hLow
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [entryCells_plain cw.byVal, Option.map_eq_some_iff] using ctx.entry
  have hle : s.bytes d.width ≤ d.width.bytes := cw.small
  match hw : d.tail.words with
  | [] =>
    have := ctx.wcLe
    simp [hw, cw.clsEq, ParamClass.wordCount] at this
  | w :: ws =>
    have here := ctx.here
    rw [cw.clsEq, hTy, hw] at here
    simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
    cases hVal : d.val <;> rw [hVal] at here <;> simp [Ty.encode] at here
    rename_i s' n
    by_cases hCond : s = s' ∧ n < s.size d.width
    · obtain ⟨rfl, lt⟩ := hCond
      simp only [lt, and_self, ↓reduceIte, beq_iff_eq] at here
      have rep : w % 2 ^ (8 * s.bytes d.width) = n := by
        simpa [Layout.bytesToNat_natBytes,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Layout.scalar_size_le d.width s))] using here
      have hnot : Ty.isWide d.width (.scalar s) = false := by simpa [Ty.isWide] using hle
      have slotWord : d.tail.fst.frame.slots d.tail.slot = BitVec.ofNat d.width.bits w := by
        simpa [hw] using ctx.at_.held 0 (by simp [hw])
      let fstC : Flat.State d.width.bits :=
        { d.tail.fst with
          frame := d.tail.fst.frame.set d.tail.slot (BitVec.ofNat d.width.bits (s.word d.width n)) }
      have hNext :=
        ParamsAt.next (tail := d.tail)
          { ty := d.ty, cls := d.cls, argVal := d.val, paramVal := .scalar s n,
            nextAlloc := d.tail.alloc, fstNext := fstC,
            var := ⟨.scalar s, .slot d.tail.slot, false⟩, preTargets := [],
            inv := (OnlyFresh.set (by simp) _).inv ctx.at_.inv,
            home :=
              ctx.freshHomeSlots
                (by simp [cw.clsEq, varCell, hnot, Cell.slots, ParamClass.wordCount]) (by simp),
            holds := by simp [fstC, varCell, hnot, Holds, Ty.admits, wordOf, hle, lt], below := rfl,
            slots := fun m lo _ => by
              simp [fstC, cw.clsEq, ParamClass.wordCount] at lo ⊢
              omega,
            wcLe := ctx.wcLe, grows := Nat.le_refl _,
            shift := by
              simpa [hTy, cw.clsEq, hVal, ParamClass.wordCount] using
                targetCells_plain (ty := .scalar s) rfl (.word (s.bytes d.width)) (.scalar s n)
                  (d.tail.words.take 1) d.tail.tys d.tail.vals }
          ctx.at_
      exact
        ⟨⟨⟨.scalar s, .slot d.tail.slot, false⟩, canonOf d.width s d.tail.slot, rest, d.tail.alloc,
            fstC, .scalar s n, [], later⟩,
          hPar.symm, by simpa [cw.clsEq, ParamClass.wordCount] using hBind.1, ctx.wcLe, hTy.symm,
          rfl,
          ⟨2,
            exec_canonOf_word ⟨_, 0, d.tail.fst⟩ s d.tail.slot (n := n)
              (by
                rw [slotWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ctx.at_.small w (by simp [hw])),
                  rep])⟩,
          laterOk, by simp [← hEnEq, hVal], hNext⟩
    · simp [hCond] at here

/-- A single-word by-value parameter (narrow scalar or small aggregate) advances `ParamsAt`. -/
private theorem ParamsAt.step_word {d : AbiHeadStep} {size : Nat} (ctx : StepHeadCtx d)
    (cw : ParamClassWord d.width d.ty d.cls size) : ∃ step, ParamStepOut d step := by
  have hLow := ctx.lowered
  rw [cw.clsEq] at hLow
  cases hTy : d.ty with
  | scalar s =>
    rw [hTy] at hLow
    simp only [lowerParams] at hLow
    split at hLow
    · exact ParamsAt.step_word_frame ctx cw (by simpa [hTy, ParamClass.wordCount] using hLow)
    · have hSize : size = s.bytes d.width := by simpa [hTy, Ty.size, Ty.shape] using cw.sizeEq.symm
      subst hSize
      exact ParamsAt.step_word_slot ctx cw hTy (bind_pure_ok hLow)
  | unit =>
    obtain ⟨_, hc⟩ := ctx.classEq
    simp [hTy, cw.clsEq, ParamClass.ofTy] at hc
  | ref _ _
  | slice _ _ =>
    have := cw.byVal
    simp [hTy, Ty.isByRef] at this
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    rw [hTy] at hLow
    simp only [lowerParams] at hLow
    exact ParamsAt.step_word_frame ctx cw (by simpa [hTy, ParamClass.wordCount] using hLow)

/-- Decoded 64-bit scalar value from two 32-bit argument words. This is proof-only evidence. -/
private structure WideParamVal (s : Scalar) (v : Val) (wLo wHi n : Nat) : Prop where
  /-- value is `.scalar s n` -/
  valEq : v = .scalar s n
  /-- value fits in 64 bits -/
  inRange : n < 2 ^ 64
  /-- scalar byte width is 8 -/
  sBytes : s.bytes .w32 = 8
  /-- scalar encodes to `Memory.natBytes n 8` -/
  enc : (Ty.scalar s).encode .w32 v = some (Memory.natBytes n 8)
  /-- low 32-bit word matches `n % 2 ^ 32` -/
  loEq : wLo % 2 ^ 32 = n % 2 ^ 32
  /-- high 32-bit word matches `n / 2 ^ 32` -/
  hiEq : wHi % 2 ^ 32 = n / 2 ^ 32

/-- Decodes a 64-bit scalar from a valid `.wide` `paramView` on 32-bit targets. -/
private theorem paramView_wide {mem : Memory} {s : Scalar} {val : Val} {wLo wHi : Nat}
    (hs64 : s = .u64 ∨ s = .i64)
    (h : (paramView .w32 mem .wide (.scalar s) val [wLo, wHi]).represents = true) :
    ∃ n, WideParamVal s val wLo wHi n := by
  simp only [paramView] at h
  cases hVal : val <;> rw [hVal] at h <;> simp [Ty.encode] at h
  rename_i s' n
  by_cases ok : s = s' ∧ n < s.size .w32
  · obtain ⟨rfl, lt⟩ := ok
    have nLt : n < 2 ^ 64 := by rcases hs64 with rfl | rfl <;> exact lt
    have sBytes : s.bytes .w32 = 8 := by rcases hs64 with rfl | rfl <;> rfl
    simp only [lt, and_self, ↓reduceIte, sBytes] at h
    rw [natBytes_split64 n] at h
    simp only [List.take_left', List.drop_left', Memory.natBytes_length, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, show Width.w32.bytes = 4 from rfl, Bool.and_eq_true,
      beq_iff_eq] at h
    exact
      ⟨n, rfl, nLt, sBytes, by simp [Ty.encode, lt, sBytes], by simpa [Nat.mod_mod] using h.1, by
        simpa [Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using h.2⟩
  · simp [ok] at h

/-- Shows a parameter slot after `OnlyFresh` equals any target congruent modulo
`2 ^ d.width.bits`. -/
private theorem StepHeadCtx.slot_toNat_mod {d : AbiHeadStep} (ctx : StepHeadCtx d)
    {fstQ : Flat.State d.width.bits} {k target : Nat}
    (freshQ : OnlyFresh d.tail.alloc d.tail.fst fstQ)
    (hMatch : d.tail.words[k]?.map (· % 2 ^ d.width.bits) = some target) :
    (fstQ.frame.slots (d.tail.slot + k)).toNat = target := by
  cases hAt : d.tail.words[k]? with
  | none => simp [hAt] at hMatch
  | some
    w =>
    have hk : k < d.tail.words.length := by
      cases Nat.lt_or_ge k d.tail.words.length with
      | inl h => exact h
      | inr h => simp [List.getElem?_eq_none h] at hAt
    have hEq : d.tail.words[k] = w := by simpa [List.getElem?_eq_getElem hk] using hAt
    have hS := ctx.slot_toNat_fresh freshQ hk
    have hMem : w ∈ d.tail.words := by
      rw [← hEq]
      exact List.getElem_mem hk
    have hLt : w < 2 ^ d.width.bits := ctx.at_.small w hMem
    simp only [hAt, Option.map_some, Option.some.injEq] at hMatch
    rw [hS, hEq, ← hMatch, Nat.mod_eq_of_lt hLt]

/-- Executes a wide 64-bit scalar frame-stored parameter step via `ParamsAt.bindFrame` and
`wordToBytes_write_two`. -/
private theorem ParamsAt.step_wide_frame {d : AbiHeadStep} {s : Scalar} (ctx : StepHeadCtx d)
    (hCls : d.cls = .wide) (cw : ParamClassWide d.width d.ty s)
    (hLow :
      (do
            let off ← allocData d.width d.ty
            let t ← freshSlot
            let s1 ← wordToBytes d.width.bytes d.width.bytes (.slot d.tail.slot) t 0
            let s2 ←
              wordToBytes d.width.bytes d.width.bytes (.slot (d.tail.slot + 1)) t d.width.bytes
            let rest ←
              lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes (d.tail.slot + 2)
                  d.tail.entry.fn.sig.params.length
            pure
                ⟨⟨d.ty, .frame off, false⟩ :: rest.vars,
                  .seq (seqs [.frameAddr t off, s1, s2]) rest.entry⟩ :
            M Params)
          d.tail.alloc =
        .ok (d.spec.params, d.spec.after)) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width tail ty cls val spec =>
    dsimp only at ctx hCls cw hLow ⊢
    obtain ⟨hw32, hs64⟩ := abi_width_w32_of_wide cw.wide
    subst hw32
    obtain ⟨off, a1, h1⟩ := M.bind_ok.1 hLow
    obtain ⟨_, a2, h2⟩ := M.bind_ok.1 h1.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
    obtain ⟨s1, a3, h3⟩ := M.bind_ok.1 h2.2
    obtain ⟨s2, a4, h4⟩ := M.bind_ok.1 h3.2
    obtain ⟨rest, _, h5⟩ := M.bind_ok.1 h4.2
    obtain ⟨hPar, rfl⟩ := M.pure_ok.1 h5.2
    obtain ⟨later, laterOk, hEnEq⟩ := by
      simpa only [entryCells_plain cw.byVal, Option.map_eq_some_iff] using ctx.entry
    match hw : tail.words with
    | [] | [_] => exact absurd ctx.wcLe (by simp [hw, hCls, ParamClass.wordCount])
    |
    wLo ::
        wHi ::
        ws =>
      obtain ⟨n, wv⟩ :=
        paramView_wide hs64 (by simpa [hCls, cw.tyEq, hw, ParamClass.wordCount] using ctx.here)
      have hBelow := ctx.at_.below
      simp [hw] at hBelow
      have hB4 : Width.w32.bytes = 4 := rfl
      obtain ⟨fstNext, reach, nextAt⟩ :=
        ParamsAt.bindFrame
          ⟨ty, cls, val, off, a1, a4, .seq s1 s2, Memory.natBytes n 8, cw.byVal, by simp [cw.tyEq],
            by simp [cw.tyEq, Lower.Ty.holdsRef], by simpa [cw.tyEq] using wv.enc, h1.1,
            (grows_wordToBytes 4 4 (.slot tail.slot) a1.nextSlot 0 _ s1 a3 h3.1).trans
              (grows_wordToBytes 4 4 (.slot (tail.slot + 1)) a1.nextSlot 4 a3 s2 a4 h4.1),
            ctx.fitsRest (by simpa [hCls, ParamClass.wordCount] using h5.1), ctx.wcLe, by omega,
            fun fstQ freshQ storeReady => by
            have hRoom := DestOk.room storeReady (by simp [cw.tyEq, Ty.size, Ty.shape, wv.sBytes])
            simp only [cw.tyEq, Ty.size, Ty.shape, wv.sBytes, Nat.add_zero] at hRoom
            have hG0s := (grows_allocData .w32 ty tail.alloc off a1 h1.1).slots
            obtain ⟨fst2, reach12, fresh12⟩ :=
              wordToBytes_write_two
                ⟨tail.entry.flat, fstQ, { a1 with nextSlot := a1.nextSlot + 1 }, a3, a4,
                  a1.nextSlot, 0, tail.slot, tail.slot + 1, 4, s1, s2⟩
                ⟨Nat.le_refl _, h3.1, by simpa [hB4] using h4.1, Nat.lt_succ_self _,
                  show tail.slot < a1.nextSlot + 1 by omega,
                  show tail.slot + 1 < a1.nextSlot + 1 by omega, by simpa [hB4] using hRoom.1,
                  hRoom.2⟩
            dsimp only at fresh12
            rw [show (fstQ.frame.slots tail.slot).toNat = n % 2 ^ 32 by
                simpa using
                  ctx.slot_toNat_mod freshQ (k := 0) (by simpa [hw, Width.w32] using wv.loEq),
              ctx.slot_toNat_mod freshQ (k := 1) (by simpa [hw, Width.w32] using wv.hiEq), hB4, ←
              natBytes_split64 n] at fresh12
            exact ⟨fst2, reach12, by simpa [effectiveAddr] using fresh12⟩⟩
          ctx.at_
      exact
        ⟨⟨⟨ty, .frame off, false⟩, seqs [.frameAddr a1.nextSlot off, s1, s2], rest, a4, fstNext,
            val, [], later⟩,
          hPar.symm, by simpa [hCls, ParamClass.wordCount] using h5.1, ctx.wcLe, rfl, rfl, reach,
          laterOk, by rw [← hEnEq], nextAt⟩

/-- A wide 64-bit scalar parameter on 32-bit targets advances `ParamsAt`. -/
private theorem ParamsAt.step_wide {d : AbiHeadStep} {s : Scalar} (ctx : StepHeadCtx d)
    (hCls : d.cls = .wide) (cw : ParamClassWide d.width d.ty s) : ∃ step, ParamStepOut d step := by
  have hLow := ctx.lowered
  rw [hCls] at hLow
  simp only [lowerParams] at hLow
  split at hLow
  · exact ParamsAt.step_wide_frame ctx hCls cw (by simpa [ParamClass.wordCount] using hLow)
  · obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 (bind_pure_ok hLow)
    obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
    obtain ⟨later, laterOk, hEnEq⟩ := by
      simpa only [entryCells_plain cw.byVal, Option.map_eq_some_iff] using ctx.entry
    obtain ⟨hw32, hs64⟩ := abi_width_w32_of_wide cw.wide
    match hw : d.tail.words with
    | [] | [_] =>
      have := ctx.wcLe
      simp [hw, hCls, ParamClass.wordCount] at this
    |
    wLo ::
        wHi ::
        ws =>
      have slotLo : d.tail.fst.frame.slots d.tail.slot = BitVec.ofNat d.width.bits wLo := by
        simpa [hw] using ctx.at_.held 0 (by simp [hw])
      have slotHi : d.tail.fst.frame.slots (d.tail.slot + 1) = BitVec.ofNat d.width.bits wHi := by
        simpa [hw] using ctx.at_.held 1 (by simp [hw])
      obtain ⟨n, wv⟩ :=
        paramView_wide hs64
          (by simpa [hw32, cw.tyEq, hCls, hw, ParamClass.wordCount] using ctx.here)
      have wLo32 : wLo < 2 ^ 32 := by simpa [hw32, Width.w32] using ctx.at_.small wLo (by simp [hw])
      have wHi32 : wHi < 2 ^ 32 := by simpa [hw32, Width.w32] using ctx.at_.small wHi (by simp [hw])
      rw [show wLo = n % 2 ^ 32 by simpa [Nat.mod_eq_of_lt wLo32] using wv.loEq] at slotLo
      rw [show wHi = n / 2 ^ 32 by simpa [Nat.mod_eq_of_lt wHi32] using wv.hiEq] at slotHi
      have hNext :=
        ParamsAt.next (tail := d.tail)
          { ty := d.ty, cls := d.cls, argVal := d.val, paramVal := .scalar s n,
            nextAlloc := d.tail.alloc, fstNext := d.tail.fst,
            var := ⟨.scalar s, .slot d.tail.slot, false⟩, preTargets := [], inv := ctx.at_.inv,
            home :=
              ctx.freshHomeSlots
                (by
                  rcases hs64 with rfl | rfl <;>
                    simp [hw32, hCls, varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32,
                      Cell.slots, ParamClass.wordCount])
                (by simp),
            holds := by
              rcases hs64 with rfl | rfl <;>
                simpa [hw32, varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Holds,
                  Ty.admits, Scalar.size, wv.inRange] using ⟨slotLo, slotHi⟩,
            below := rfl, slots := fun _ _ _ => rfl, wcLe := ctx.wcLe, grows := Nat.le_refl _,
            shift := by
              simpa [cw.tyEq, hCls, ParamClass.wordCount] using
                targetCells_plain (ty := .scalar s) rfl .wide d.val (d.tail.words.take 2) d.tail.tys
                  d.tail.vals }
          ctx.at_
      exact
        ⟨⟨⟨d.ty, .slot d.tail.slot, false⟩, .skip, rest, d.tail.alloc, d.tail.fst, .scalar s n, [],
            later⟩,
          hPar.symm, by simpa [hCls, ParamClass.wordCount] using hBind.1, ctx.wcLe, rfl, rfl,
          Reaches.skip d.tail.fst, laterOk, by simp [← hEnEq, wv.valEq], by
          simpa [cw.tyEq] using hNext⟩

/-- A reference parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_ref {d : AbiHeadStep} {ex : Bool} {target : Ty} (ctx : StepHeadCtx d)
    (cr : ParamClassRef d.ty d.cls ex target) : ∃ step, ParamStepOut d step := by
  have hLow := ctx.lowered
  rw [cr.tyEq, cr.clsEq] at hLow
  simp only [lowerParams] at hLow
  obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 (bind_pure_ok hLow)
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [cr.tyEq, entryCells, Option.map_eq_some_iff] using ctx.entry
  cases hw : d.tail.words with
  | nil =>
    have := ctx.wcLe
    simp [hw, cr.clsEq, ParamClass.wordCount] at this
  | cons addr ws =>
    have here := ctx.here
    rw [cr.tyEq, cr.clsEq, hw] at here
    obtain ⟨bytes, henc⟩ : ∃ bytes, target.encode d.width d.val = some bytes := by
      simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
      split at here <;> try cases here
      exact ⟨_, ‹_›⟩
    have cellLookup :
      cellAt (cellsOf d.tail.entry.run d.tail.scope) d.tail.nextLevel =
        some ⟨target, .mem addr, ex⟩ := by
      have hT := ctx.at_.targets 0 ⟨target, .mem addr, ex⟩
      simpa [cr.tyEq, cr.clsEq, hw, argsView, paramView, henc, targetCells,
        ParamClass.wordCount] using hT
    have hHome :
      homeIn d.tail.entry.run d.tail.scope ⟨d.tail.nextLevel, []⟩ = some ⟨addr, target, ex⟩ := by
      simp [homeIn, pathHome, cellLookup, selAddr]
    have hLt : d.tail.nextLevel < d.tail.st.cells.length := by
      rw [ctx.at_.inv.cells.1]
      exact (cellAt_index cellLookup).1
    have slotWord : d.tail.fst.frame.slots d.tail.slot = BitVec.ofNat d.width.bits addr := by
      simpa [hw] using ctx.at_.held 0 (by simp [hw])
    have hNext :=
      ParamsAt.next (tail := d.tail)
        { ty := d.ty, cls := d.cls, argVal := d.val, paramVal := .ref ⟨d.tail.nextLevel, []⟩,
          nextAlloc := d.tail.alloc, fstNext := d.tail.fst,
          var := ⟨.ref ex target, .slot d.tail.slot, false⟩,
          preTargets := [⟨target, .mem addr, ex⟩], inv := ctx.at_.inv,
          home :=
            ctx.freshHomeSlots
              (by simp [cr.clsEq, varCell, Ty.isWide, Cell.slots, ParamClass.wordCount]) (by simp),
          holds := by
            simpa [varCell, Ty.isWide, Holds, Ty.admits, wordOf, refAddr, hHome] using slotWord,
          below := by simpa [Borrow.NoAlias.pointsBelow] using hLt, slots := fun _ _ _ => rfl,
          wcLe := ctx.wcLe, grows := Nat.le_refl _,
          shift := fun spans => by
            simp [cr.tyEq, cr.clsEq, hw, paramView, henc, targetCells, ParamClass.wordCount] }
        ctx.at_
    exact
      ⟨⟨⟨.ref ex target, .slot d.tail.slot, false⟩, .skip, rest, d.tail.alloc, d.tail.fst,
          .ref ⟨d.tail.nextLevel, []⟩, [⟨target, .mem addr, ex⟩], later⟩,
        hPar.symm, by simpa [cr.clsEq, ParamClass.wordCount] using hBind.1, ctx.wcLe, cr.tyEq.symm,
        rfl, Reaches.skip d.tail.fst, laterOk, by rw [← hEnEq], hNext⟩

/-- Decodes a slice parameter's encoding and length equality from its `paramView`. -/
private theorem paramView_slice_decode {d : AbiHeadStep} {ex : Bool} {elem : Ty} {elems : List Val}
    {addr len : Nat}
    (here :
      (paramView d.width d.tail.entry.mem .slice (.slice ex elem) (.agg elems)
            [addr, len]).represents =
        true) :
    len = elems.length ∧
      ∃ bytes, (Ty.arr elem elems.length).encode d.width (.agg elems) = some bytes := by
  simp only [paramView] at here
  split at here <;> try cases here
  rename_i bytes henc
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  exact ⟨here.1.1, bytes, henc⟩

/-- A slice parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_slice {d : AbiHeadStep} {ex : Bool} {elem : Ty} (ctx : StepHeadCtx d)
    (cs : ParamClassSlice d.ty d.cls ex elem) : ∃ step, ParamStepOut d step := by
  have hLow := ctx.lowered
  rw [cs.tyEq, cs.clsEq] at hLow
  simp only [lowerParams] at hLow
  obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 (bind_pure_ok hLow)
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
  cases hVal : d.val with
  | agg
    elems =>
    obtain ⟨later, laterOk, hEnEq⟩ := by
      simpa only [cs.tyEq, hVal, entryCells, Option.map_eq_some_iff] using ctx.entry
    match hw : d.tail.words with
    | [] | [_] => exact absurd ctx.wcLe (by simp [hw, cs.clsEq, ParamClass.wordCount])
    |
    addr ::
        len ::
        ws =>
      obtain ⟨rfl, bytes, henc⟩ :=
        paramView_slice_decode (d := d)
          (by simpa [cs.tyEq, cs.clsEq, hVal, hw, ParamClass.wordCount] using ctx.here)
      have cellLookup :
        cellAt (cellsOf d.tail.entry.run d.tail.scope) d.tail.nextLevel =
          some ⟨.arr elem elems.length, .mem addr, ex⟩ := by
        simpa [cs.tyEq, cs.clsEq, hVal, hw, argsView, paramView, henc, targetCells,
          ParamClass.wordCount] using ctx.at_.targets 0 ⟨.arr elem elems.length, .mem addr, ex⟩
      have hNext :=
        ParamsAt.next (tail := d.tail)
          { ty := d.ty, cls := d.cls, argVal := d.val,
            paramVal := .slice ⟨d.tail.nextLevel, []⟩ 0 elems.length, nextAlloc := d.tail.alloc,
            fstNext := d.tail.fst, var := ⟨.slice ex elem, .slot d.tail.slot, false⟩,
            preTargets := [⟨.arr elem elems.length, .mem addr, ex⟩], inv := ctx.at_.inv,
            home :=
              ctx.freshHomeSlots
                (by simp [cs.clsEq, varCell, Ty.isWide, Cell.slots, ParamClass.wordCount])
                (by simp),
            holds := by
              simpa [varCell, Ty.isWide, Holds, SliceHolds, homeIn, pathHome, cellLookup,
                selAddr] using
                ⟨ctx.at_.small elems.length (by simp [hw]), by
                  simpa [hw] using ctx.at_.held 0 (by simp [hw]), by
                  simpa [hw] using ctx.at_.held 1 (by simp [hw])⟩,
            below := by
              simpa [Borrow.NoAlias.pointsBelow, ctx.at_.inv.cells.1] using
                (cellAt_index cellLookup).1,
            slots := fun _ _ _ => rfl, wcLe := ctx.wcLe, grows := Nat.le_refl _,
            shift := fun spans => by
              simp [cs.tyEq, cs.clsEq, hVal, hw, paramView, henc, targetCells,
                ParamClass.wordCount] }
          ctx.at_
      exact
        ⟨⟨⟨.slice ex elem, .slot d.tail.slot, false⟩, .skip, rest, d.tail.alloc, d.tail.fst,
            .slice ⟨d.tail.nextLevel, []⟩ 0 elems.length, [⟨.arr elem elems.length, .mem addr, ex⟩],
            later⟩,
          hPar.symm, by simpa [cs.clsEq, ParamClass.wordCount] using hBind.1, ctx.wcLe,
          cs.tyEq.symm, rfl, Reaches.skip d.tail.fst, laterOk, by rw [← hEnEq], hNext⟩
  | _ =>
    have hEnt := ctx.entry
    simp [cs.tyEq, hVal, entryCells] at hEnt

/-- Preconditions for stepping or completing `ParamsAt` from cursor `cur` toward `spec`. This is
proof-only evidence. -/
private structure ParamsEntryIn {width : Width} (cur : AbiFrameCursor width)
    (spec : ParamsInvSpec) : Prop where
  /-- cursor invariant -/
  at_ : ParamsAt cur
  /-- `lowerParams` succeeded with `(spec.params, spec.after)` -/
  lowered :
    lowerParams width cur.entry.fn.body cur.tys cur.classes cur.slot cur.entry.fn.sig.params.length
        cur.alloc =
      .ok (spec.params, spec.after)
  /-- `entryCells` succeeded with `spec.cells` -/
  cellsOk : entryCells cur.tys cur.vals cur.nextLevel = some spec.cells
  /-- allocated data bytes fit within the function's data block -/
  fits : spec.after.dataMax ≤ cur.entry.flatFn.dataBytes

/-- The code of one parameter binds it, leaving `ParamsAt` for the parameters after it, whose
code is lowered from there. -/
private theorem ParamsAt.step {d : AbiHeadStep}
    (inp : ParamsEntryIn (d.tail.cons d.ty d.cls d.val) d.spec) : ∃ step, ParamStepOut d step := by
  obtain ⟨index, clsOk⟩ := inp.at_.classOk
  obtain ⟨_, _, pc⟩ := paramClasses_cons_view clsOk
  obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
  have here :
    (paramView d.width d.tail.entry.mem d.cls d.ty d.val
          (d.tail.words.take d.cls.wordCount)).represents =
      true := by
    have hRep := inp.at_.represents
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  have wcLe : d.cls.wordCount ≤ d.tail.words.length := by
    have hLen : (d.tail.words.take d.cls.wordCount).length = d.cls.wordCount := by
      have hv := here
      unfold paramView at hv
      split at hv <;>
        first
        | exact (congrArg List.length ‹_›).trans (by simp [‹d.cls = _›, ParamClass.wordCount])
        | cases hv
    simp only [List.length_take] at hLen
    omega
  have fitsA : d.tail.alloc.dataMax ≤ d.tail.entry.flatFn.dataBytes :=
    Nat.le_trans
      (grows_lowerParams d.width d.tail.entry.fn.body (d.ty :: d.tail.tys) (d.cls :: d.tail.classes)
          d.tail.slot d.tail.entry.fn.sig.params.length d.tail.alloc d.spec.params d.spec.after
          inp.lowered).size
      inp.fits
  have fitsRest :
    ∀ {a1 : Alloc} {rest : Params},
      lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes
            (d.tail.slot + d.cls.wordCount) d.tail.entry.fn.sig.params.length a1 =
          .ok (rest, d.spec.after) →
        a1.dataMax ≤ d.tail.entry.flatFn.dataBytes :=
    fun {a1 rest} h =>
    Nat.le_trans
      (grows_lowerParams d.width d.tail.entry.fn.body d.tail.tys d.tail.classes
          (d.tail.slot + d.cls.wordCount) d.tail.entry.fn.sig.params.length a1 rest d.spec.after
          h).size
      inp.fits
  have ctx : StepHeadCtx d :=
    ⟨inp.at_, ⟨index, pc.headOk⟩, here, wcLe, fitsA, fitsRest, inp.lowered, inp.cellsOk⟩
  rcases ofTy_class pc.headOk with ⟨hCls, hUnit⟩ | ⟨_, cw⟩ | ⟨hCls, _, cw⟩ | ⟨_, _, cr⟩ | ⟨_, _, cs⟩
  · exact ParamsAt.step_unit ctx hCls hUnit
  · exact ParamsAt.step_word ctx cw
  · exact ParamsAt.step_wide ctx hCls cw
  · exact ParamsAt.step_ref ctx cr
  · exact ParamsAt.step_slice ctx cs

/-- Output of running all parameter entry code via `ParamsAt.entry`. This is proof-only evidence. -/
private structure ParamsEntryOut {width : Width} (cur : AbiFrameCursor width)
    (spec : ParamsInvSpec) : Prop where
  /-- parameter variable types match `cur.tys` -/
  varTys : spec.params.vars.map (·.ty) = cur.tys
  /-- all parameter variables are read-only -/
  readOnly : ∀ v ∈ spec.params.vars, v.writable = false
  /-- entry code reaches a post-entry state with `Inv` -/
  reachesInv :
    ∃ fst',
      Reaches cur.entry.flat spec.params.entry cur.fst fst' ∧
        Inv cur.entry.run { cur.scope with vars := spec.params.vars.reverse ++ cur.scope.vars }
          { spec.after with nextSlot := cur.slot + cur.words.length }
          { cur.st with cells := spec.cells.params.reverse ++ cur.st.cells } fst'

/-- Base case of `ParamsAt.entry` when no parameters remain to bind. -/
private theorem ParamsAt.entry_nil {width : Width} {cur : AbiFrameCursor width}
    {spec : ParamsInvSpec} (hTys : cur.tys = []) (inp : ParamsEntryIn cur spec) :
    ParamsEntryOut cur spec := by
  have lowered := inp.lowered
  have entry := inp.cellsOk
  rw [hTys] at lowered entry
  match hCls : cur.classes, hVals : cur.vals with
  | _ :: _, _ => simp [hCls, lowerParams] at lowered
  | [], _ :: _ => simp [hVals, entryCells] at entry
  | [], [] =>
    rw [hCls] at lowered
    rw [hVals] at entry
    obtain ⟨hPar, hAft⟩ := M.pure_ok.1 lowered
    have hEn : spec.cells = ⟨[], []⟩ := by
      simpa only [entryCells, Option.some.injEq] using entry.symm
    have hWords : cur.words = [] := by
      have rep := inp.at_.represents
      rw [hTys, hCls, hVals] at rep
      cases hw : cur.words with
      | nil => rfl
      | cons _ _ => simp [hw, argsView] at rep
    exact
      ⟨by simp [← hPar, hTys], fun _ h => by simp [← hPar] at h,
        ⟨cur.fst, by simpa [← hPar] using Reaches.skip cur.fst, by
          simpa only [← hPar, ← hAft, hEn, hWords, List.reverse_nil, List.nil_append,
            List.length_nil, Nat.add_zero] using inp.at_.inv⟩⟩

/-- The code of the parameters binds each of them, as `Inv.push` binds a variable. -/
private theorem ParamsAt.entry {width : Width} :
    ∀ {tys : List Ty} {cur : AbiFrameCursor width} {spec : ParamsInvSpec},
      cur.tys = tys → ParamsEntryIn cur spec → ParamsEntryOut cur spec
  | [], _, _, hTys, inp => ParamsAt.entry_nil hTys inp
  | ty :: tys, cur, spec, hTys, inp => by
    cases cur with
    | mk entry curTys curCls curVals words slot nextLevel alloc scope st
      fst =>
      dsimp only at hTys
      subst hTys
      cases curCls with
      | nil =>
        have hLow := inp.lowered
        simp [lowerParams] at hLow
      | cons cls classes =>
        cases curVals with
        | nil =>
          have hEn := inp.cellsOk
          simp [entryCells] at hEn
        | cons val
          vals =>
          let tail : AbiFrameCursor width :=
            ⟨entry, tys, classes, vals, words, slot, nextLevel, alloc, scope, st, fst⟩
          obtain ⟨step, stepOut⟩ := ParamsAt.step (d := ⟨width, tail, ty, cls, val, spec⟩) inp
          have sub :=
            ParamsAt.entry (cur :=
              tail.advance cls.wordCount step.preTargets.length step.var step.paramVal
                step.nextAlloc step.fstNext)
              (spec := ⟨step.later, step.rest, spec.after⟩) rfl
              ⟨stepOut.nextAt, stepOut.restOk, stepOut.laterOk, inp.fits⟩
          obtain ⟨fst', reachRest, inv⟩ := sub.reachesInv
          have hParamsEq :
            spec.params = ⟨step.var :: step.rest.vars, .seq step.code step.rest.entry⟩ :=
            stepOut.paramsEq
          have hWcLe : cls.wordCount ≤ words.length := stepOut.wcLe
          have hParamsList : spec.cells.params = _ := stepOut.paramsList
          rw [show slot + cls.wordCount + (words.drop cls.wordCount).length = slot + words.length
              by
              simp only [List.length_drop]
              omega] at inv
          exact
            ⟨by simp [hParamsEq, stepOut.varTy, sub.varTys, tail], fun u hu => by
              rw [hParamsEq] at hu
              exact
                (List.mem_cons.1 hu).elim (fun h => by simpa [h] using stepOut.varWritable)
                  (sub.readOnly u),
              fst', by
              rw [hParamsEq]
              exact stepOut.reach.seq reachRest, by
              simpa [hParamsEq, Scope.push, State.push, hParamsList] using inv⟩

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
  let cur : AbiFrameCursor width :=
    { entry := e, tys := e.fn.sig.params, classes := e.conv.params, vals := e.vals,
      words := paramWords e.conv e.words, slot := e.hiddenCount, nextLevel := 0,
      alloc := { nextSlot := e.conv.argWords }, scope := e.scope,
      st := { cells := spec.cells.targets.reverse, world := e.world, steps := 0 }, fst := e.start }
  have at_ : ParamsAt cur :=
    { inv := ok.baseInv req.entry, classOk := ⟨0, (ofSig_parts ok.conv).1⟩,
      represents := ok.parts.2.1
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
  have out := ParamsAt.entry (cur := cur) (spec := spec) rfl ⟨at_, req.lowered, req.entry, req.fits⟩
  obtain ⟨fst', reach, inv⟩ := out.reachesInv
  have g :=
    (grows_lowerParams width e.fn.body e.fn.sig.params e.conv.params e.hiddenCount
        e.fn.sig.params.length { nextSlot := e.conv.argWords } spec.params spec.after
        req.lowered).slots
  rw [show e.scope.vars = [] from rfl, List.append_nil] at inv
  have gSlots : e.conv.argWords ≤ spec.after.nextSlot := g
  exact
    ⟨out.varTys, out.readOnly, fst', reach,
      inv.realloc
        (inv.allocated.grow
          ⟨show e.hiddenCount + (paramWords e.conv e.words).length ≤ spec.after.nextSlot by omega,
            Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)⟩

end Millipede.Lower.Sim
