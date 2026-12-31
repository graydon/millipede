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
  obtain ⟨cLen, -, atIdx⟩ := (ok.targets hen).view
  rw [cellsOf_scope] at hc
  have hi : idx < (targetCells e.fn.sig.params e.vals e.args.spans).length := by
    simpa using (List.getElem?_eq_some_iff.1 hc).1
  rw [List.getElem?_reverse hi] at hc
  obtain ⟨span, val, hAt⟩ := atIdx _ cell hc
  refine ⟨span, val, hi, hAt.spanAt, ?_, hAt.ok⟩
  rw [List.getElem?_reverse (by omega), ← cLen]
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
  obtain ⟨sp, _, ta⟩ := ok.baseTargetAt hen hidx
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
  obtain ⟨-, -, rest⟩ := ok.parts
  obtain ⟨hiddenOk, apart, spansEq⟩ := rest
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
    obtain ⟨sp, _, ta⟩ := ok.baseTargetAt hen hidx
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
          span', ⟨e.run.hidden, bytes, true⟩, apart,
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
  obtain ⟨-, -, rest⟩ := ok.parts
  obtain ⟨-, apart, -⟩ := rest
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
        (targetCells e.fn.sig.params e.vals e.args.spans).length - 1 - j, s, t, apart,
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
        ⟨by simp [cellsOf_scope, cLen], fun idx cell v hc hv => by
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
            simpa [cellsOf_scope, cLen] using (List.getElem?_eq_some_iff.1 hv).1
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
  obtain ⟨_, _, pc⟩ := paramClasses_cons_view cls'
  obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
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
    ⟨Inv.push (c :=
        ⟨e.run, cur.scope, { cur.alloc with nextSlot := cur.slot }, cur.st, adv.fstNext⟩) (p :=
        ⟨{ adv.nextAlloc with nextSlot := cur.slot + adv.cls.wordCount }, adv.var, adv.paramVal⟩)
        ok.bound.inv ⟨ok.bound.home, ok.bound.holds, down⟩,
      ⟨_, pc.tailOk⟩, rep.2, fun j h => ?_, fun w h => at_.small w (List.mem_of_mem_drop h), by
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

/-! ## Unified frame-backed parameter binding -/

/-- Specification of a one- or two-word by-value parameter stored into a fresh frame slot.
This is data. -/
private structure FrameBindSpec where
  /-- parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- head ABI class -/
  cls : ParamClass
  /-- remaining ABI classes -/
  classes : List ParamClass
  /-- argument value -/
  val : Val
  /-- remaining argument values -/
  vals : List Val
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

/-- Proof obligations for binding any frame-stored parameter via `ParamsAt.bindFrame`. This is
proof-only evidence. -/
private structure FrameBindReady {width : Width} (e : Entry width) (cur : ParamsCursor width)
    (spec : FrameBindSpec) : Prop where
  /-- cursor types match -/
  tysEq : cur.tys = spec.ty :: spec.tys
  /-- cursor classes match -/
  classesEq : cur.classes = spec.cls :: spec.classes
  /-- cursor values match -/
  valsEq : cur.vals = spec.val :: spec.vals
  /-- type is passed by value -/
  byRef : spec.ty.isByRef = false
  /-- type is not `Unit` -/
  notUnit : spec.ty ≠ .unit
  /-- type holds no reference -/
  noRef : Ty.holdsRef spec.ty = false
  /-- `spec.bytes` encodes `spec.val` -/
  enc : spec.ty.encode width spec.val = some spec.bytes
  /-- `allocData` succeeds -/
  allocOk : allocData width spec.ty cur.alloc = .ok (spec.off, spec.allocDataOut)
  /-- byte stores grow the allocator from `{ allocDataOut with nextSlot := + 1 }` to `nextAlloc` -/
  growsWrite :
    Alloc.Grows { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 } spec.nextAlloc
  /-- data block fits post-store allocation -/
  fits : spec.nextAlloc.dataMax ≤ e.flatFn.dataBytes
  /-- word list is long enough -/
  wcLe : spec.cls.wordCount ≤ cur.words.length
  /-- parameter slot lies below `cur.alloc.nextSlot` -/
  slotBelow : cur.slot < cur.alloc.nextSlot
  /-- byte store writes `spec.bytes` into the frame home while touching only fresh slots -/
  write :
    ∀ fstQ,
      OnlyFresh cur.alloc cur.fst fstQ →
        StoreReady e.run cur.scope
          { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 } cur.st fstQ spec.ty
          (.mem spec.allocDataOut.nextSlot 0) →
        ∃ fst',
          Reaches e.flat spec.writeStmt fstQ fst' ∧
            OnlyFresh { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 }
              { fstQ with
                mem :=
                  fstQ.mem.writeBytes
                    (effectiveAddr (fstQ.frame.slots spec.allocDataOut.nextSlot) 0) spec.bytes }
              fst'

/-- Allocates the frame home for a one- or two-word by-value parameter, runs its byte store,
and advances `ParamsAt` to the remaining parameters. -/
private theorem ParamsAt.bindFrame {width : Width} {e : Entry width} {cur : ParamsCursor width}
    {spec : FrameBindSpec} (at_ : ParamsAt e cur) (ready : FrameBindReady e cur spec) :
    ∃ fstNext,
      Reaches e.flat (seqs [.frameAddr spec.allocDataOut.nextSlot spec.off, spec.writeStmt]) cur.fst
          fstNext ∧
        ParamsAt e
          { tys := spec.tys, classes := spec.classes, vals := spec.vals,
            words := cur.words.drop spec.cls.wordCount, slot := cur.slot + spec.cls.wordCount,
            nextLevel := cur.nextLevel, alloc := spec.nextAlloc,
            scope := cur.scope.push ⟨spec.ty, .frame spec.off, false⟩, st := cur.st.push spec.val,
            fst := fstNext } := by
  have invA : Inv e.run cur.scope cur.alloc cur.st cur.fst :=
    at_.inv.realloc
      (at_.inv.allocated.grow
        ⟨Nat.le_of_lt ready.slotBelow, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _,
          Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans ready.growsWrite.size ready.fits
  obtain ⟨fstQ, reachQ, hHome⟩ :=
    letHome (c := ⟨e.run, cur.scope, cur.alloc, cur.st, cur.fst⟩) invA
      ⟨⟨spec.ty, .frame spec.off, false⟩, .frameAddr spec.allocDataOut.nextSlot spec.off,
        .mem spec.allocDataOut.nextSlot 0,
        { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 }⟩
      (.frame spec.off spec.allocDataOut
        (fun _ _ h => by
          dsimp only at h
          have := ready.byRef
          rw [h] at this
          simp [Ty.isByRef] at this)
        ready.notUnit (by simpa [at_.inv.scopeWidth] using ready.allocOk))
      fitsQ
  have gH := (hHome.home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have storeReady :
    StoreReady e.run cur.scope { spec.allocDataOut with nextSlot := spec.allocDataOut.nextSlot + 1 }
      cur.st fstQ spec.ty (.mem spec.allocDataOut.nextSlot 0) :=
    ⟨(hHome.fresh.inv invA).realloc (invA.allocated.grow gH), hHome.home.dest, fitsQ⟩
  obtain ⟨fst', reachW, freshW⟩ := ready.write fstQ hHome.fresh storeReady
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh storeReady
      ⟨spec.bytes, by simpa [Ty.encodeIn_eq width _ _ ready.noRef] using ready.enc, freshW⟩
  have fh := hHome.home.fresh spec.nextAlloc ready.growsWrite ready.fits
  have hBound :
    Bound e cur spec.cls.wordCount spec.nextAlloc fst' ⟨spec.ty, .frame spec.off, false⟩ spec.val :=
    ⟨invS.realloc at_.inv.allocated,
      ⟨⟨by simp, fh.grows.top, fh.grows.size, fh.grows.fit, fh.grows.align, fh.grows.work⟩, fh.fits,
        by simp [varCell, Cell.slots], fh.bytes⟩,
      hHome.home.holds _ fst' spec.val
        (by simp [destReads, freshW.slots spec.allocDataOut.nextSlot (by simp)])
        (fun h => absurd h ready.notUnit) holdsS,
      Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
        (Borrow.NoAlias.encode_refFree width _ _ _ ready.enc),
      fun n _ hi => by rw [freshW.slots n (Nat.lt_of_lt_of_le hi gH.slots), hHome.fresh.slots n hi]⟩
  refine ⟨fst', reachQ.seqs_cons reachW, ?_⟩
  simpa using
    at_.next (adv :=
      ⟨spec.ty, spec.tys, spec.cls, spec.classes, spec.val, spec.val, spec.vals, spec.nextAlloc,
        fst', ⟨spec.ty, .frame spec.off, false⟩, []⟩)
      ⟨ready.tysEq, ready.classesEq, ready.valsEq, hBound, ready.wcLe,
        Nat.le_trans gH.slots ready.growsWrite.slots,
        targetCells_plain ready.byRef spec.cls spec.val (cur.words.take spec.cls.wordCount) spec.tys
          spec.vals⟩

/-! ## Per-parameter entry steps -/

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

/-- Unpacks a `pure x >>= f` step in the lowering monad `M`. -/
private theorem bind_pure_ok {α β : Type} {x : α} {f : α → M β} {a after : Alloc} {out : β}
    (h : (pure x >>= f) a = .ok (out, after)) : f x a = .ok (out, after) := by
  obtain ⟨_, _, hBind⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hBind.1
  exact hBind.2

/-- A parameter kept in its own `wordCount` slots from `d.cur.slot` has a fresh home and allocates
nothing. -/
private theorem StepHeadCtx.freshHomeSlots {d : StepHeadData} (ctx : StepHeadCtx d)
    {wordCount : Nat} {var : Var}
    (slots :
      ∀ n ∈ (varCell d.width d.entry.run.dataAddr var).slots,
        d.cur.slot ≤ n ∧ n < d.cur.slot + wordCount)
    (notFrame : ∀ off, var.home ≠ .frame off) :
    FreshHome d.entry.run { d.cur.alloc with nextSlot := d.cur.slot }
      { d.cur.alloc with nextSlot := d.cur.slot + wordCount } var :=
  ⟨⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩, ctx.fitsA, slots,
    fun off h => absurd h (notFrame off)⟩

/-- Reading the `k`-th incoming argument slot after `OnlyFresh` yields the `k`-th argument word. -/
private theorem StepHeadCtx.slot_toNat_fresh {d : StepHeadData} (ctx : StepHeadCtx d)
    {fstQ : Flat.State d.width.bits} {k : Nat} (freshQ : OnlyFresh d.cur.alloc d.cur.fst fstQ)
    (hk : k < d.cur.words.length) : (fstQ.frame.slots (d.cur.slot + k)).toNat = d.cur.words[k] := by
  have hBelow := ctx.at_.below
  rw [freshQ.slots (d.cur.slot + k) (by omega), ctx.at_.held k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ctx.at_.small d.cur.words[k] (List.getElem_mem hk))]

/-- A unit parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_unit {d : StepHeadData} (ctx : StepHeadCtx d) (hCls : d.cls = .none)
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
    ctx.at_.next (adv :=
      ⟨.unit, d.tys, .none, d.classes, .unit, .unit, d.vals, d.cur.alloc, d.cur.fst,
        ⟨.unit, .none, false⟩, []⟩)
      ⟨by simpa [hTy] using ctx.tysEq, by simpa [hCls] using ctx.classesEq, by
        simpa [hValUnit] using ctx.valsEq,
        ⟨ctx.at_.inv, ctx.freshHomeSlots (by simp [varCell, Cell.slots]) (by simp), by
          simp [varCell, Holds], rfl, fun _ _ _ => rfl⟩,
        Nat.zero_le _, Nat.le_refl _, targetCells_plain rfl .none .unit [] d.tys d.vals⟩
  exact
    ⟨⟨⟨.unit, .none, false⟩, .skip, rest, d.cur.alloc, d.cur.fst, .unit, [], later⟩, hPar.symm, by
      simpa [hCls, ParamClass.wordCount] using hBind.1, ctx.wcLe, hTy.symm, rfl,
      Reaches.skip d.cur.fst, laterOk, by simp [← hEnEq, hValUnit], by simpa [hCls] using hNext⟩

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
private theorem ParamsAt.step_word_frame {d : StepHeadData} {size : Nat} (ctx : StepHeadCtx d)
    (cw : ParamClassWord d.width d.ty d.cls size)
    (hLow :
      (do
            let off ← allocData d.width d.ty
            let t ← freshSlot
            let store ← wordToBytes d.width.bytes size (.slot d.cur.slot) t 0
            let rest ← lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + 1) d.count
            pure
                ⟨⟨d.ty, .frame off, false⟩ :: rest.vars,
                  .seq (seqs [.frameAddr t off, store]) rest.entry⟩ :
            M Params)
          d.cur.alloc =
        .ok (d.params, d.after)) :
    ∃ step, ParamStepOut d step := by
  obtain ⟨off, a1, h1⟩ := M.bind_ok.1 hLow
  obtain ⟨_, a2, h2⟩ := M.bind_ok.1 h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨store, a3, h3⟩ := M.bind_ok.1 h2.2
  obtain ⟨rest, _, h4⟩ := M.bind_ok.1 h3.2
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 h4.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [entryCells_plain cw.byVal, Option.map_eq_some_iff] using ctx.entry
  match hw : d.cur.words with
  | [] =>
    have := ctx.wcLe
    simp [hw, cw.clsEq, ParamClass.wordCount] at this
  |
  wordVal ::
      ws =>
    obtain ⟨bytes, enc, rep⟩ :=
      paramView_word_decode
        (by simpa [cw.clsEq, ← cw.sizeEq, hw, ParamClass.wordCount] using ctx.here)
    have slotBelow : d.cur.slot < d.cur.alloc.nextSlot := by
      have := ctx.at_.below
      simp [hw] at this
      omega
    obtain ⟨fstNext, reach, nextAt⟩ :=
      ctx.at_.bindFrame (spec :=
        ⟨d.ty, d.tys, d.cls, d.classes, d.val, d.vals, off, a1, a3, store, bytes⟩)
        ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq, cw.byVal, fun (hUnit : d.ty = .unit) => by
          obtain ⟨_, hc⟩ := ctx.classEq
          rw [hUnit] at hc
          simp [cw.clsEq, ParamClass.ofTy] at hc, cw.noRef, enc, h1.1,
          grows_wordToBytes d.width.bytes (d.ty.size d.width) (.slot d.cur.slot) a1.nextSlot 0 _
            store a3 (by simpa [cw.sizeEq] using h3.1),
          ctx.fitsRest (by simpa [cw.clsEq, ParamClass.wordCount] using h4.1), ctx.wcLe, slotBelow,
          fun fstQ freshQ storeReady => by
          have wb := width_bytes_eq d.width
          obtain ⟨hFits, hWr⟩ :=
            storeReady_mem_room (c :=
              ⟨d.entry.run, d.cur.scope, { a1 with nextSlot := a1.nextSlot + 1 }, d.cur.st, fstQ⟩)
              storeReady
          obtain ⟨fst', reachW, freshW⟩ :=
            wordToBytes_reaches
              ⟨d.entry.flat, { a1 with nextSlot := a1.nextSlot + 1 }, a3, d.ty.size d.width,
                a1.nextSlot, 0, .slot d.cur.slot, store, fstQ⟩
              (by simpa [cw.sizeEq, wb] using h3.1)
              { bits := d.width.valid, small := by simpa [cw.sizeEq, wb] using cw.small
                dstBelow := by simp
                wordBelow := fun _ h => by
                  cases h
                  have := (grows_allocData d.width d.ty d.cur.alloc off a1 h1.1).slots
                  show d.cur.slot < a1.nextSlot + 1
                  omega
                fits := hFits, writable := hWr }
          rw [show ((Flat.Operand.slot d.cur.slot).eval fstQ.frame).toNat = wordVal by
              simpa [hw] using ctx.slot_toNat_fresh freshQ (k := 0) (by simp [hw]),
            ← (Layout.roundTrip d.width _ _ _ enc).1, natBytes_of_word_mod rep] at freshW
          exact ⟨fst', reachW, by simpa [effectiveAddr] using freshW⟩⟩
    exact
      ⟨⟨⟨d.ty, .frame off, false⟩, seqs [.frameAddr a1.nextSlot off, store], rest, a3, fstNext,
          d.val, [], later⟩,
        hPar.symm, by simpa [cw.clsEq, ParamClass.wordCount] using h4.1, ctx.wcLe, rfl, rfl, reach,
        laterOk, by simp [← hEnEq], nextAt⟩

/-- Executes a narrow scalar slot-stored parameter step using `canonOf`. -/
private theorem ParamsAt.step_word_slot {d : StepHeadData} {s : Scalar} (ctx : StepHeadCtx d)
    (cw : ParamClassWord d.width d.ty d.cls (s.bytes d.width)) (hTy : d.ty = .scalar s)
    (hLow :
      (do
            let rest ← lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + 1) d.count
            pure
                ⟨⟨.scalar s, .slot d.cur.slot, false⟩ :: rest.vars,
                  .seq (canonOf d.width s d.cur.slot) rest.entry⟩ :
            M Params)
          d.cur.alloc =
        .ok (d.params, d.after)) :
    ∃ step, ParamStepOut d step := by
  obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 hLow
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [entryCells_plain cw.byVal, Option.map_eq_some_iff] using ctx.entry
  have hle : s.bytes d.width ≤ d.width.bytes := cw.small
  match hw : d.cur.words with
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
      have slotWord : d.cur.fst.frame.slots d.cur.slot = BitVec.ofNat d.width.bits w := by
        simpa [hw] using ctx.at_.held 0 (by simp [hw])
      let fstC : Flat.State d.width.bits :=
        { d.cur.fst with
          frame := d.cur.fst.frame.set d.cur.slot (BitVec.ofNat d.width.bits (s.word d.width n)) }
      have hNext :=
        ctx.at_.next (adv :=
          ⟨.scalar s, d.tys, .word (s.bytes d.width), d.classes, .scalar s n, .scalar s n, d.vals,
            d.cur.alloc, fstC, ⟨.scalar s, .slot d.cur.slot, false⟩, []⟩)
          ⟨by simpa [hTy] using ctx.tysEq, by simpa [cw.clsEq] using ctx.classesEq, by
            simpa [hVal] using ctx.valsEq,
            ⟨(OnlyFresh.set (by simp) _).inv ctx.at_.inv,
              ctx.freshHomeSlots (by simp [varCell, hnot, Cell.slots, ParamClass.wordCount])
                (by simp),
              by simp [fstC, varCell, hnot, Holds, Ty.admits, wordOf, hle, lt], rfl, fun m lo _ =>
              by
              simp [fstC, ParamClass.wordCount] at lo ⊢
              omega⟩,
            by simpa [cw.clsEq] using ctx.wcLe, Nat.le_refl _,
            targetCells_plain (ty := .scalar s) rfl (.word (s.bytes d.width)) (.scalar s n)
              (d.cur.words.take 1) d.tys d.vals⟩
      exact
        ⟨⟨⟨.scalar s, .slot d.cur.slot, false⟩, canonOf d.width s d.cur.slot, rest, d.cur.alloc,
            fstC, .scalar s n, [], later⟩,
          hPar.symm, by simpa [cw.clsEq, ParamClass.wordCount] using hBind.1, ctx.wcLe, hTy.symm,
          rfl,
          ⟨2,
            exec_canonOf_word ⟨_, 0, d.cur.fst⟩ s d.cur.slot (n := n)
              (by
                rw [slotWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ctx.at_.small w (by simp [hw])),
                  rep])⟩,
          laterOk, by simp [← hEnEq, hVal], by simpa [cw.clsEq] using hNext⟩
    · simp [hCond] at here

/-- A single-word by-value parameter (narrow scalar or small aggregate) advances `ParamsAt`. -/
private theorem ParamsAt.step_word {d : StepHeadData} {size : Nat} (ctx : StepHeadCtx d)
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
private theorem StepHeadCtx.slot_toNat_mod {d : StepHeadData} (ctx : StepHeadCtx d)
    {fstQ : Flat.State d.width.bits} {k target : Nat}
    (freshQ : OnlyFresh d.cur.alloc d.cur.fst fstQ)
    (hMatch : d.cur.words[k]?.map (· % 2 ^ d.width.bits) = some target) :
    (fstQ.frame.slots (d.cur.slot + k)).toNat = target := by
  cases hAt : d.cur.words[k]? with
  | none => simp [hAt] at hMatch
  | some
    w =>
    have hk : k < d.cur.words.length := by
      cases Nat.lt_or_ge k d.cur.words.length with
      | inl h => exact h
      | inr h => simp [List.getElem?_eq_none h] at hAt
    have hEq : d.cur.words[k] = w := by simpa [List.getElem?_eq_getElem hk] using hAt
    have hS := ctx.slot_toNat_fresh freshQ hk
    have hMem : w ∈ d.cur.words := by
      rw [← hEq]
      exact List.getElem_mem hk
    have hLt : w < 2 ^ d.width.bits := ctx.at_.small w hMem
    simp only [hAt, Option.map_some, Option.some.injEq] at hMatch
    rw [hS, hEq, ← hMatch, Nat.mod_eq_of_lt hLt]

/-- Extracts the first two elements of a list of length at least `2`. -/
private theorem list_cons2_of_le {α : Type} {xs : List α} (h : 2 ≤ xs.length) :
    ∃ a b tl, xs = a :: b :: tl := by
  match xs with
  | [] | [_] => simp at h
  | a :: b :: tl => exact ⟨a, b, tl, rfl⟩

/-- Executes a wide 64-bit scalar frame-stored parameter step via `ParamsAt.bindFrame` and
`wordToBytes_write_two`. -/
private theorem ParamsAt.step_wide_frame {d : StepHeadData} {s : Scalar} (ctx : StepHeadCtx d)
    (hCls : d.cls = .wide) (cw : ParamClassWide d.width d.ty s)
    (hLow :
      (do
            let off ← allocData d.width d.ty
            let t ← freshSlot
            let s1 ← wordToBytes d.width.bytes d.width.bytes (.slot d.cur.slot) t 0
            let s2 ←
              wordToBytes d.width.bytes d.width.bytes (.slot (d.cur.slot + 1)) t d.width.bytes
            let rest ← lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + 2) d.count
            pure
                ⟨⟨d.ty, .frame off, false⟩ :: rest.vars,
                  .seq (seqs [.frameAddr t off, s1, s2]) rest.entry⟩ :
            M Params)
          d.cur.alloc =
        .ok (d.params, d.after)) :
    ∃ step, ParamStepOut d step := by
  cases d with
  | mk width entry cur ty tys cls classes val vals count after cells
    params =>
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
    obtain ⟨wLo, hCons⟩ := list_cons2_of_le (by simpa [hCls, ParamClass.wordCount] using ctx.wcLe)
    obtain ⟨wHi, ws, hw⟩ := hCons
    obtain ⟨n, wv⟩ :=
      paramView_wide hs64 (by simpa [hCls, cw.tyEq, hw, ParamClass.wordCount] using ctx.here)
    have slotBelow : cur.slot + 1 < cur.alloc.nextSlot := by
      have := ctx.at_.below
      simp [hw] at this
      omega
    obtain ⟨fstNext, reach, nextAt⟩ :=
      ctx.at_.bindFrame (spec :=
        ⟨ty, tys, cls, classes, val, vals, off, a1, a4, .seq s1 s2, Memory.natBytes n 8⟩)
        ⟨ctx.tysEq, ctx.classesEq, ctx.valsEq, cw.byVal, by simp [cw.tyEq], by
          simp [cw.tyEq, Lower.Ty.holdsRef], by simpa [cw.tyEq] using wv.enc, h1.1,
          (grows_wordToBytes 4 4 (.slot cur.slot) a1.nextSlot 0 _ s1 a3 h3.1).trans
            (grows_wordToBytes 4 4 (.slot (cur.slot + 1)) a1.nextSlot 4 a3 s2 a4 h4.1),
          ctx.fitsRest (by simpa [hCls, ParamClass.wordCount] using h5.1), ctx.wcLe,
          show cur.slot < cur.alloc.nextSlot by omega, fun fstQ freshQ storeReady => by
          obtain ⟨hFits, hWr⟩ :
            (fstQ.frame.slots a1.nextSlot).toNat + 8 ≤ 2 ^ Width.w32.bits ∧
              fstQ.mem.writable (fstQ.frame.slots a1.nextSlot).toNat 8 = true :=
            by
            simpa only [cw.tyEq, Ty.size, Ty.shape, wv.sBytes] using
              storeReady_mem_room (c :=
                ⟨entry.run, cur.scope, { a1 with nextSlot := a1.nextSlot + 1 }, cur.st, fstQ⟩)
                storeReady
          have hG0s := (grows_allocData .w32 ty cur.alloc off a1 h1.1).slots
          obtain ⟨fst2, reach12, fresh12⟩ :=
            wordToBytes_write_two
              ⟨entry.flat, fstQ, { a1 with nextSlot := a1.nextSlot + 1 }, a3, a4, a1.nextSlot, 0,
                cur.slot, cur.slot + 1, 4, s1, s2⟩
              ⟨Nat.le_refl _, h3.1, by simpa [show Width.w32.bytes = 4 from rfl] using h4.1,
                Nat.lt_succ_self _, show cur.slot < a1.nextSlot + 1 by omega,
                show cur.slot + 1 < a1.nextSlot + 1 by omega, by
                simpa [show Width.w32.bytes = 4 from rfl] using hFits, hWr⟩
          have hLo : (fstQ.frame.slots cur.slot).toNat = n % 2 ^ 32 := by
            simpa using ctx.slot_toNat_mod freshQ (k := 0) (by simpa [hw, Width.w32] using wv.loEq)
          have hHi := ctx.slot_toNat_mod freshQ (k := 1) (by simpa [hw, Width.w32] using wv.hiEq)
          dsimp only at fresh12
          rw [hLo, hHi, show Width.w32.bytes = 4 from rfl, ← natBytes_split64 n] at fresh12
          exact ⟨fst2, reach12, by simpa [effectiveAddr] using fresh12⟩⟩
    exact
      ⟨⟨⟨ty, .frame off, false⟩, seqs [.frameAddr a1.nextSlot off, s1, s2], rest, a4, fstNext, val,
          [], later⟩,
        hPar.symm, by simpa [hCls, ParamClass.wordCount] using h5.1, ctx.wcLe, rfl, rfl, reach,
        laterOk, by rw [← hEnEq], nextAt⟩

/-- A wide 64-bit scalar parameter on 32-bit targets advances `ParamsAt`. -/
private theorem ParamsAt.step_wide {d : StepHeadData} {s : Scalar} (ctx : StepHeadCtx d)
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
    cases hw : d.cur.words with
    | nil =>
      have := ctx.wcLe
      simp [hw, hCls, ParamClass.wordCount] at this
    | cons wLo restW =>
      cases restW with
      | nil =>
        have := ctx.wcLe
        simp [hw, hCls, ParamClass.wordCount] at this
      | cons wHi
        ws =>
        have slotLo : d.cur.fst.frame.slots d.cur.slot = BitVec.ofNat d.width.bits wLo := by
          simpa [hw] using ctx.at_.held 0 (by simp [hw])
        have slotHi : d.cur.fst.frame.slots (d.cur.slot + 1) = BitVec.ofNat d.width.bits wHi := by
          simpa [hw] using ctx.at_.held 1 (by simp [hw])
        obtain ⟨n, wv⟩ :=
          paramView_wide hs64
            (by simpa [hw32, cw.tyEq, hCls, hw, ParamClass.wordCount] using ctx.here)
        have wLo32 : wLo < 2 ^ 32 := by
          simpa [hw32, Width.w32] using ctx.at_.small wLo (by simp [hw])
        have wHi32 : wHi < 2 ^ 32 := by
          simpa [hw32, Width.w32] using ctx.at_.small wHi (by simp [hw])
        rw [show wLo = n % 2 ^ 32 by simpa [Nat.mod_eq_of_lt wLo32] using wv.loEq] at slotLo
        rw [show wHi = n / 2 ^ 32 by simpa [Nat.mod_eq_of_lt wHi32] using wv.hiEq] at slotHi
        have hNext :=
          ctx.at_.next (adv :=
            ⟨.scalar s, d.tys, .wide, d.classes, d.val, .scalar s n, d.vals, d.cur.alloc, d.cur.fst,
              ⟨.scalar s, .slot d.cur.slot, false⟩, []⟩)
            ⟨by simpa [cw.tyEq] using ctx.tysEq, by simpa [hCls] using ctx.classesEq, ctx.valsEq,
              ⟨ctx.at_.inv,
                ctx.freshHomeSlots
                  (by
                    rcases hs64 with rfl | rfl <;>
                      simp [hw32, varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32,
                        Cell.slots, ParamClass.wordCount])
                  (by simp),
                by
                rcases hs64 with rfl | rfl <;>
                  simpa [hw32, varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.w32, Holds,
                    Ty.admits, Scalar.size, wv.inRange] using ⟨slotLo, slotHi⟩,
                rfl, fun _ _ _ => rfl⟩,
              by simpa [hCls] using ctx.wcLe, Nat.le_refl _,
              targetCells_plain (ty := .scalar s) rfl .wide d.val (d.cur.words.take 2) d.tys d.vals⟩
        exact
          ⟨⟨⟨d.ty, .slot d.cur.slot, false⟩, .skip, rest, d.cur.alloc, d.cur.fst, .scalar s n, [],
              later⟩,
            hPar.symm, by simpa [hCls, ParamClass.wordCount] using hBind.1, ctx.wcLe, rfl, rfl,
            Reaches.skip d.cur.fst, laterOk, by simp [← hEnEq, wv.valEq], by
            simpa [hCls, cw.tyEq] using hNext⟩

/-- A reference parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_ref {d : StepHeadData} {ex : Bool} {target : Ty} (ctx : StepHeadCtx d)
    (cr : ParamClassRef d.ty d.cls ex target) : ∃ step, ParamStepOut d step := by
  have hLow := ctx.lowered
  rw [cr.tyEq, cr.clsEq] at hLow
  simp only [lowerParams] at hLow
  obtain ⟨rest, _, hBind⟩ := M.bind_ok.1 (bind_pure_ok hLow)
  obtain ⟨hPar, rfl⟩ := M.pure_ok.1 hBind.2
  obtain ⟨later, laterOk, hEnEq⟩ := by
    simpa only [cr.tyEq, entryCells, Option.map_eq_some_iff] using ctx.entry
  cases hw : d.cur.words with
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
      cellAt (cellsOf d.entry.run d.cur.scope) d.cur.nextLevel = some ⟨target, .mem addr, ex⟩ := by
      have hT := ctx.at_.targets 0 ⟨target, .mem addr, ex⟩
      rw [ctx.tysEq, ctx.classesEq, ctx.valsEq, cr.tyEq, cr.clsEq, hw] at hT
      simpa [argsView, paramView, henc, targetCells, ParamClass.wordCount] using hT
    have hHome :
      homeIn d.entry.run d.cur.scope ⟨d.cur.nextLevel, []⟩ = some ⟨addr, target, ex⟩ := by
      simp [homeIn, pathHome, cellLookup, selAddr]
    have hLt : d.cur.nextLevel < d.cur.st.cells.length := by
      rw [ctx.at_.inv.cells.1]
      exact (cellAt_index cellLookup).1
    have slotWord : d.cur.fst.frame.slots d.cur.slot = BitVec.ofNat d.width.bits addr := by
      simpa [hw] using ctx.at_.held 0 (by simp [hw])
    have hNext :=
      ctx.at_.next (adv :=
        ⟨.ref ex target, d.tys, .ref, d.classes, d.val, .ref ⟨d.cur.nextLevel, []⟩, d.vals,
          d.cur.alloc, d.cur.fst, ⟨.ref ex target, .slot d.cur.slot, false⟩,
          [⟨target, .mem addr, ex⟩]⟩)
        ⟨by simpa [cr.tyEq] using ctx.tysEq, by simpa [cr.clsEq] using ctx.classesEq, ctx.valsEq,
          ⟨ctx.at_.inv,
            ctx.freshHomeSlots (by simp [varCell, Ty.isWide, Cell.slots, ParamClass.wordCount])
              (by simp),
            by simpa [varCell, Ty.isWide, Holds, Ty.admits, wordOf, refAddr, hHome] using slotWord,
            by simpa [Borrow.NoAlias.pointsBelow] using hLt, fun _ _ _ => rfl⟩,
          by simpa [cr.clsEq] using ctx.wcLe, Nat.le_refl _, fun spans => by
          simp [hw, paramView, henc, targetCells, ParamClass.wordCount]⟩
    exact
      ⟨⟨⟨.ref ex target, .slot d.cur.slot, false⟩, .skip, rest, d.cur.alloc, d.cur.fst,
          .ref ⟨d.cur.nextLevel, []⟩, [⟨target, .mem addr, ex⟩], later⟩,
        hPar.symm, by simpa [cr.clsEq, ParamClass.wordCount] using hBind.1, ctx.wcLe, cr.tyEq.symm,
        rfl, Reaches.skip d.cur.fst, laterOk, by rw [← hEnEq], by simpa [cr.clsEq] using hNext⟩

/-- Decodes a slice parameter's encoding and length equality from its `paramView`. -/
private theorem paramView_slice_decode {d : StepHeadData} {ex : Bool} {elem : Ty} {elems : List Val}
    {addr len : Nat}
    (here :
      (paramView d.width d.entry.mem .slice (.slice ex elem) (.agg elems) [addr, len]).represents =
        true) :
    len = elems.length ∧
      ∃ bytes, (Ty.arr elem elems.length).encode d.width (.agg elems) = some bytes := by
  simp only [paramView] at here
  split at here <;> try cases here
  rename_i bytes henc
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  exact ⟨here.1.1, bytes, henc⟩

/-- A slice parameter advances `ParamsAt` without runtime code. -/
private theorem ParamsAt.step_slice {d : StepHeadData} {ex : Bool} {elem : Ty} (ctx : StepHeadCtx d)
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
    match hw : d.cur.words with
    | [] | [_] =>
      have := ctx.wcLe
      simp [hw, cs.clsEq, ParamClass.wordCount] at this
    |
    addr ::
        len ::
        ws =>
      obtain ⟨rfl, bytes, henc⟩ :=
        paramView_slice_decode (d := d)
          (by simpa [cs.tyEq, cs.clsEq, hVal, hw, ParamClass.wordCount] using ctx.here)
      have cellLookup :
        cellAt (cellsOf d.entry.run d.cur.scope) d.cur.nextLevel =
          some ⟨.arr elem elems.length, .mem addr, ex⟩ := by
        have hT := ctx.at_.targets 0 ⟨.arr elem elems.length, .mem addr, ex⟩
        rw [ctx.tysEq, ctx.classesEq, ctx.valsEq, cs.tyEq, cs.clsEq, hVal, hw] at hT
        simpa [argsView, paramView, henc, targetCells, ParamClass.wordCount] using hT
      have hNext :=
        ctx.at_.next (adv :=
          ⟨.slice ex elem, d.tys, .slice, d.classes, d.val,
            .slice ⟨d.cur.nextLevel, []⟩ 0 elems.length, d.vals, d.cur.alloc, d.cur.fst,
            ⟨.slice ex elem, .slot d.cur.slot, false⟩, [⟨.arr elem elems.length, .mem addr, ex⟩]⟩)
          ⟨by simpa [cs.tyEq] using ctx.tysEq, by simpa [cs.clsEq] using ctx.classesEq, ctx.valsEq,
            ⟨ctx.at_.inv,
              ctx.freshHomeSlots (by simp [varCell, Ty.isWide, Cell.slots, ParamClass.wordCount])
                (by simp),
              by
              simpa [varCell, Ty.isWide, Holds, SliceHolds, homeIn, pathHome, cellLookup,
                selAddr] using
                ⟨ctx.at_.small elems.length (by simp [hw]), by
                  simpa [hw] using ctx.at_.held 0 (by simp [hw]), by
                  simpa [hw] using ctx.at_.held 1 (by simp [hw])⟩,
              by
              simpa [Borrow.NoAlias.pointsBelow, ctx.at_.inv.cells.1] using
                (cellAt_index cellLookup).1,
              fun _ _ _ => rfl⟩,
            by simpa [cs.clsEq] using ctx.wcLe, Nat.le_refl _, fun spans => by
            simp [hVal, hw, paramView, henc, targetCells, ParamClass.wordCount]⟩
      exact
        ⟨⟨⟨.slice ex elem, .slot d.cur.slot, false⟩, .skip, rest, d.cur.alloc, d.cur.fst,
            .slice ⟨d.cur.nextLevel, []⟩ 0 elems.length, [⟨.arr elem elems.length, .mem addr, ex⟩],
            later⟩,
          hPar.symm, by simpa [cs.clsEq, ParamClass.wordCount] using hBind.1, ctx.wcLe,
          cs.tyEq.symm, rfl, Reaches.skip d.cur.fst, laterOk, by rw [← hEnEq], by
          simpa [cs.clsEq] using hNext⟩
  | _ =>
    have hEnt := ctx.entry
    rw [cs.tyEq, hVal] at hEnt
    simp [entryCells] at hEnt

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

/-- The code of one parameter binds it, leaving `ParamsAt` for the parameters after it, whose
code is lowered from there. -/
private theorem ParamsAt.step {d : StepHeadData} (inp : StepCallIn d) :
    ∃ step, ParamStepOut d step := by
  obtain ⟨index, clsOk⟩ := inp.at_.classOk
  rw [inp.tysEq, inp.classesEq] at clsOk
  obtain ⟨_, _, pc⟩ := paramClasses_cons_view clsOk
  obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
  have here :
    (paramView d.width d.entry.mem d.cls d.ty d.val (d.cur.words.take d.cls.wordCount)).represents =
      true := by
    have hRep := inp.at_.represents
    rw [inp.tysEq, inp.classesEq, inp.valsEq] at hRep
    simp only [argsView, Bool.and_eq_true] at hRep
    exact hRep.1
  have wcLe : d.cls.wordCount ≤ d.cur.words.length := by
    have hLen : (d.cur.words.take d.cls.wordCount).length = d.cls.wordCount := by
      have hv := here
      unfold paramView at hv
      split at hv <;>
        first
        | exact (congrArg List.length ‹_›).trans (by simp [‹d.cls = _›, ParamClass.wordCount])
        | cases hv
    simp only [List.length_take] at hLen
    omega
  have fitsA : d.cur.alloc.dataMax ≤ d.entry.flatFn.dataBytes :=
    Nat.le_trans
      (grows_lowerParams d.width d.entry.fn.body (d.ty :: d.tys) (d.cls :: d.classes) d.cur.slot
          d.count d.cur.alloc d.params d.after inp.lowered).size
      inp.fits
  have fitsRest :
    ∀ {a1 : Alloc} {rest : Params},
      lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + d.cls.wordCount) d.count
            a1 =
          .ok (rest, d.after) →
        a1.dataMax ≤ d.entry.flatFn.dataBytes :=
    fun {a1 rest} h =>
    Nat.le_trans
      (grows_lowerParams d.width d.entry.fn.body d.tys d.classes (d.cur.slot + d.cls.wordCount)
          d.count a1 rest d.after h).size
      inp.fits
  have ctx : StepHeadCtx d :=
    ⟨inp.tysEq, inp.classesEq, inp.valsEq, inp.at_, ⟨index, pc.headOk⟩, here, wcLe, fitsA, fitsRest,
      inp.lowered, inp.entry⟩
  rcases ofTy_class pc.headOk with ⟨hCls, hUnit⟩ | ⟨_, cw⟩ | ⟨hCls, _, cw⟩ | ⟨_, _, cr⟩ | ⟨_, _, cs⟩
  · exact ParamsAt.step_unit ctx hCls hUnit
  · exact ParamsAt.step_word ctx cw
  · exact ParamsAt.step_wide ctx hCls cw
  · exact ParamsAt.step_ref ctx cr
  · exact ParamsAt.step_slice ctx cs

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

/-- Entry cells, lowered parameter descriptors, and post-entry allocator for `Entry.Ok.paramsInv`.
This is data. -/
public structure ParamsInvSpec where
  /-- entry cells allocated for the parameters and targets -/
  cells : EntryCells
  /-- lowered parameter binding descriptors -/
  params : Params
  /-- allocator state after `lowerParams` -/
  after : Alloc

/-- Context for a recursive step of `ParamsAt.entry`. This is data. -/
private structure ParamsEntryCtx (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- current parameter cursor -/
  cur : ParamsCursor width
  /-- remaining parameter count -/
  count : Nat
  /-- target entry cells, lowered params, and post-entry allocator -/
  spec : ParamsInvSpec

/-- Preconditions for `ParamsAt.entry` and `ParamsAt.entry_nil`. This is proof-only evidence. -/
private structure ParamsEntryIn {width : Width} (c : ParamsEntryCtx width) : Prop where
  /-- cursor invariant -/
  at_ : ParamsAt c.entry c.cur
  /-- `lowerParams` succeeded with `(c.spec.params, c.spec.after)` -/
  lowered :
    lowerParams width c.entry.fn.body c.cur.tys c.cur.classes c.cur.slot c.count c.cur.alloc =
      .ok (c.spec.params, c.spec.after)
  /-- `entryCells` succeeded with `c.spec.cells` -/
  cellsOk : entryCells c.cur.tys c.cur.vals c.cur.nextLevel = some c.spec.cells
  /-- allocated data bytes fit within the function's data block -/
  fits : c.spec.after.dataMax ≤ c.entry.flatFn.dataBytes

/-- Base case of `ParamsAt.entry` when no parameters remain. -/
private theorem ParamsAt.entry_nil {width : Width} {c : ParamsEntryCtx width}
    (inp : ParamsEntryIn c) (hTys : c.cur.tys = []) :
    ParamsEntryOut c.entry c.cur c.spec.after c.spec.params c.spec.cells := by
  have lowered := inp.lowered
  have entry := inp.cellsOk
  rw [hTys] at lowered entry
  match hCls : c.cur.classes, hVals : c.cur.vals with
  | _ :: _, _ => simp [hCls, lowerParams] at lowered
  | [], _ :: _ => simp [hVals, entryCells] at entry
  | [], [] =>
    rw [hCls] at lowered
    rw [hVals] at entry
    obtain ⟨hPar, hAft⟩ := M.pure_ok.1 lowered
    have hEn : c.spec.cells = ⟨[], []⟩ := by
      simpa only [entryCells, Option.some.injEq] using entry.symm
    have hWords : c.cur.words = [] := by
      have rep := inp.at_.represents
      rw [hTys, hCls, hVals] at rep
      cases hw : c.cur.words with
      | nil => rfl
      | cons _ _ => simp [hw, argsView] at rep
    exact
      ⟨by simp [← hPar, hTys], fun _ h => by simp [← hPar] at h,
        ⟨c.cur.fst, by simpa [← hPar] using Reaches.skip c.cur.fst, by
          simpa only [← hPar, ← hAft, hEn, hWords, List.reverse_nil, List.nil_append,
            List.length_nil, Nat.add_zero] using inp.at_.inv⟩⟩

/-- The code of the parameters binds each of them, as `Inv.push` binds a variable. -/
private theorem ParamsAt.entry {width : Width} :
    ∀ {tys : List Ty} {c : ParamsEntryCtx width},
      c.cur.tys = tys →
        ParamsEntryIn c → ParamsEntryOut c.entry c.cur c.spec.after c.spec.params c.spec.cells
  | [], _, hTys, inp => ParamsAt.entry_nil inp hTys
  | ty :: tys, c, hTys, inp => by
    have lowered := inp.lowered
    have entry := inp.cellsOk
    rw [hTys] at lowered entry
    match hCls : c.cur.classes, hVals : c.cur.vals with
    | [], _ => simp [hCls, lowerParams] at lowered
    | _ :: _, [] => simp [hVals, entryCells] at entry
    | cls :: classes, val :: vals =>
      rw [hCls] at lowered
      rw [hVals] at entry
      obtain ⟨step, stepOut⟩ :=
        ParamsAt.step (d :=
          ⟨width, c.entry, c.cur, ty, tys, cls, classes, val, vals, c.count, c.spec.after,
            c.spec.cells, c.spec.params⟩)
          ⟨inp.at_, hTys, hCls, hVals, lowered, entry, inp.fits⟩
      have sub :=
        ParamsAt.entry (c :=
          ⟨c.entry,
            { tys, classes, vals, words := c.cur.words.drop cls.wordCount,
              slot := c.cur.slot + cls.wordCount,
              nextLevel := c.cur.nextLevel + step.preTargets.length, alloc := step.nextAlloc,
              scope := c.cur.scope.push step.var, st := c.cur.st.push step.paramVal,
              fst := step.fstNext },
            c.count, ⟨step.later, step.rest, c.spec.after⟩⟩)
          rfl ⟨stepOut.nextAt, stepOut.restOk, stepOut.laterOk, inp.fits⟩
      obtain ⟨fst', reachRest, inv⟩ := sub.reachesInv
      have hParamsEq : c.spec.params = _ := stepOut.paramsEq
      rw [hParamsEq]
      refine
        ⟨by simp only [hTys, List.map_cons, stepOut.varTy, sub.varTys], fun u hu =>
          (List.mem_cons.1 hu).elim (fun h => by simpa [h] using stepOut.varWritable)
            (sub.readOnly u),
          fst', stepOut.reach.seq reachRest, ?_⟩
      have hWcLe : cls.wordCount ≤ c.cur.words.length := stepOut.wcLe
      have hParamsList : c.spec.cells.params = _ := stepOut.paramsList
      rw [show
          c.cur.slot + cls.wordCount + (c.cur.words.drop cls.wordCount).length =
            c.cur.slot + c.cur.words.length
          by
          simp only [List.length_drop]
          omega] at inv
      simpa [Scope.push, State.push, hParamsList] using inv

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
  let cur : ParamsCursor width :=
    { tys := e.fn.sig.params, classes := e.conv.params, vals := e.vals,
      words := paramWords e.conv e.words, slot := e.hiddenCount, nextLevel := 0,
      alloc := { nextSlot := e.conv.argWords }, scope := e.scope,
      st := { cells := spec.cells.targets.reverse, world := e.world, steps := 0 }, fst := e.start }
  have at_ : ParamsAt e cur :=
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
  have out :=
    ParamsAt.entry (c := ⟨e, cur, e.fn.sig.params.length, spec⟩) rfl
      ⟨at_, req.lowered, req.entry, req.fits⟩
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
