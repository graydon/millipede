module

public import Millipede.Compile.LowerSimLet

/-!
# The entry of a lowered function

A call of a lowered function starts its body from the words and memory the caller passes. This
file builds the run of such a call and the relation `Inv` at the start of its body. The run's
cells below the parameters are the targets of the reference and slice parameters, at the spans
the caller passed, `targetCells`, and `Inv` holds of them alone at entry, `Entry.baseInv`. The
code `lowerParams` gives runs once for each parameter, and each parameter is then bound by
`Inv.push` as a `let` binds its variable, `Entry.paramsInv`. `wordToBytes_reaches` shows what the
code that writes a word's bytes does, which a parameter kept in the data block needs.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The targets of a call's references and slices -/

/-- The cells of the targets of the reference and slice parameters, in parameter order, at the
spans the call passes. -/
@[expose] public def targetCells : List Ty → List Val → List Span → List Cell
  | .ref _ target :: tys, _ :: vals, span :: spans =>
    ⟨target, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | .slice _ elem :: tys, .agg elems :: vals, span :: spans =>
    ⟨.arr elem elems.length, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | _ :: tys, _ :: vals, spans => targetCells tys vals spans
  | _, _, _ => []

/-- What a call shows of the target of one reference or slice parameter: its cell lies at the
span the caller passed, which holds the encoding of the target's value, a value of a type that
holds no reference, and ends below `2 ^ bits`. This is proof-only evidence. -/
public structure TargetOk (width : Width) (mem : Memory) (cell : Cell) (span : Span) (v : Val) : Prop where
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
      cell.ty.encode width v = some bytes ∧ holdsBytes mem span.addr bytes span.exclusive = true
  /-- the span ends below `2 ^ bits` -/
  fits : span.addr + span.len ≤ 2 ^ width.bits

/-- `TargetOk` of each cell, span and value of three lists of one length. -/
@[expose] public def TargetsOk (width : Width) (mem : Memory) : List Cell → List Span → List Val → Prop
  | [], [], [] => True
  | c :: cs, s :: ss, v :: vs => TargetOk width mem c s v ∧ TargetsOk width mem cs ss vs
  | _, _, _ => False

/-- A parameter not passed by reference passes no span. -/
private theorem paramView_span {width : Width} {mem : Memory} {cls : ParamClass} {ty : Ty} {v : Val}
    {words : List Nat} (h : ty.isByRef = false) :
    (paramView width mem cls ty v words).span = none := by
  unfold paramView;
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | cases h

/-- A parameter not passed by reference adds no cell to the targets. -/
private theorem targetCells_plain {width : Width} {mem : Memory} {cls : ParamClass} {ty : Ty}
    {tys : List Ty} {v : Val} {vals : List Val} {words : List Nat} (byRef : ty.isByRef = false)
    (spans : List Span) :
    targetCells (ty :: tys) (v :: vals)
        ((paramView width mem cls ty v words).span.toList ++ spans) =
      [] ++ targetCells tys vals spans := by
  rw [paramView_span byRef];
  cases ty with
  | ref
  | slice => cases byRef
  | _ => rfl

/-- A parameter not passed by reference adds its value to the parameters' values and no target. -/
private theorem entryCells_plain {ty : Ty} {tys : List Ty} {v : Val} {vals : List Val} {next : Nat}
    {en : EntryCells} (byRef : ty.isByRef = false)
    (h : entryCells (ty :: tys) (v :: vals) next = some en) :
    ∃ later, entryCells tys vals next = some later ∧ en = ⟨v :: later.params, later.targets⟩ := by
  cases ty <;> simp only [Ty.isByRef] at byRef
  case ref | slice => cases byRef
  all_goals
    obtain ⟨later, hl, rfl⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
    exact ⟨later, hl, rfl⟩

/-- A reference parameter adds its value as a target and a reference to its level. -/
public theorem entryCells_ref {ex : Bool} {target : Ty} {tys : List Ty} {v : Val} {vals : List Val}
    {next : Nat} {en : EntryCells}
    (h : entryCells (.ref ex target :: tys) (v :: vals) next = some en) :
    ∃ later,
      entryCells tys vals (next + 1) = some later ∧
        en = ⟨.ref ⟨next, []⟩ :: later.params, v :: later.targets⟩ := by
  obtain ⟨later, hl, rfl⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using h
  exact ⟨later, hl, rfl⟩

/-- A slice parameter adds its aggregate as a target and a slice to its level. -/
public theorem entryCells_slice {ex : Bool} {target : Ty} {tys : List Ty} {v : Val} {vals : List Val}
    {next : Nat} {en : EntryCells}
    (h : entryCells (.slice ex target :: tys) (v :: vals) next = some en) :
    ∃ elems later,
      v = .agg elems ∧
        entryCells tys vals (next + 1) = some later ∧
        en = ⟨.slice ⟨next, []⟩ 0 elems.length :: later.params, .agg elems :: later.targets⟩ := by
  cases v <;> simp only [entryCells, Option.map_eq_some_iff, reduceCtorEq] at h
  obtain ⟨later, hl, rfl⟩ := h; exact ⟨_, later, rfl, hl, rfl⟩

/-- Words that represent a parameter are as many as its class takes. -/
private theorem paramView_length {width : Width} {mem : Memory} {cls : ParamClass} {ty : Ty} {v : Val}
    {words : List Nat} (h : (paramView width mem cls ty v words).represents = true) :
    words.length = cls.wordCount := by
  unfold paramView at h;
  split at h <;>
    first
    | rfl
    | cases h

/-- The classes of a list of parameters are the first one's and then the others'. -/
public theorem paramClasses_cons {width : Width} {index : Nat} {ty : Ty} {tys : List Ty}
    {classes : List ParamClass} (h : paramClasses width index (ty :: tys) = .ok classes) :
    ∃ c cs,
      classes = c :: cs ∧
        ParamClass.ofTy width index ty = .ok c ∧ paramClasses width (index + 1) tys = .ok cs := by
  simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨c, hc, cs, hcs, rfl⟩ := h; exact ⟨c, cs, rfl, hc, hcs⟩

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
    obtain ⟨c, cs, rfl, hc, hcs⟩ := paramClasses_cons cls
    simp only [argsView, Bool.and_eq_true] at rep ⊢; obtain ⟨here, rest⟩ := rep
    cases byRef : ty.isByRef with
    | false =>
      obtain ⟨later, laterOk, rfl⟩ := entryCells_plain byRef entry
      rw [targetCells_plain byRef, paramView_span byRef];
      exact targets_ok (en := later) hcs rest laterOk
    | true =>
      cases ty <;> simp only [Ty.isByRef, ParamClass.ofTy, Bool.false_eq_true] at byRef hc
      · rename_i ex target; split at hc <;> cases hc; rename_i hnr
        obtain ⟨later, laterOk, rfl⟩ := entryCells_ref entry
        rcases words with _ | ⟨w, ws⟩; · simp [paramView, ParamClass.wordCount] at here
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
        split at here <;> try cases here
        next bytes henc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at here
          exact
            ⟨⟨rfl, rfl, by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using hnr,
                (Layout.roundTrip width _ _ _ henc).1, ⟨_, henc, here.1⟩, here.2⟩,
              targets_ok hcs rest laterOk⟩
      · rename_i ex elem; split at hc <;> cases hc; rename_i hnr
        obtain ⟨elems, later, rfl, laterOk, rfl⟩ := entryCells_slice entry
        rcases words with _ | ⟨addr, _ | ⟨len, ws⟩⟩ <;>
          try (simp [paramView, ParamClass.wordCount] at here; done)
        simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here ⊢
        split at here <;> try cases here
        next henc =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at here
          exact
            ⟨⟨rfl, rfl, by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using hnr,
                (Layout.roundTrip width _ _ _ henc).1, ⟨_, henc, here.1.2⟩, here.2⟩,
              targets_ok hcs rest laterOk⟩

/-- `TargetsOk` at each position of its lists, which have one length. -/
public theorem TargetsOk.get {width : Width} {mem : Memory} :
    ∀ {cs : List Cell} {ss : List Span} {vs : List Val},
      TargetsOk width mem cs ss vs →
        cs.length = vs.length ∧
          ss.length = vs.length ∧
          ∀ (k : Nat) (c : Cell),
            cs[k]? = some c → ∃ s v, ss[k]? = some s ∧ vs[k]? = some v ∧ TargetOk width mem c s v
  | [], [], [], _ => ⟨rfl, rfl, fun _ _ h => by simp at h⟩
  | c :: cs, s :: ss, v :: vs, ⟨here, rest⟩ => by
    obtain ⟨lc, ls, get⟩ := TargetsOk.get rest
    refine ⟨congrArg (· + 1) lc, congrArg (· + 1) ls, fun k c' h => ?_⟩
    cases k with
    | zero =>
      cases h; exact ⟨s, v, rfl, rfl, here⟩
    | succ k => exact get k c' h
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- A target's cell spans exactly the span its parameter passes. -/
public theorem TargetOk.span {width : Width} {mem : Memory} {c : Cell} {s : Span} {v : Val}
    (h : TargetOk width mem c s v) : c.span width = some s := by
  simp only [Cell.span, h.place, h.writable, ← h.len]

/-- Two spans of a list whose exclusive spans are apart are apart when either is exclusive. -/
private theorem exclusiveApart_get {spans : List Span} (apart : exclusiveApart spans = true) {i j : Nat}
    (ne : i ≠ j) {s t : Span} (hs : spans[i]? = some s) (ht : spans[j]? = some t)
    (either : (s.exclusive || t.exclusive) = true) : s.disjoint t = true := by
  simp only [exclusiveApart, List.all_eq_true, List.mem_range] at apart
  have := apart i (List.getElem?_eq_some_iff.1 hs).1 j (List.getElem?_eq_some_iff.1 ht).1
  simp only [List.getD_eq_getElem?_getD, hs, ht, Bool.or_eq_true] at this
  rcases this with h | h
  · cases hx : s.exclusive <;> cases hy : t.exclusive
    · simp only [hx, hy, Bool.false_or, Bool.false_eq_true] at either
    all_goals
      simp only [Option.getD_some, hx, hy, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, or_false, beq_iff_eq] at h
      exact absurd h ne
  · exact h

/-- The bytes of a target's span may be read, and written when the span is exclusive. -/
private theorem TargetOk.access {width : Width} {mem : Memory} {c : Cell} {s : Span} {v : Val}
    (h : TargetOk width mem c s v) :
    mem.readable s.addr s.len = true ∧ (s.exclusive = true → mem.writable s.addr s.len = true) := by
  obtain ⟨bytes, enc, held⟩ := h.holds; rw [h.len, ← (Layout.roundTrip width _ _ _ enc).1]
  simp only [holdsBytes, Bool.and_eq_true] at held
  cases hx : s.exclusive <;> simp only [hx, ↓reduceIte] at held
  · exact ⟨held.2, fun e => absurd (hx ▸ e) Bool.false_ne_true⟩
  · exact ⟨Memory.readable_of_writable held.2, fun _ => held.2⟩

/-- The cell at a level below the targets' count is a target's. -/
public theorem cellAt_targets {l r : List Cell} {k : Nat} (lt : k < r.length) :
    cellAt (l ++ r.reverse) k = r[k]? := by
  simp only [cellAt, List.length_append, List.length_reverse, show k < l.length + r.length by omega,
    ↓reduceIte, show l.length + r.length - 1 - k = l.length + (r.length - 1 - k) by omega,
    List.getElem?_append_right (by omega : l.length ≤ l.length + (r.length - 1 - k)),
    Nat.add_sub_cancel_left, List.getElem?_reverse (by omega : r.length - 1 - k < r.length)]
  congr 2; omega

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
@[expose] public def args : ArgsView :=
  argsView width e.mem e.conv.params e.fn.sig.params e.vals (paramWords e.conv e.words)

/-- What the call shows. -/
@[expose] public def view : CallView :=
  callView width e.fn.sig e.conv e.vals e.words e.mem

/-- The number of argument words of the hidden result pointer. -/
@[expose] public def hiddenCount : Nat :=
  match e.conv.result with
  | .hidden _ => 1
  | _ => 0

/-- The run of the call. -/
@[expose] public def run : Run width where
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
@[expose] public def scope : Scope :=
  { width, vars := [], inLoop := false, resultTy := e.fn.sig.result, result := e.conv.result,
    hiddenSlot := 0 }

/-- The Flat state at entry: the words in the first slots and the data block a new region. -/
@[expose] public def start : Flat.State width.bits where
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
  have h := ok.represents; simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1.1.1, h.1.1.2, fun span hs => by simpa [hs] using h.1.2, h.2, rfl⟩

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
    simp only [hw, List.length_nil, Convention.argWords, h] at len; omega
  | cons _
    _ =>
    simp only [Lower.hiddenSpan, h, run, hiddenCount, hw, List.headD_cons, ↓reduceIte]
    exact ⟨_, rfl, trivial⟩

/-- The targets' cells are the cells of the scope at entry. -/
private theorem cellsOf_scope :
    cellsOf e.run e.scope = (targetCells e.fn.sig.params e.vals e.args.spans).reverse := by
  simp [cellsOf, scope, run]

/-- At entry, with only the targets' cells in scope, `Inv` holds. -/
private theorem Ok.baseInv (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    Inv e.run e.scope { nextSlot := e.hiddenCount }
      { cells := en.targets.reverse, world := e.world, steps := 0 } e.start := by
  obtain ⟨-, -, hiddenOk, apart, spansEq⟩ := ok.parts; obtain ⟨lc, ls, get⟩ := (ok.targets hen).get
  generalize hcs : targetCells e.fn.sig.params e.vals e.args.spans = cs at lc get
  have cells : cellsOf e.run e.scope = cs.reverse := by rw [cellsOf_scope, hcs]
  have at_ :
    ∀ i c,
      (cellsOf e.run e.scope)[i]? = some c →
        ∃ s v,
          i < cs.length ∧
            e.args.spans[cs.length - 1 - i]? = some s ∧
            en.targets.reverse[i]? = some v ∧ TargetOk width e.mem c s v :=
    fun i c hc => by
    rw [cells] at hc; have hi : i < cs.length := by simpa using (List.getElem?_eq_some_iff.1 hc).1
    rw [List.getElem?_reverse hi] at hc; obtain ⟨s, v, hs, hv, tok⟩ := get (cs.length - 1 - i) c hc
    exact
      ⟨s, v, hi, hs, by
        rw [List.getElem?_reverse (by omega), ← lc]; exact hv, tok⟩
  have member :
    ∀ c ∈ cellsOf e.run e.scope,
      ∃ i s v,
        i < cs.length ∧ e.args.spans[cs.length - 1 - i]? = some s ∧ TargetOk width e.mem c s v :=
    fun c hc =>
    let ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc;
    let ⟨s, v, lti, hs, _, tok⟩ := at_ i c hi
    ⟨i, s, v, lti, hs, tok⟩
  have noSlots : (cellsOf e.run e.scope).flatMap Cell.slots = [] :=
    List.flatMap_eq_nil_iff.2 fun c hc => by
      obtain ⟨_, _, _, _, _, tok⟩ := member c hc; simp [Cell.slots, tok.place]
  have notFree :
    ∀ {addr len a : Nat},
      e.mem.readable addr len = true → addr ≤ a → a < addr + len → e.free a = false :=
    fun {addr len a} h lo hi => by
    simp only [Memory.readable, List.all_eq_true, List.mem_range] at h
    cases hf : e.free a; · rfl
    exact absurd (ok.free a hf) (by simpa [Nat.add_sub_cancel' lo] using h (a - addr) (by omega))
  have app :
    ∀ {k : Nat} {s : Span},
      e.args.spans[k]? = some s →
        (e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList)[k]? = some s :=
    fun h => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
  exact
    { runOk :=
        { coreWidth := ok.coreWidth, free := ok.free, block := ok.block,
          blockEnd := ok.blockEnd,
          targets := fun c hc s hs a ha => by
            obtain ⟨_, _, _, _, _, tok⟩ := member c (by simp [cellsOf, scope, hc])
            rw [tok.span] at hs; cases hs
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
            exact notFree tok.access.1 ha.1 ha.2 },
      cells :=
        ⟨by simp [cells, lc], fun i c v hc hv => by
          obtain ⟨s, v', _, _, hv', tok⟩ := at_ i c hc; rw [hv'] at hv; cases hv
          obtain ⟨enc, encOk, held⟩ := tok.holds
          simp only [holdsBytes, Bool.and_eq_true, beq_iff_eq] at held; unfold Holds; rw [tok.place]
          exact
            ⟨enc, Ty.encodeIn_eq width _ _ tok.noRef _ ▸ encOk, by
              simpa [Memory.readBytes, start] using held.1⟩⟩
      slots := by
        rw [noSlots]; exact List.nodup_nil
      allocated :=
        { slots := by simp [noSlots]
          hidden := fun n hn => by
            cases hres : e.conv.result <;> simp [hiddenSlots, hiddenCount, scope, hres] at hn ⊢
            subst hn; decide
          data := fun v hv => by simp [scope] at hv, top := Nat.le_refl _ }
      apart := fun i j ne s t hs ht either => by
        obtain ⟨c, hc, cs'⟩ := Option.bind_eq_some_iff.1 hs;
        obtain ⟨d, hd, ds⟩ := Option.bind_eq_some_iff.1 ht
        obtain ⟨s', _, lti, hs', _, tok⟩ := at_ i c hc;
        obtain ⟨t', _, ltj, ht', _, tok'⟩ := at_ j d hd
        rw [tok.span] at cs'; rw [tok'.span] at ds; cases cs'; cases ds
        exact
          exclusiveApart_get apart (i := cs.length - 1 - i) (j := cs.length - 1 - j) (by omega)
            (app hs') (app ht') either
      spans := fun c hc s hs => by
        obtain ⟨_, s', v, _, hs', tok⟩ := member c hc;
        obtain rfl := Option.some.inj (tok.span.symm.trans hs)
        exact
          ⟨tok.fits, access_cons.1 tok.access.1, fun w =>
            ⟨access_cons.2 (tok.access.2 (tok.writable ▸ w)), fun a ha =>
              .inr
                ⟨s', by
                  simp only [run, spansEq, List.mem_append, List.mem_of_getElem? hs', true_or],
                  tok.writable ▸ w, ha⟩⟩⟩
      hiddenBuf := fun bytes h => by
        obtain ⟨-, -, hs⟩ := ok.hiddenSpan h; obtain ⟨writable, fits⟩ := hiddenOk _ hs
        exact
          ⟨fits, access_cons.2 writable, fun a lo hi =>
            ⟨notFree (Memory.readable_of_writable writable) lo hi,
              ⟨⟨e.run.hidden, bytes, true⟩, by
                show _ ∈ e.view.spans; rw [spansEq, hs]; simp, rfl, by
                simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨lo, hi⟩⟩⟩,
            fun c hc s' hs' => by
            obtain ⟨i, _, _, lt, hidx, tok⟩ := member c hc; rw [tok.span] at hs'; cases hs'
            exact
              exclusiveApart_get apart (i := cs.length - 1 - i) (j := e.args.spans.length)
                (by omega) (app hidx) (by simp [hs]) (by simp)⟩
      dataAddr := rfl, regions := rfl, untouched := fun _ _ _ => rfl, world := rfl,
      cost := by simp [start], scopeWidth := rfl
      hidden := fun n hn => by
        simp only [hiddenSlots] at hn; split at hn <;> simp at hn
        obtain ⟨_, words, -⟩ := ok.hiddenSpan ‹_›; simp [hn, start, Flat.Frame.entry, words, scope]
      refsDown :=
        pointsDown_iff.2 fun i v hv => by
          obtain ⟨s, v', -, -, hv', tok⟩ :=
            at_ i _
              (List.getElem?_eq_getElem
                (by simpa [cells, lc] using (List.getElem?_eq_some_iff.1 hv).1))
          rw [hv] at hv'; cases hv'
          exact
            tok.holds.elim fun _ h =>
              Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
                (Borrow.NoAlias.encode_refFree width _ _ _ h.1) }

end Entry

/-! ## The parameters -/

/-- Where the code of the parameters stands before the parameters `tys` of classes `classes`, with
values `vals` and words `words`, the first word in slot `slot`, and their targets' cells at the
levels from `next`: the parameters before are bound, `Inv` holds with the slots from `slot` not
yet in use, and those slots hold the words. This is proof-only evidence. -/
public structure ParamsAt {width : Width} (e : Entry width) (tys : List Ty) (classes : List ParamClass)
    (vals : List Val) (words : List Nat) (slot next : Nat) (a : Alloc) (scope : Scope) (st : State)
    (fst : Flat.State width.bits) : Prop where
  /-- the states are related -/
  inv : Inv e.run scope { a with nextSlot := slot } st fst
  /-- the classes are the types' -/
  classOk : ∃ index, paramClasses width index tys = .ok classes
  /-- the words and the caller's memory represent the values -/
  represents : (argsView width e.mem classes tys vals words).represents = true
  /-- the slots from `slot` hold the words -/
  held :
    ∀ (j : Nat) (h : j < words.length),
      fst.frame.slots (slot + j) = BitVec.ofNat width.bits words[j]
  /-- the words fit in a machine word -/
  small : ∀ w ∈ words, w < 2 ^ width.bits
  /-- the words' slots were allocated before -/
  below : slot + words.length ≤ a.nextSlot
  /-- the targets' cells are at the levels from `next` -/
  targets :
    ∀ (k : Nat) (c : Cell),
      (targetCells tys vals (argsView width e.mem classes tys vals words).spans)[k]? = some c →
        cellAt (cellsOf e.run scope) (next + k) = some c

/-- What binding one parameter of `wc` words leaves after its code: `Inv` before it is bound, a
new home that holds its value, which points below its cell, and the slots of the words after it
kept. This is proof-only evidence. -/
public structure Bound {width : Width} (e : Entry width) (scope : Scope) (slot wc : Nat) (a a₁ : Alloc)
    (st : State) (fst fst₁ : Flat.State width.bits) (nv : Var) (pv : Val) : Prop where
  /-- the states are related -/
  inv : Inv e.run scope { a with nextSlot := slot } st fst₁
  /-- the parameter's home is new -/
  home : FreshHome e.run { a with nextSlot := slot } { a₁ with nextSlot := slot + wc } nv
  /-- the home holds the parameter's value -/
  holds : Holds width (homeIn e.run scope) fst₁ (varCell width e.dataAddr nv) pv
  /-- the value points below its cell -/
  below : Borrow.NoAlias.pointsBelow st.cells.length pv = true
  /-- the words after the parameter's keep their slots -/
  slots : ∀ n, slot + wc ≤ n → n < a.nextSlot → fst₁.frame.slots n = fst.frame.slots n

/-- Binding a parameter moves `ParamsAt` to the parameters after it. -/
public theorem ParamsAt.next {width : Width} {e : Entry width} {ty : Ty} {tys : List Ty} {cls : ParamClass}
    {classes : List ParamClass} {v pv : Val} {vals : List Val} {words : List Nat} {slot next : Nat}
    {a a₁ : Alloc} {scope : Scope} {st : State} {fst fst₁ : Flat.State width.bits} {nv : Var}
    {pre : List Cell}
    (at_ : ParamsAt e (ty :: tys) (cls :: classes) (v :: vals) words slot next a scope st fst)
    (bound : Bound e scope slot cls.wordCount a a₁ st fst fst₁ nv pv)
    (wcLe : cls.wordCount ≤ words.length) (grows : a.nextSlot ≤ a₁.nextSlot)
    (shift :
      ∀ spans,
        targetCells (ty :: tys) (v :: vals)
            ((paramView width e.mem cls ty v (words.take cls.wordCount)).span.toList ++ spans) =
          pre ++ targetCells tys vals spans) :
    ParamsAt e tys classes vals (words.drop cls.wordCount) (slot + cls.wordCount)
      (next + pre.length) a₁ (scope.push nv) (st.push pv) fst₁ := by
  obtain ⟨inv, ⟨index, cls'⟩, rep, held, small, below, targets⟩ := at_
  obtain ⟨_, _, ⟨⟩, -, hcs⟩ := paramClasses_cons cls'
  simp only [argsView, Bool.and_eq_true] at rep targets
  have down : Borrow.NoAlias.pointsDown (st.push pv) = true :=
    pointsDown_iff.2 fun i w h => by
      have hdown := pointsDown_iff.1 inv.refsDown
      cases i with
      | zero =>
        simp only [State.push, List.getElem?_cons_zero, Option.some.injEq] at h; rw [← h];
        exact bound.below
      | succ
        i =>
        simp only [State.push, List.length_cons, List.getElem?_cons_succ, Nat.add_sub_cancel] at h ⊢
        rw [Nat.add_comm i 1, ← Nat.sub_sub]; exact hdown i w h
  refine
    ⟨bound.inv.push bound.home bound.holds down, ⟨_, hcs⟩, rep.2, fun j h => ?_, fun w h =>
      small w (List.mem_of_mem_drop h), by
      simp only [List.length_drop]; omega, fun k c h => ?_⟩
  · simp only [List.length_drop] at h
    rw [Nat.add_assoc, bound.slots _ (by omega) (by omega), held _ (by omega), List.getElem_drop]
  · have whole :=
      targets (pre.length + k) c
        (by
          rw [shift, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h)
    rw [cellsOf_push, Nat.add_assoc,
      cellAt_cons _
        (by
          unfold cellAt at whole;
          split at whole <;>
            first
            | exact Nat.le_refl _
            | omega
            | cases whole)]
    exact whole

/-- A parameter kept in its own slots, which are the slots from its first word's, has a new
home and allocates nothing. -/
private theorem FreshHome.ofSlots {width : Width} {run : Run width} {a : Alloc} {slot wc : Nat} {nv : Var}
    (fits : a.dataMax ≤ run.dataBytes)
    (slots : ∀ n ∈ (varCell width run.dataAddr nv).slots, slot ≤ n ∧ n < slot + wc)
    (notFrame : ∀ off, nv.home ≠ .frame off) :
    FreshHome run { a with nextSlot := slot } { a with nextSlot := slot + wc } nv :=
  ⟨⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩, fits, slots,
    fun off h => absurd h (notFrame off)⟩

/-- A parameter passed in one word and kept in the data block, of a type of at most a word that
holds no reference, is bound by its code, which gives it a home in new bytes of the data block as
`letHome` gives a `let`'s variable one, and stores there the word's low bytes, which encode its
value. This leaves `ParamsAt` for the parameters after it. -/
public theorem ParamsAt.frame {width : Width} {e : Entry width} {ty : Ty} {tys : List Ty} {b : Nat}
    {classes : List ParamClass} {v : Val} {vals : List Val} {words : List Nat} {slot next off : Nat}
    {a a₁ a₂ : Alloc} {scope : Scope} {st : State} {fst : Flat.State width.bits} {store : Flat.Stmt}
    (at_ : ParamsAt e (ty :: tys) (.word b :: classes) (v :: vals) words slot next a scope st fst)
    (sized : b = ty.size width) (small : ty.size width ≤ width.bytes) (noRef : Ty.holdsRef ty = false)
    (byRef : ty.isByRef = false) (notUnit : ty ≠ .unit)
    (alloc : allocData width ty a = .ok (off, a₁))
    (write :
      wordToBytes width.bytes b (.slot slot) a₁.nextSlot 0 { a₁ with nextSlot := a₁.nextSlot + 1 } =
        .ok (store, a₂))
    (fits : a₂.dataMax ≤ e.flatFn.dataBytes) :
    ∃ fst₁,
      Reaches e.flat (seqs [.frameAddr a₁.nextSlot off, store]) fst fst₁ ∧
        ParamsAt e tys classes vals (words.drop 1) (slot + 1) (next + ([] : List Cell).length) a₂
          (scope.push ⟨ty, .frame off, false⟩) (st.push v) fst₁ := by
  subst sized
  have here := (Bool.and_eq_true _ _ ▸ at_.represents).1
  obtain _ | ⟨w, ws⟩ := words; · simpa [ParamClass.wordCount] using paramView_length here
  obtain ⟨bytes, enc, rep⟩ :
    ∃ bytes,
      ty.encode width v = some bytes ∧ w % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes :=
    by
    simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
    split at here <;> try cases here
    exact ⟨_, ‹_›, by simpa [← (Layout.roundTrip width _ _ _ ‹_›).1] using here⟩
  have word : fst.frame.slots slot = BitVec.ofNat width.bits w := at_.held 0 (by simp)
  have wSmall := at_.small w (by simp)
  have len := (Layout.roundTrip width _ _ _ enc).1
  have slotBelow : slot < a.nextSlot := by
    have := at_.below; simp at this; omega
  have g₂ := grows_wordToBytes _ _ _ _ _ _ _ _ write
  have invA : Inv e.run scope a st fst :=
    at_.inv.realloc
      (at_.inv.allocated.grow
        ⟨Nat.le_of_lt slotBelow, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans g₂.size fits
  obtain ⟨fstQ, reachQ, freshQ, home⟩ :=
    letHome invA (nv := ⟨ty, .frame off, false⟩)
      (.frame off a₁
        (fun _ _ h => by
          subst h; simp [Ty.isByRef] at byRef)
        notUnit
        (by
          rw [at_.inv.scopeWidth]; exact alloc))
      fitsQ
  have gH := (home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have ready :
    StoreReady e.run scope { a₁ with nextSlot := a₁.nextSlot + 1 } st fstQ ty
      (.mem a₁.nextSlot 0) :=
    ⟨(freshQ.inv invA).realloc (invA.allocated.grow gH), home.dest, fitsQ⟩
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have write' :
      wordToBytes (width.bits / 8) (Ty.size width ty) (.slot slot) a₁.nextSlot 0
          { a₁ with nextSlot := a₁.nextSlot + 1 } =
        .ok (store, a₂) := by
    simpa [wb] using write
  obtain ⟨fst', reach, fresh⟩ :=
    wordToBytes_reaches (ctx := e.flat) write'
      { bits := width.valid, small, dstBelow := by simp,
        wordBelow := fun n h => by
          cases h; have := gH.slots; omega
        fits := by
          rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
          · have := (fstQ.frame.slots a₁.nextSlot).isLt; simp [zero]; omega
          · exact (DestOk.room ready pos).1
        writable := by
          rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
          · simp [zero, Memory.writable]
          · exact (DestOk.room ready pos).2 }
  rw [show (Flat.Operand.slot slot).eval fstQ.frame = BitVec.ofNat width.bits w by
      simp [freshQ.slots slot slotBelow, word],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt wSmall, ← len, ←
    natBytes_bytesToNat (Memory.natBytes w bytes.length), Layout.bytesToNat_natBytes,
    Memory.natBytes_length,
    show (256 : Nat) ^ bytes.length = 2 ^ (8 * bytes.length) by rw [Nat.pow_mul], rep,
    natBytes_bytesToNat] at fresh
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh ready
      ⟨bytes, Ty.encodeIn_eq width _ _ noRef _ ▸ enc, by simpa [effectiveAddr] using fresh⟩
  obtain ⟨⟨-, top, size, fit, align, work⟩, fitsH, -, bytesH⟩ := home.fresh a₂ g₂ fits
  refine
    ⟨fst', reachQ.seqs_cons reach,
      at_.next (cls := .word (ty.size width))
        ⟨invS.realloc at_.inv.allocated,
          ⟨⟨by simp, top, size, fit, align, work⟩, fitsH, by simp [varCell, Cell.slots], bytesH⟩,
          home.holds _ fst' v (by simp [destReads, fresh.slots a₁.nextSlot (by simp)])
            (fun h => absurd h notUnit) holdsS,
          Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _
            (Borrow.NoAlias.encode_refFree width _ _ _ enc),
          fun n _ hi => by rw [fresh.slots n (Nat.lt_of_lt_of_le hi gH.slots), freshQ.slots n hi]⟩
        (by simp [ParamClass.wordCount]) (Nat.le_trans gH.slots g₂.slots) (targetCells_plain byRef)⟩

private theorem lowerParams_frame_ok {width : Width} {body : Exp} {ty : Ty} {tys : List Ty}
    {b : Nat} {classes : List ParamClass} {slot count : Nat} {a a' : Alloc} {params : Params}
    (h :
      (do
            let off ← allocData width ty
            let t ← freshSlot
            let store ← wordToBytes width.bytes b (.slot slot) t 0
            let nv : Var := ⟨ty, .frame off, false⟩
            let rest ← lowerParams width body tys classes (slot + 1) count
            pure ⟨nv :: rest.vars, .seq (seqs [.frameAddr t off, store]) rest.entry⟩ : M Params)
          a =
        .ok (params, a')) :
    ∃ off a₁ store a₂ rest,
      allocData width ty a = .ok (off, a₁) ∧
        wordToBytes width.bytes b (.slot slot) a₁.nextSlot 0 { a₁ with nextSlot := a₁.nextSlot + 1 } =
          .ok (store, a₂) ∧
        lowerParams width body tys classes (slot + 1) count a₂ = .ok (rest, a') ∧
        params =
          ⟨⟨ty, .frame off, false⟩ :: rest.vars,
            .seq (seqs [.frameAddr a₁.nextSlot off, store]) rest.entry⟩ := by
  obtain ⟨off, a₁, alloc, t, a₂, ⟨rfl, rfl⟩, store, a₃, write, rest, _, restOk, rfl, rfl⟩ := by
    simpa only [M.bind_ok, M.pure_ok, freshSlot_ok] using h
  exact ⟨off, a₁, store, a₃, rest, alloc, write, restOk, rfl⟩

/-- A wide scalar parameter passed in two 32-bit words and kept in the data block is bound by
its code, which stores the low and high words there. -/
private theorem ParamsAt.frameWide {width : Width} {e : Entry width} {s : Scalar} {tys : List Ty}
    {classes : List ParamClass} {v : Val} {vals : List Val} {words : List Nat} {slot next off : Nat}
    {a a₁ a₂ a₃ : Alloc} {scope : Scope} {st : State} {fst : Flat.State width.bits}
    {s1 s2 : Flat.Stmt}
    (at_ : ParamsAt e (.scalar s :: tys) (.wide :: classes) (v :: vals) words slot next a scope st fst)
    (wide : width.bytes < s.bytes width)
    (alloc : allocData width (.scalar s) a = .ok (off, a₁))
    (w1 :
      wordToBytes width.bytes width.bytes (.slot slot) a₁.nextSlot 0
          { a₁ with nextSlot := a₁.nextSlot + 1 } =
        .ok (s1, a₂))
    (w2 :
      wordToBytes width.bytes width.bytes (.slot (slot + 1)) a₁.nextSlot width.bytes a₂ =
        .ok (s2, a₃))
    (fits : a₃.dataMax ≤ e.flatFn.dataBytes) :
    ∃ fst₁,
      Reaches e.flat (seqs [.frameAddr a₁.nextSlot off, s1, s2]) fst fst₁ ∧
        ParamsAt e tys classes vals (words.drop 2) (slot + 2) (next + ([] : List Cell).length) a₃
          (scope.push ⟨.scalar s, .frame off, false⟩) (st.push v) fst₁ := by
  have hw32 : width = .w32 := by
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · have := (Scalar.bytes_le width s).2.2
        have : width.bytes = 8 := by simp [Width.bytes, h]
        omega
    cases width; subst h32; rfl
  subst hw32
  have sBytes : s.bytes .w32 = 8 := by
    cases s <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32] at wide ⊢
  have here := (Bool.and_eq_true _ _ ▸ at_.represents).1
  rcases words with _ | ⟨wLo, _ | ⟨wHi, ws⟩⟩
  · simp [ParamClass.wordCount, paramView] at here
  · simp [ParamClass.wordCount, paramView] at here
  have hs64 : s = .u64 ∨ s = .i64 := by
    cases s <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32] at wide ⊢
  obtain ⟨n, rfl, nLt, repLo, repHi⟩ :
      ∃ n,
        v = .scalar s n ∧
          n < s.size .w32 ∧
            wLo % 2 ^ 32 = n % 2 ^ 32 ∧ wHi % 2 ^ 32 = n / 2 ^ 32 := by
    simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
    cases v <;> simp [Ty.encode] at here
    rename_i s' n
    by_cases ok : s = s' ∧ n < s.size .w32
    · obtain ⟨rfl, lt⟩ := ok
      have hcut :
          Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 =
            Memory.natBytes n 8 := by
        rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4),
          show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add n 4 4]
      rcases hs64 with rfl | rfl <;>
        simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32, Scalar.size] at lt here
      all_goals
        simp only [lt, Memory.natBytes_length] at here
        rw [← hcut] at here
        simp [List.take_left', List.drop_left', Memory.natBytes_length, Layout.bytesToNat_natBytes] at here
        exact ⟨n, rfl, by simpa [Scalar.size, sBytes] using lt, here.1,
          by simpa [Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using here.2⟩
    · simp [ok, Ty.encode, sBytes] at here
  have wordLo : fst.frame.slots slot = BitVec.ofNat Width.w32.bits wLo := at_.held 0 (by simp)
  have wordHi : fst.frame.slots (slot + 1) = BitVec.ofNat Width.w32.bits wHi := at_.held 1 (by simp)
  have wLoSmall := at_.small wLo (by simp)
  have wHiSmall := at_.small wHi (by simp)
  have wLo32 : wLo < 2 ^ 32 := by simpa [Width.bits, Width.w32] using wLoSmall
  have wHi32 : wHi < 2 ^ 32 := by simpa [Width.bits, Width.w32] using wHiSmall
  have slotBelow : slot + 1 < a.nextSlot := by
    have := at_.below; simp at this; omega
  have g₀ := grows_allocData _ _ _ _ _ alloc
  have g₁ := grows_wordToBytes _ _ _ _ _ _ _ _ w1
  have g₂ := grows_wordToBytes _ _ _ _ _ _ _ _ w2
  have g₁₂ := g₁.trans g₂
  have invA : Inv e.run scope a st fst :=
    at_.inv.realloc
      (at_.inv.allocated.grow
        ⟨Nat.le_of_lt (Nat.lt_of_succ_lt slotBelow), Nat.le_refl _, Nat.le_refl _, id,
          Nat.le_refl _, Nat.le_refl _⟩)
  have fitsQ := Nat.le_trans g₁₂.size fits
  obtain ⟨fstQ, reachQ, freshQ, home⟩ :=
    letHome invA (nv := ⟨.scalar s, .frame off, false⟩)
      (.frame off a₁ (by simp) (by simp) (by rw [at_.inv.scopeWidth]; exact alloc))
      fitsQ
  have gH := (home.fresh _ (Alloc.Grows.refl _) fitsQ).grows
  have ready :
    StoreReady e.run scope { a₁ with nextSlot := a₁.nextSlot + 1 } st fstQ (.scalar s)
      (.mem a₁.nextSlot 0) :=
    ⟨(freshQ.inv invA).realloc (invA.allocated.grow gH), home.dest, fitsQ⟩
  have room := DestOk.room ready (by simp [Ty.size, Ty.shape, sBytes])
  have hroom : (fstQ.frame.slots a₁.nextSlot).toNat + 8 ≤ 2 ^ 32 := by
    have h1 := room.1
    simp only [Ty.size, Ty.shape, sBytes, effectiveAddr, Nat.add_zero] at h1
    change (fstQ.frame.slots a₁.nextSlot).toNat + 8 ≤ 2 ^ 32 at h1
    exact h1
  have wb : Width.w32.bytes = 4 := rfl
  have w1' :
      wordToBytes 4 4 (.slot slot) a₁.nextSlot 0 { a₁ with nextSlot := a₁.nextSlot + 1 } =
        .ok (s1, a₂) := by
    simpa [wb] using w1
  have w2' :
      wordToBytes 4 4 (.slot (slot + 1)) a₁.nextSlot 4 a₂ = .ok (s2, a₃) := by
    simpa [wb] using w2
  have g₁s : a₁.nextSlot + 1 ≤ a₂.nextSlot := g₁.slots
  obtain ⟨fst₁, reach1, fresh1⟩ :=
    wordToBytes_reaches (ctx := e.flat) w1'
      { bits := Or.inl rfl, small := by decide,
        dstBelow := by dsimp; omega,
        wordBelow := fun _ h => by cases h; dsimp; have := g₀.slots; omega,
        fits := by change (fstQ.frame.slots a₁.nextSlot).toNat + 0 + 4 ≤ 2 ^ 32; omega,
        writable := by
          simpa [effectiveAddr] using
            writable_within room.2 (start := 0) (len := 4)
              (by simp [Ty.size, Ty.shape, sBytes]) }
  have addr1 : fst₁.frame.slots a₁.nextSlot = fstQ.frame.slots a₁.nextSlot :=
    fresh1.slots a₁.nextSlot (by dsimp; omega)
  have slotHi1 : fst₁.frame.slots (slot + 1) = fstQ.frame.slots (slot + 1) :=
    fresh1.slots (slot + 1) (by dsimp; have := g₀.slots; omega)
  obtain ⟨fst₂, reach2, fresh2⟩ :=
    wordToBytes_reaches (ctx := e.flat) w2'
      { bits := Or.inl rfl, small := by decide,
        dstBelow := by omega,
        wordBelow := fun _ h => by cases h; have := g₀.slots; omega,
        fits := by rw [addr1]; change (fstQ.frame.slots a₁.nextSlot).toNat + 4 + 4 ≤ 2 ^ 32; omega,
        writable := by
          rw [addr1, fresh1.mem, writable_writeBytes]
          have hw := writable_within room.2 (start := 4) (len := 4)
            (by simp [Ty.size, Ty.shape, sBytes])
          simp only [effectiveAddr, Nat.add_zero] at hw
          exact hw }
  have hmem₂ :
      fst₂.mem =
        fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots a₁.nextSlot) 0)
          (Memory.natBytes n 8) := by
    have hlo : (Flat.Operand.slot slot).eval fstQ.frame = BitVec.ofNat Width.w32.bits wLo := by
      simp [Flat.Operand.eval, freshQ.slots slot (by omega), wordLo]
    have hhi :
        (Flat.Operand.slot (slot + 1)).eval fst₁.frame = BitVec.ofNat Width.w32.bits wHi := by
      simp [Flat.Operand.eval, slotHi1, freshQ.slots (slot + 1) (by omega), wordHi]
    have h1 :
        fst₁.mem =
          fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots a₁.nextSlot) 0)
            (Memory.natBytes (n % 2 ^ 32) 4) := by
      rw [fresh1.mem, hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wLoSmall]
      rw [← natBytes_bytesToNat (Memory.natBytes wLo 4), Layout.bytesToNat_natBytes,
        Memory.natBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, repLo]
      simp only [effectiveAddr, BitVec.add_zero]; rfl
    have h2 :
        fst₂.mem =
          fst₁.mem.writeBytes (effectiveAddr (fstQ.frame.slots a₁.nextSlot) 0 + 4)
            (Memory.natBytes (n / 2 ^ 32) 4) := by
      rw [fresh2.mem, addr1, hhi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wHiSmall]
      rw [← natBytes_bytesToNat (Memory.natBytes wHi 4), Layout.bytesToNat_natBytes,
        Memory.natBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, repHi]
      simp only [effectiveAddr, BitVec.add_zero]
    have hcut : Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 =
        Memory.natBytes n 8 := by
      rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4),
        show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add n 4 4]
    rw [h2, h1,
      show effectiveAddr (fstQ.frame.slots a₁.nextSlot) 0 + 4 =
          effectiveAddr (fstQ.frame.slots a₁.nextSlot) 0 +
            (Memory.natBytes (n % 2 ^ 32) 4).length from by
        simp [Memory.natBytes_length],
      writeBytes_append, hcut]
  have fresh12 :
      OnlyFresh { a₁ with nextSlot := a₁.nextSlot + 1 }
        { fstQ with
          mem :=
            fstQ.mem.writeBytes (effectiveAddr (fstQ.frame.slots a₁.nextSlot) 0)
              (Memory.natBytes n 8) }
        fst₂ :=
    { slots := fun m hm => by
        dsimp at hm
        rw [fresh2.slots m (by omega), fresh1.slots m (by dsimp; omega)]
      dataAddr := by rw [fresh2.dataAddr, fresh1.dataAddr]
      mem := hmem₂
      world := by rw [fresh2.world, fresh1.world]
      cost := by rw [fresh2.cost, fresh1.cost] }
  obtain ⟨-, invS, holdsS⟩ :=
    stored_fresh ready (v := .scalar s n)
      ⟨Memory.natBytes n 8, by
        rcases hs64 with rfl | rfl <;>
          simpa [Ty.encodeIn, Ty.encode, Scalar.size, sBytes] using nLt,
        fresh12⟩
  obtain ⟨⟨-, top, size, fit, align, work⟩, fitsH, -, bytesH⟩ := home.fresh a₃ g₁₂ fits
  have sameAddr : fst₂.frame.slots a₁.nextSlot = fstQ.frame.slots a₁.nextSlot := by
    rw [fresh2.slots a₁.nextSlot (by omega), addr1]
  refine
    ⟨fst₂, reachQ.seqs_cons (reach1.seqs_cons reach2),
      at_.next (cls := .wide)
        ⟨invS.realloc at_.inv.allocated,
          ⟨⟨by simp, top, size, fit, align, work⟩, fitsH, by simp [varCell, Cell.slots], bytesH⟩,
          home.holds _ fst₂ (.scalar s n) (by simp [destReads, sameAddr]) nofun holdsS,
          by simp [Borrow.NoAlias.pointsBelow],
          fun m _ hi => by
            rw [fresh2.slots m (by have := g₀.slots; omega),
              fresh1.slots m (by dsimp; have := g₀.slots; omega), freshQ.slots m hi]⟩
        (by simp [ParamClass.wordCount]) (Nat.le_trans gH.slots g₁₂.slots)
        (targetCells_plain rfl)⟩

private theorem lowerParams_frameWide_ok {width : Width} {body : Exp} {s : Scalar} {tys : List Ty}
    {classes : List ParamClass} {slot count : Nat} {a a' : Alloc} {params : Params}
    (h :
      (do
            let off ← allocData width (.scalar s)
            let t ← freshSlot
            let s1 ← wordToBytes width.bytes width.bytes (.slot slot) t 0
            let s2 ← wordToBytes width.bytes width.bytes (.slot (slot + 1)) t width.bytes
            let nv : Var := ⟨.scalar s, .frame off, false⟩
            let rest ← lowerParams width body tys classes (slot + 2) count
            pure ⟨nv :: rest.vars, .seq (seqs [.frameAddr t off, s1, s2]) rest.entry⟩ : M Params)
          a =
        .ok (params, a')) :
    ∃ off a₁ s1 a₂ s2 a₃ rest,
      allocData width (.scalar s) a = .ok (off, a₁) ∧
        wordToBytes width.bytes width.bytes (.slot slot) a₁.nextSlot 0
            { a₁ with nextSlot := a₁.nextSlot + 1 } =
          .ok (s1, a₂) ∧
        wordToBytes width.bytes width.bytes (.slot (slot + 1)) a₁.nextSlot width.bytes a₂ =
          .ok (s2, a₃) ∧
        lowerParams width body tys classes (slot + 2) count a₃ = .ok (rest, a') ∧
        params =
          ⟨⟨.scalar s, .frame off, false⟩ :: rest.vars,
            .seq (seqs [.frameAddr a₁.nextSlot off, s1, s2]) rest.entry⟩ := by
  obtain
      ⟨off, a₁, alloc, t, a₂, ⟨rfl, rfl⟩, s1, a₃, w1, s2, a₄, w2, rest, _, restOk, rfl, rfl⟩ :=
    by simpa only [M.bind_ok, M.pure_ok, freshSlot_ok] using h
  exact ⟨off, a₁, s1, a₃, s2, a₄, rest, alloc, w1, w2, restOk, rfl⟩

/-- The code of one parameter binds it, leaving `ParamsAt` for the parameters after it, whose
code is lowered from there. -/
public theorem ParamsAt.step {width : Width} {e : Entry width} {ty : Ty} {tys : List Ty} {cls : ParamClass}
    {classes : List ParamClass} {v : Val} {vals : List Val} {words : List Nat}
    {slot next count : Nat} {a a' : Alloc} {scope : Scope} {st : State}
    {fst : Flat.State width.bits} {en : EntryCells} {params : Params}
    (at_ : ParamsAt e (ty :: tys) (cls :: classes) (v :: vals) words slot next a scope st fst)
    (lowered :
      lowerParams width e.fn.body (ty :: tys) (cls :: classes) slot count a = .ok (params, a'))
    (entry : entryCells (ty :: tys) (v :: vals) next = some en)
    (fits : a'.dataMax ≤ e.flatFn.dataBytes) :
    ∃ (nv : Var) (code : Flat.Stmt) (rest : Params) (a₁ : Alloc),
      params = ⟨nv :: rest.vars, .seq code rest.entry⟩ ∧
        lowerParams width e.fn.body tys classes (slot + cls.wordCount) count a₁ = .ok (rest, a') ∧
        cls.wordCount ≤ words.length ∧
        nv.ty = ty ∧
        nv.writable = false ∧
        ∃ (fst₁ : Flat.State width.bits) (pv : Val) (pre : List Cell) (later : EntryCells),
          Reaches e.flat code fst fst₁ ∧
            entryCells tys vals (next + pre.length) = some later ∧
            en.params = pv :: later.params ∧
            ParamsAt e tys classes vals (words.drop cls.wordCount) (slot + cls.wordCount)
              (next + pre.length) a₁ (scope.push nv) (st.push pv) fst₁ := by
  -- the class is the type's, and the parameter takes as many words as its class says
  obtain ⟨index, clsOk⟩ := at_.classOk; obtain ⟨_, _, ⟨⟩, hc, -⟩ := paramClasses_cons clsOk
  have here := (Bool.and_eq_true _ _ ▸ at_.represents).1
  have wcLe : cls.wordCount ≤ words.length := by
    have := paramView_length here; simp at this; omega
  -- a parameter kept in its slots allocates nothing, so what the whole code allocates fits
  have fitsA : a.dataMax ≤ e.flatFn.dataBytes :=
    Nat.le_trans (grows_lowerParams width e.fn.body _ _ _ _ _ _ _ lowered).size fits
  have fitsRest :
    ∀ {a₁ : Alloc} {rest : Params},
      lowerParams width e.fn.body tys classes (slot + cls.wordCount) count a₁ = .ok (rest, a') →
        a₁.dataMax ≤ e.flatFn.dataBytes :=
    fun h => Nat.le_trans (grows_lowerParams width e.fn.body _ _ _ _ _ _ _ h).size fits
  have inv := at_.inv
  have targetAt :
    ∀ {ty : Ty} {addr : Nat} {ex : Bool},
      cellAt (cellsOf e.run scope) next = some ⟨ty, .mem addr, ex⟩ →
        homeIn e.run scope ⟨next, []⟩ = some ⟨addr, ty, ex⟩ ∧ next < st.cells.length :=
    fun cell => ⟨by simp [homeIn, pathHome, cell, selAddr], inv.cells.1 ▸ (cellAt_index cell).1⟩
  cases ty with
  | unit =>
    cases hc;
    obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := by
      simpa only [lowerParams, M.bind_ok, M.pure_ok] using lowered
    obtain ⟨later, laterOk, rfl⟩ := entryCells_plain rfl entry
    obtain rfl : v = .unit := by simpa [ParamClass.wordCount, paramView] using here
    exact
      ⟨_, _, rest, a, rfl, restOk, wcLe, rfl, rfl, fst, .unit, [], later, Reaches.skip fst, laterOk,
        rfl,
        at_.next
          ⟨inv, .ofSlots fitsA (by simp [varCell, Cell.slots, ParamClass.wordCount]) (by simp), by
            simp [varCell, Holds], rfl, fun _ _ _ => rfl⟩
          (Nat.zero_le _) (Nat.le_refl _) (targetCells_plain rfl)⟩
  | scalar s =>
    by_cases hle : s.bytes width ≤ width.bytes
    · have hnot : Ty.isWide width (.scalar s) = false := by simpa [Ty.isWide] using hle
      simp only [ParamClass.ofTy, hle, ↓reduceIte, Except.ok.injEq] at hc; subst hc
      obtain ⟨later, laterOk, rfl⟩ := entryCells_plain rfl entry
      obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_length_pos (Nat.lt_of_lt_of_le Nat.one_pos wcLe)
      have slotWord : fst.frame.slots slot = BitVec.ofNat width.bits w := at_.held 0 (by simp)
      have wSmall := at_.small w (by simp)
      obtain ⟨n, rfl, nLt, rep⟩ :
        ∃ n, v = .scalar s n ∧ n < s.size width ∧ w % 2 ^ (8 * s.bytes width) = n := by
        simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
        cases v <;> simp [Ty.encode] at here
        rename_i s' n; by_cases ok : s = s' ∧ n < s.size width
        · obtain ⟨rfl, lt⟩ := ok;
          simp only [lt, and_self, ↓reduceIte, beq_iff_eq, Layout.bytesToNat_natBytes] at here
          exact
            ⟨n, rfl, lt,
              here.trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)))⟩
        · simp [ok] at here
      simp only [lowerParams] at lowered; split at lowered
      · obtain ⟨off, a₁, store, a₃, rest, alloc, write, restOk, rfl⟩ := lowerParams_frame_ok lowered
        obtain ⟨fst₁, reach, nextAt⟩ :=
          at_.frame (by simp only [Ty.size, Ty.shape])
            (by simpa only [Ty.size, Ty.shape] using hle) rfl rfl nofun alloc write
            (fitsRest restOk)
        exact
          ⟨_, _, rest, a₃, rfl, restOk, wcLe, rfl, rfl, fst₁, _, [], later, reach, laterOk, rfl,
            nextAt⟩
      · obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := by
          simpa only [M.bind_ok, M.pure_ok] using lowered
        refine
          ⟨_, _, rest, a, rfl, restOk, wcLe, rfl, rfl, _, .scalar s n, [], later,
            ⟨2,
              exec_canonOf_word _ 0 s slot n fst
                (by rw [slotWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wSmall, rep])⟩,
            laterOk, rfl,
            at_.next
              ⟨(OnlyFresh.set (by simp) _).inv inv,
                .ofSlots fitsA
                  (by simp [varCell, hnot, Cell.slots, ParamClass.wordCount]) (by simp),
                by simp [varCell, hnot, Holds, Ty.admits, wordOf, hle, nLt], rfl,
                fun m lo _ => by simp [ParamClass.wordCount] at lo ⊢; omega⟩
              wcLe (Nat.le_refl _) (targetCells_plain rfl)⟩
    · have hwide : Ty.isWide width (.scalar s) = true := by
        simpa [Ty.isWide] using Nat.lt_of_not_ge hle
      simp only [ParamClass.ofTy, hle, ↓reduceIte, Except.ok.injEq] at hc; subst hc
      obtain ⟨later, laterOk, rfl⟩ := entryCells_plain rfl entry
      simp only [lowerParams] at lowered; split at lowered
      · obtain ⟨off, a₁, s1, a₂, s2, a₃, rest, alloc, w1, w2, restOk, rfl⟩ :=
          lowerParams_frameWide_ok lowered
        obtain ⟨fst₁, reach, nextAt⟩ :=
          at_.frameWide (Nat.lt_of_not_ge hle) alloc w1 w2 (fitsRest restOk)
        exact
          ⟨_, _, rest, a₃, rfl, restOk, wcLe, rfl, rfl, fst₁, _, [], later, reach, laterOk, rfl,
            nextAt⟩
      · obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := by
          simpa only [M.bind_ok, M.pure_ok] using lowered
        rcases words with _ | ⟨wLo, _ | ⟨wHi, ws⟩⟩
        · simp [ParamClass.wordCount] at wcLe
        · simp [ParamClass.wordCount] at wcLe
        have slotLo : fst.frame.slots slot = BitVec.ofNat width.bits wLo := at_.held 0 (by simp)
        have slotHi : fst.frame.slots (slot + 1) = BitVec.ofNat width.bits wHi := at_.held 1 (by simp)
        have wLoSmall := at_.small wLo (by simp)
        have wHiSmall := at_.small wHi (by simp)
        have hw32 : width = .w32 := by
          have h32 : width.bits = 32 := by
            rcases width.valid with h | h
            · exact h
            · have := (Scalar.bytes_le width s).2.2
              have : width.bytes = 8 := by simp [Width.bytes, h]
              omega
          cases width; subst h32; rfl
        subst hw32
        have sBytes : s.bytes .w32 = 8 := by
          cases s <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32] at hle ⊢
        have hs64 : s = .u64 ∨ s = .i64 := by
          cases s <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32] at hle ⊢
        obtain ⟨n, rfl, nLt, repLo, repHi⟩ :
            ∃ n,
              v = .scalar s n ∧
                n < s.size .w32 ∧
                  wLo % 2 ^ 32 = n % 2 ^ 32 ∧ wHi % 2 ^ 32 = n / 2 ^ 32 := by
          simp only [ParamClass.wordCount, paramView, List.take_succ_cons, List.take_zero] at here
          cases v <;> simp [Ty.encode] at here
          rename_i s' n
          by_cases ok : s = s' ∧ n < s.size .w32
          · obtain ⟨rfl, lt⟩ := ok
            have hcut :
                Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 =
                  Memory.natBytes n 8 := by
              rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4),
                show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add n 4 4]
            rcases hs64 with rfl | rfl <;>
              simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32, Scalar.size] at lt here
            all_goals
              simp only [lt, Memory.natBytes_length] at here
              rw [← hcut] at here
              simp [List.take_left', List.drop_left', Memory.natBytes_length, Layout.bytesToNat_natBytes] at here
              exact ⟨n, rfl, by simpa [Scalar.size, sBytes] using lt, here.1,
                by simpa [Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using here.2⟩
          · simp [ok, Ty.encode, sBytes] at here
        have wLo32 : wLo < 2 ^ 32 := by simpa [Width.bits, Width.w32] using wLoSmall
        have wHi32 : wHi < 2 ^ 32 := by simpa [Width.bits, Width.w32] using wHiSmall
        have hwLoEq : wLo = n % 2 ^ 32 := by
          simpa [Nat.mod_eq_of_lt wLo32] using repLo
        have hwHiEq : wHi = n / 2 ^ 32 := by
          simpa [Nat.mod_eq_of_lt wHi32] using repHi
        simp [Scalar.size, sBytes] at nLt
        refine
          ⟨_, _, rest, a, rfl, restOk, wcLe, rfl, rfl, fst, .scalar s n, [], later,
            Reaches.skip fst, laterOk, rfl,
            at_.next
              ⟨inv,
                .ofSlots fitsA
                  (by
                    rcases hs64 with rfl | rfl <;>
                      simp [varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.bits, Width.w32,
                        Cell.slots, ParamClass.wordCount])
                  (by simp),
                by
                  rcases hs64 with rfl | rfl <;>
                    simp [varCell, Ty.isWide, Scalar.bytes, Width.bytes, Width.bits, Width.w32,
                      Holds, Ty.admits, Scalar.size, nLt, slotLo, slotHi, hwLoEq, hwHiEq],
                rfl, fun m lo _ => by
                  simp [ParamClass.wordCount] at lo ⊢; try omega⟩
              wcLe (Nat.le_refl _) (targetCells_plain rfl)⟩
  | ref ex target
  | slice ex target =>
    simp only [ParamClass.ofTy] at hc; split at hc; · cases hc
    cases hc;
    obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := by
      simpa only [lowerParams, M.bind_ok, M.pure_ok] using lowered
    first
    | ( obtain ⟨later, laterOk, rfl⟩ := entryCells_ref entry
        obtain _ | ⟨addr, ws⟩ := words; · simp [ParamClass.wordCount] at wcLe
        have slotWord : fst.frame.slots slot = BitVec.ofNat width.bits addr := at_.held 0 (by simp)
        obtain ⟨bytes, henc⟩ : ∃ bytes, target.encode width v = some bytes := by
          simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
          split at here; exact ⟨_, ‹_›⟩; simp only [Bool.false_eq_true] at here
        obtain ⟨home, lt⟩ :=
          targetAt
            (by
              simpa using
                at_.targets 0 ⟨target, .mem addr, ex⟩
                  (by simp [argsView, paramView, henc, targetCells, ParamClass.wordCount]))
        exact
          ⟨_, _, rest, a, rfl, restOk, wcLe, rfl, rfl, fst, .ref ⟨next, []⟩,
            [⟨target, .mem addr, ex⟩], later, Reaches.skip fst, laterOk, rfl,
            at_.next
              ⟨inv, .ofSlots fitsA (by simp [varCell, Ty.isWide, Cell.slots, ParamClass.wordCount]) (by simp),
                by
                  simpa [varCell, Ty.isWide, Holds, Ty.admits, wordOf, refAddr, home] using
                    slotWord, by
                simpa [Borrow.NoAlias.pointsBelow] using lt, fun _ _ _ => rfl⟩
              wcLe (Nat.le_refl _)
              (fun spans => by simp [paramView, henc, targetCells, ParamClass.wordCount])⟩)
    | ( obtain ⟨elems, later, rfl, laterOk, rfl⟩ := entryCells_slice entry
        obtain _ | ⟨addr, _ | ⟨len, ws⟩⟩ := words <;>
          try (simp [ParamClass.wordCount] at wcLe; done)
        obtain ⟨bytes, henc⟩ :
          ∃ bytes, (Ty.arr target elems.length).encode width (.agg elems) = some bytes := by
          simp only [paramView, ParamClass.wordCount, List.take_succ_cons, List.take_zero] at here
          split at here; exact ⟨_, ‹_›⟩; simp only [Bool.false_eq_true] at here
        obtain rfl : len = elems.length := by
          simp [paramView, henc, ParamClass.wordCount] at here; exact here.1.1
        obtain ⟨home, lt⟩ :=
          targetAt
            (by
              simpa using
                at_.targets 0 ⟨.arr target elems.length, .mem addr, ex⟩
                  (by simp [argsView, paramView, henc, targetCells, ParamClass.wordCount]))
        exact
          ⟨_, _, rest, a, rfl, restOk, wcLe, rfl, rfl, fst, .slice ⟨next, []⟩ 0 elems.length,
            [⟨.arr target elems.length, .mem addr, ex⟩], later, Reaches.skip fst, laterOk, rfl,
            at_.next
              ⟨inv, .ofSlots fitsA (by simp [varCell, Ty.isWide, Cell.slots, ParamClass.wordCount]) (by simp),
                by
                simpa [varCell, Ty.isWide, Holds, SliceHolds, home] using
                  ⟨at_.small elems.length (by simp), at_.held 0 (by simp), at_.held 1 (by simp)⟩,
                by simpa [Borrow.NoAlias.pointsBelow] using lt, fun _ _ _ => rfl⟩
              wcLe (Nat.le_refl _)
              (fun spans => by simp [paramView, henc, targetCells, ParamClass.wordCount])⟩)
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [ParamClass.ofTy] at hc; split at hc; · cases hc
    split at hc <;> try (cases hc; done)
    rename_i noRef fitsWord; cases hc
    obtain ⟨later, laterOk, rfl⟩ := entryCells_plain rfl entry
    simp only [lowerParams] at lowered
    obtain ⟨off, a₁, store, a₃, rest, alloc, write, restOk, rfl⟩ := lowerParams_frame_ok lowered
    obtain ⟨fst₁, reach, nextAt⟩ :=
      at_.frame rfl (by omega)
        (by simpa only [Lower.Ty.holdsRef, Bool.not_eq_true] using noRef) rfl nofun alloc write
        (fitsRest restOk)
    exact
      ⟨_, _, rest, a₃, rfl, restOk, wcLe, rfl, rfl, fst₁, _, [], later, reach, laterOk, rfl, nextAt⟩

/-- The code of the parameters binds each of them, as `Inv.push` binds a variable. -/
public theorem ParamsAt.entry {width : Width} {e : Entry width} :
    ∀ {tys : List Ty} {classes : List ParamClass} {vals : List Val} {words : List Nat}
      {slot next count : Nat} {a a' : Alloc} {params : Params} {scope : Scope} {st : State}
      {fst : Flat.State width.bits} {en : EntryCells},
      ParamsAt e tys classes vals words slot next a scope st fst →
        lowerParams width e.fn.body tys classes slot count a = .ok (params, a') →
        entryCells tys vals next = some en →
        a'.dataMax ≤ e.flatFn.dataBytes →
        params.vars.map (·.ty) = tys ∧
          (∀ v ∈ params.vars, v.writable = false) ∧
          ∃ fst',
            Reaches e.flat params.entry fst fst' ∧
              Inv e.run { scope with vars := params.vars.reverse ++ scope.vars }
                { a' with nextSlot := slot + words.length }
                { st with cells := en.params.reverse ++ st.cells } fst'
  | [], [], [], words, _, _, _, _, _, _, _, _, fst, en, at_, lowered, entry, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    obtain rfl : en = ⟨[], []⟩ := by simpa only [entryCells, Option.some.injEq] using entry.symm
    obtain rfl : words = [] := by
      have := at_.represents;
      cases words with
      | nil => rfl
      | cons _ _ => simp only [argsView, Bool.false_eq_true] at this
    exact
      ⟨rfl, (fun _ h => nomatch h), fst, Reaches.skip fst, by
        simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] using at_.inv⟩
  | ty :: tys, cls :: classes, v :: vals, words, slot, _, _, _, _, _, _, _, _, en, at_, lowered,
    entry, fits => by
    obtain
      ⟨nv, code, rest, a₁, rfl, restOk, wcLe, nvTy, nvW, fst₁, pv, pre, later, reach, laterOk,
        enParams, nextAt⟩ :=
      ParamsAt.step at_ lowered entry fits
    obtain ⟨tysEq, restW, fst', reachRest, inv⟩ := ParamsAt.entry nextAt restOk laterOk fits
    refine
      ⟨by simp only [List.map_cons, nvTy, tysEq], fun u hu =>
        (List.mem_cons.1 hu).elim (· ▸ nvW) (restW u), fst', reach.seq reachRest, ?_⟩
    rw [show slot + cls.wordCount + (words.drop cls.wordCount).length = slot + words.length by
        simp only [List.length_drop]; omega] at inv
    simpa [Scope.push, State.push, enParams] using inv
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, entry, _ | [], _ :: _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, lowered, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, lowered,
    _, _ | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, entry, _ => by
    first
    | simp [entryCells] at entry
    | simp [lowerParams] at lowered

/-- At the end of the parameters' code, every parameter is bound and `Inv` holds of the scope
of the function's body, with the parameters' types. -/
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
  obtain ⟨len, rep, -, -, -⟩ := ok.parts
  have hw : paramWords e.conv e.words = e.words.drop e.hiddenCount := by
    cases h : e.conv.result <;> simp [paramWords, Entry.hiddenCount, h]
  have argWords : e.conv.argWords = e.hiddenCount + (paramWords e.conv e.words).length := by
    rw [hw, List.length_drop, ← len]
    have : e.hiddenCount ≤ e.words.length := by
      rw [len]; unfold Convention.argWords Entry.hiddenCount;
      cases e.conv.result <;> dsimp only <;> omega
    omega
  have at_ :
    ParamsAt e e.fn.sig.params e.conv.params e.vals (paramWords e.conv e.words) e.hiddenCount 0
      { nextSlot := e.conv.argWords } e.scope
      { cells := en.targets.reverse, world := e.world, steps := 0 } e.start :=
    { inv := ok.baseInv hen, classOk := ⟨0, (ofSig_parts ok.conv).1⟩, represents := rep
      held := fun j h => by
        simp only [hw, List.length_drop] at h
        simp [hw, Entry.start, Flat.Frame.entry, List.getD_eq_getElem?_getD,
          show e.hiddenCount + j < e.words.length by omega]
      small := fun w h =>
        ok.small w
          (by
            rw [hw] at h; exact List.mem_of_mem_drop h)
      below := by
        show _ ≤ e.conv.argWords; omega
      targets := fun k c h => by
        change (targetCells e.fn.sig.params e.vals e.args.spans)[k]? = some c at h
        rw [cellsOf_scope, Nat.zero_add, ← List.nil_append (List.reverse _),
          cellAt_targets (List.getElem?_eq_some_iff.1 h).1]
        exact h }
  obtain ⟨tys, writable, fst', reach, inv⟩ := at_.entry lowered hen fits
  have g := (grows_lowerParams width e.fn.body _ _ _ _ _ _ _ lowered).slots
  rw [show e.scope.vars = [] from rfl, List.append_nil] at inv
  exact
    ⟨tys, writable, fst', reach,
      inv.realloc
        (inv.allocated.grow
          ⟨by
            simp at g ⊢; omega, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩)⟩

end Millipede.Lower.Sim
