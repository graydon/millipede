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

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Writing a word's bytes -/

/-- The bytes of a number split at any count. -/
theorem natBytes_add (x a b : Nat) :
    Memory.natBytes x (a + b) = Memory.natBytes x a ++ Memory.natBytes (x / 256 ^ a) b := by
  simp only [Memory.natBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.div_div_eq_div_mul, Nat.pow_add]

/-- What `wordToBytes` needs of the state it runs from. This is proof-only evidence. -/
structure WordWriteOk {w : Nat} (alloc : Alloc) (st : Flat.State w) (size : Nat)
    (word : Flat.Operand) (dst offset : Nat) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the address slot was allocated before -/
  dstBelow : dst < alloc.nextSlot
  /-- the word's slot, if it is one, was allocated before -/
  wordBelow : ∀ n, word = .slot n → n < alloc.nextSlot
  /-- at most a word is written -/
  small : size ≤ 8
  /-- the bytes end at most at `2 ^ 64` -/
  fits : (st.frame.slots dst).toNat + offset + size ≤ 2 ^ 64
  /-- the bytes may be written -/
  writable : st.mem.writable ((st.frame.slots dst).toNat + offset) size = true

/-- `wordToBytes` writes the low `size` bytes of its word at its address, changing nothing else
but temporaries. -/
theorem wordToBytes_reaches {w : Nat} {ctx : Flat.Ctx w} {alloc after : Alloc}
    {size dst offset : Nat} {word : Flat.Operand} {code : Flat.Stmt}
    (lowered : wordToBytes size word dst offset alloc = .ok (code, after))
    {st : Flat.State w} (ok : WordWriteOk alloc st size word dst offset) :
    ∃ st', Reaches ctx code st st' ∧ OnlyFresh alloc { st with
      mem := st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
        (Memory.natBytes (word.eval st.frame).toNat size) } st' := by
  obtain ⟨bits, dstLt, wordLt, small, fits, writable⟩ := ok
  subst bits
  simp only [wordToBytes, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
  generalize hbase : (st.frame.slots dst).toNat + offset = base at fits writable ⊢
  generalize hx : (word.eval st.frame).toNat = x
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' => OnlyFresh alloc
    { st with mem := st.mem.writeBytes base (Memory.natBytes x (covered done)) } st'
  have step : ∀ done p rest mid, done ++ p :: rest = pieces size → P done mid →
      ∃ st', Reaches ctx (seqs [.bin alloc.nextSlot .shr word (.imm (8 * p.1)),
          .store p.2 (.slot dst) (offset + p.1) (.slot alloc.nextSlot)]) mid st' ∧
        P (done ++ [p]) st' := by
    rintro done ⟨o, width⟩ rest mid split fresh
    obtain ⟨at_, inside, grown⟩ := pieces_at split
    dsimp only at at_ inside grown ⊢
    have widthPos := Width.bytes_pos width
    have wordSame : word.eval mid.frame = word.eval st.frame := by
      cases word with
      | slot n => simpa [Flat.Operand.eval] using fresh.slots n (wordLt n rfl)
      | imm _ => rfl
    let frame' := mid.frame.set alloc.nextSlot
      (Flat.BinOp.eval .shr (word.eval mid.frame) (BitVec.ofNat 64 (8 * o)))
    have dstSame : frame'.slots dst = st.frame.slots dst := by
      simpa [frame', Nat.ne_of_lt dstLt] using fresh.slots dst dstLt
    have stored := Reaches.store (ctx := ctx) (width := width) (base := .slot dst)
      (offset := offset + o) (src := .slot alloc.nextSlot) (addr := base + o)
      (st := { mid with frame := frame' })
      (by rw [← hbase, Nat.add_assoc]
          exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, dstSame]))
      (by simpa [fresh.mem] using writable_within writable (start := o) (by omega))
    refine ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) stored,
      ⟨fun n lt => ?_, fresh.dataAddr, ?_, fresh.world, fresh.cost⟩⟩
    · simpa [frame', Nat.ne_of_lt lt] using fresh.slots n lt
    · -- the piece's bytes are the next bytes of the number
      have shifted : (Flat.BinOp.eval .shr (word.eval st.frame) (BitVec.ofNat 64 (8 * o))).toNat =
          x / 256 ^ o := by
        simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hx,
          Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.pow_mul]
      have append := writeBytes_append st.mem base (Memory.natBytes x o)
        (Memory.natBytes (x / 256 ^ o) width.bytes)
      simp only [Memory.natBytes_length] at append
      simp only [fresh.mem, Memory.writeNat, Operand.eval_slot, frame', Frame.set_slots,
        ↓reduceIte, wordSame, shifted, grown, ← at_, append, ← natBytes_add]
  obtain ⟨st', run, done⟩ := Reaches.flatMap (ctx := ctx) _ (pieces size) P step
    (st := st) (by simpa [P, covered, Memory.natBytes, writeBytes_nil] using OnlyFresh.refl _ _)
  exact ⟨st', run, by simpa [P, covered_pieces] using done⟩


/-! ## The targets of a call's references and slices -/

/-- The cells of the targets of the reference and slice parameters, in parameter order, at the
spans the call passes. -/
def targetCells : List Ty → List Val → List Span → List Cell
  | .ref _ target :: tys, _ :: vals, span :: spans =>
    ⟨target, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | .slice _ elem :: tys, .agg elems :: vals, span :: spans =>
    ⟨.arr elem elems.length, .mem span.addr, span.exclusive⟩ :: targetCells tys vals spans
  | _ :: tys, _ :: vals, spans => targetCells tys vals spans
  | _, _, _ => []

/-- What a call shows of the target of one reference or slice parameter: its cell lies at the
span the caller passed, which holds the encoding of the target's value, a value of a type that
holds no reference, and ends below `2 ^ bits`. This is proof-only evidence. -/
structure TargetOk (width : Width) (mem : Memory) (cell : Cell) (span : Span) (v : Val) :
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
  holds : ∃ bytes, cell.ty.encode width v = some bytes ∧
    holdsBytes mem span.addr bytes span.exclusive = true
  /-- the span ends below `2 ^ bits` -/
  fits : span.addr + span.len ≤ 2 ^ width.bits

/-- `TargetOk` of each cell, span and value of three lists of one length. -/
def TargetsOk (width : Width) (mem : Memory) : List Cell → List Span → List Val → Prop
  | [], [], [] => True
  | c :: cs, s :: ss, v :: vs => TargetOk width mem c s v ∧ TargetsOk width mem cs ss vs
  | _, _, _ => False

/-- A parameter not passed by reference passes no span. -/
theorem paramView_span {width : Width} {mem : Memory} {cls : ParamClass} {ty : Ty} {v : Val}
    {words : List Nat} (h : ty.isByRef = false) : (paramView width mem cls ty v words).span = none := by
  unfold paramView; split <;> (try split) <;> (try split) <;> simp_all [Ty.isByRef]

/-- The parameters of a call whose words represent its arguments pass spans at which their targets'
cells hold the targets' values, as `TargetOk` says. -/
theorem targets_ok {width : Width} {mem : Memory} : ∀ {tys : List Ty} {vals : List Val}
    {classes : List ParamClass} {words : List Nat} {index next : Nat} {en : EntryCells},
    paramClasses width index tys = .ok classes →
    (argsView width mem classes tys vals words).represents = true →
    entryCells tys vals next = some en →
    TargetsOk width mem (targetCells tys vals (argsView width mem classes tys vals words).spans)
      (argsView width mem classes tys vals words).spans en.targets
  | [], [], classes, words, _, _, en, cls, rep, entry => by
    simp only [paramClasses, Except.ok.injEq] at cls
    subst cls
    obtain rfl : en = ⟨[], []⟩ := by simpa [entryCells] using entry.symm
    cases words <;> simp_all [argsView, targetCells, TargetsOk]
  | [], _ :: _, _, _, _, _, _, _, _, entry => by simp [entryCells] at entry
  | _ :: _, [], _, _, _, _, _, _, _, entry => by simp [entryCells] at entry
  | ty :: tys, v :: vals, classes, words, index, next, en, cls, rep, entry => by
    simp only [paramClasses, bind, Except.bind] at cls
    split at cls; · cases cls
    rename_i c hc
    split at cls; · cases cls
    rename_i cs hcs
    cases cls
    simp only [argsView, Bool.and_eq_true] at rep ⊢
    obtain ⟨here, rest⟩ := rep
    cases byRef : ty.isByRef with
    | false =>
      -- no span, no target
      rw [paramView_span byRef, Option.toList_none, List.nil_append]
      have skip : ∀ spans, targetCells (ty :: tys) (v :: vals) spans = targetCells tys vals spans :=
        fun spans => by cases ty <;> simp_all [Ty.isByRef, targetCells]
      obtain ⟨later, laterOk, rfl⟩ : ∃ later, entryCells tys vals next = some later ∧
          en = ⟨v :: later.params, later.targets⟩ := by
        cases ty <;> simp_all [Ty.isByRef, entryCells] <;> grind
      rw [skip]
      exact targets_ok (en := later) hcs rest laterOk
    | true =>
      cases ty with
      | ref ex target =>
        simp only [ParamClass.ofTy] at hc
        split at hc <;> cases hc
        rename_i noRef
        simp only [entryCells, Option.map_eq_some_iff] at entry
        obtain ⟨later, laterOk, rfl⟩ := entry
        unfold paramView at here ⊢
        split at here <;> simp_all [ParamClass.wordCount]
        rename_i addr _
        split at here <;> simp_all [targetCells, TargetsOk]
        rename_i bytes enc
        exact ⟨⟨rfl, rfl, noRef, (Layout.roundTrip width _ _ _ enc).1, ⟨bytes, enc, here.1⟩,
          here.2⟩, targets_ok hcs rest laterOk⟩
      | slice ex elem =>
        simp only [ParamClass.ofTy] at hc
        split at hc <;> cases hc
        rename_i noRef
        cases v with
        | agg elems =>
          simp only [entryCells, Option.map_eq_some_iff] at entry
          obtain ⟨later, laterOk, rfl⟩ := entry
          unfold paramView at here ⊢
          split at here <;> simp_all [ParamClass.wordCount]
          split at here <;> simp_all [targetCells, TargetsOk]
          exact ⟨⟨rfl, rfl, by simpa [Ty.holdsRef] using noRef,
            (Layout.roundTrip width _ _ _ ‹Ty.encode _ _ _ = some _›).1,
            ⟨_, ‹Ty.encode _ _ _ = some _›, here.1.2⟩, here.2⟩, targets_ok hcs rest laterOk⟩
        | _ => simp [entryCells] at entry
      | _ => simp [Ty.isByRef] at byRef

/-- `TargetsOk` at each position of its lists, which have one length. -/
theorem TargetsOk.get {width : Width} {mem : Memory} :
    ∀ {cs : List Cell} {ss : List Span} {vs : List Val}, TargetsOk width mem cs ss vs →
      cs.length = vs.length ∧ ss.length = vs.length ∧
      ∀ (k : Nat) (c : Cell), cs[k]? = some c →
        ∃ s v, ss[k]? = some s ∧ vs[k]? = some v ∧ TargetOk width mem c s v
  | [], [], [], _ => by simp
  | c :: cs, s :: ss, v :: vs, ⟨here, rest⟩ => by
    obtain ⟨l₁, l₂, get⟩ := TargetsOk.get rest
    refine ⟨by simp [l₁], by simp [l₂], fun k c' h => ?_⟩
    cases k with
    | zero => cases h; exact ⟨s, v, rfl, rfl, here⟩
    | succ k => exact get k c' h
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- A target's cell spans exactly the span its parameter passes. -/
theorem TargetOk.span {width : Width} {mem : Memory} {c : Cell} {s : Span} {v : Val}
    (h : TargetOk width mem c s v) : c.span width = some s := by
  obtain ⟨place, writable, -, len, -, -⟩ := h
  simp only [Cell.span, place, writable, ← len]

/-- Bytes that may be written may be read. -/
theorem readable_of_writable {mem : Memory} {addr len : Nat} (h : mem.writable addr len = true) :
    mem.readable addr len = true := by
  simp only [Memory.writable, Memory.readable, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true] at h ⊢
  intro i hi
  obtain ⟨r, mem, -, contains⟩ := h i hi
  exact ⟨r, mem, contains⟩

/-- Bytes that a span holds may be read, and written when the span is exclusive. -/
theorem holdsBytes_access {mem : Memory} {addr : Nat} {bytes : List UInt8} {exclusive : Bool}
    (h : holdsBytes mem addr bytes exclusive = true) : mem.readable addr bytes.length = true ∧
      (exclusive = true → mem.writable addr bytes.length = true) := by
  simp only [holdsBytes, Bool.and_eq_true] at h
  obtain ⟨-, access⟩ := h
  cases exclusive
  · exact ⟨by simpa using access, by simp⟩
  · simp only [ite_true] at access
    exact ⟨readable_of_writable access, fun _ => access⟩

/-- Two spans of a list whose exclusive spans are apart are apart when either is exclusive. -/
theorem exclusiveApart_get {spans : List Span} (apart : exclusiveApart spans = true) {i j : Nat}
    (ne : i ≠ j) {s t : Span} (hs : spans[i]? = some s) (ht : spans[j]? = some t)
    (either : (s.exclusive || t.exclusive) = true) : s.disjoint t = true := by
  have iLt := (List.getElem?_eq_some_iff.1 hs).1
  have jLt := (List.getElem?_eq_some_iff.1 ht).1
  simp only [exclusiveApart, List.all_eq_true, List.mem_range] at apart
  have pair := apart i iLt j jLt
  simp only [List.getD_eq_getElem?_getD, hs, ht, Option.getD_some, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, Bool.not_eq_true'] at pair
  rcases pair with (same | ⟨a, b⟩) | disjoint
  · exact absurd same ne
  · simp [a, b] at either
  · exact disjoint

/-- An address of a readable run of bytes is covered by a region. -/
theorem readable_covered {mem : Memory} {addr len a : Nat} (h : mem.readable addr len = true)
    (lo : addr ≤ a) (hi : a < addr + len) : (mem.regions.any fun r => r.contains a) = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at h
  simpa [Nat.add_sub_cancel' lo] using h (a - addr) (by omega)

/-- The bytes of a target's span may be read, and written when the span is exclusive. -/
theorem TargetOk.access {width : Width} {mem : Memory} {c : Cell} {s : Span} {v : Val}
    (h : TargetOk width mem c s v) : mem.readable s.addr s.len = true ∧
      (s.exclusive = true → mem.writable s.addr s.len = true) := by
  obtain ⟨bytes, enc, held⟩ := h.holds
  rw [h.len, ← (Layout.roundTrip width _ _ _ enc).1]
  exact holdsBytes_access held

/-- A target's cell holds its value in a state whose memory has the caller's bytes. -/
theorem TargetOk.holdsIn {width : Width} {mem : Memory} {c : Cell} {s : Span} {v : Val}
    (h : TargetOk width mem c s v) (homeOf : Path → Option PathHome) {fst : Flat.State width.bits}
    (bytes : fst.mem.bytes = mem.bytes) : Holds width homeOf fst c v := by
  obtain ⟨enc, encOk, held⟩ := h.holds
  simp only [holdsBytes, Bool.and_eq_true, beq_iff_eq] at held
  unfold Holds
  rw [h.place]
  exact ⟨enc, by rw [Ty.encodeIn_eq width homeOf _ h.noRef]; exact encOk,
    by simpa [Memory.readBytes, bytes] using held.1⟩

/-- The target's value holds no reference. -/
theorem TargetOk.refFree {width : Width} {mem : Memory} {c : Cell} {s : Span} {v : Val}
    (h : TargetOk width mem c s v) : Borrow.NoAlias.refFree v = true :=
  let ⟨_, enc, _⟩ := h.holds
  Borrow.NoAlias.encode_refFree width _ _ _ enc

/-- Memory with one more region may read what it could. -/
theorem readable_cons {mem : Memory} {region : Region} {addr len : Nat}
    (h : mem.readable addr len = true) :
    ({ mem with regions := region :: mem.regions } : Memory).readable addr len = true := by
  simp only [Memory.readable, List.all_eq_true, List.any_cons, Bool.or_eq_true] at h ⊢
  exact fun i hi => .inr (h i hi)

/-- Memory with one more region may write what it could. -/
theorem writable_cons {mem : Memory} {region : Region} {addr len : Nat}
    (h : mem.writable addr len = true) :
    ({ mem with regions := region :: mem.regions } : Memory).writable addr len = true := by
  simp only [Memory.writable, List.all_eq_true, List.any_cons, Bool.or_eq_true] at h ⊢
  exact fun i hi => .inr (h i hi)

/-! ## One call -/

/-- One call of a lowered function: the contexts, the function and its lowering, where its data
block lies, the free stack, the function's convention, and the arguments, world, words and memory
the caller passes. This is data. -/
structure Entry (width : Width) where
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
def args : ArgsView :=
  argsView width e.mem e.conv.params e.fn.sig.params e.vals (paramWords e.conv e.words)

/-- What the call shows. -/
def view : CallView := callView width e.fn.sig e.conv e.vals e.words e.mem

/-- The number of argument words of the hidden result pointer. -/
def hiddenCount : Nat :=
  match e.conv.result with
  | .hidden _ => 1
  | _ => 0

/-- The run of the call. -/
def run : Run width where
  core := e.core
  flat := e.flat
  dataAddr := e.dataAddr
  dataBytes := e.flatFn.dataBytes
  free := e.free
  entry := e.mem
  spans := e.view.spans
  targets := (targetCells e.fn.sig.params e.vals e.args.spans).reverse
  hidden := if e.hiddenCount = 1 then e.words.headD 0 else 0

/-- The scope at entry, before the parameters are bound. -/
def scope : Scope :=
  { width, vars := [], inLoop := false, resultTy := e.fn.sig.result, result := e.conv.result,
    hiddenSlot := 0 }

/-- The Flat state at entry: the words in the first slots and the data block a new region. -/
def start : Flat.State width.bits where
  frame := Flat.Frame.entry (e.words.map (BitVec.ofNat width.bits)) e.dataAddr
  mem := { e.mem with regions := frameRegion e.dataAddr e.flatFn.dataBytes :: e.mem.regions }
  world := e.world
  cost := 0

/-- What a call that `Realises` speaks of assumes, with the function lowered and placed as
`Lower.Premises` says. This is proof-only evidence. -/
structure Ok : Prop where
  /-- the words are 64 bits wide -/
  bits : width.bits = 64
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
theorem Ok.parts (ok : e.Ok) : e.words.length = e.conv.argWords ∧ e.args.represents = true ∧
    (∀ span, hiddenSpan e.conv e.words = some span →
      e.mem.writable span.addr span.len = true ∧ span.addr + span.len ≤ 2 ^ width.bits) ∧
    exclusiveApart (e.args.spans ++ (hiddenSpan e.conv e.words).toList) = true ∧
    e.view.spans = e.args.spans ++ (hiddenSpan e.conv e.words).toList := by
  have h := ok.represents
  simp only [view, callView, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨len, rep⟩, hiddenOk⟩, apart⟩ := h
  refine ⟨len, rep, fun span hs => ?_, apart, rfl⟩
  simp only [hs, Option.toList_some, Bool.and_eq_true, decide_eq_true_eq] at hiddenOk
  exact hiddenOk

/-- A convention gives each parameter the class of its type and the result the class of the
result type. -/
theorem ofSig_classes {sig : Sig} {conv : Convention} (h : Convention.ofSig width sig = .ok conv) :
    paramClasses width 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy width sig.result = .ok conv.result := by
  simp only [Convention.ofSig, bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨‹_›, ‹_›⟩

/-- The targets of the call's references and slices hold their values, as `TargetsOk` says. -/
theorem Ok.targets (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    TargetsOk width e.mem (targetCells e.fn.sig.params e.vals e.args.spans) e.args.spans
      en.targets :=
  targets_ok (ofSig_classes ok.conv).1 ok.parts.2.1 hen

/-- The hidden result buffer of a call that has one is the span of the run's hidden address,
the first argument word. -/
theorem Ok.hiddenSpan (ok : e.Ok) {bytes : Nat} (h : e.conv.result = .hidden bytes) :
    ∃ rest, e.words = e.run.hidden :: rest ∧
      Lower.hiddenSpan e.conv e.words = some ⟨e.run.hidden, bytes, true⟩ := by
  have len := ok.parts.1
  have count : e.hiddenCount = 1 := by simp [hiddenCount, h]
  cases hw : e.words with
  | nil => simp [hw, Convention.argWords, h] at len; omega
  | cons a rest => simp [Lower.hiddenSpan, h, hw, run, count]

/-- The targets' cells are the cells of the scope at entry. -/
theorem cellsOf_scope : cellsOf e.run e.scope =
    (targetCells e.fn.sig.params e.vals e.args.spans).reverse := by
  simp [cellsOf, scope, run]

/-- At entry, with only the targets' cells in scope, `Inv` holds. -/
theorem Ok.baseInv (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) :
    Inv e.run e.scope { nextSlot := e.hiddenCount }
      { cells := en.targets.reverse, world := e.world, steps := 0 } e.start := by
  obtain ⟨-, -, hiddenOk, apart, spansEq⟩ := ok.parts
  obtain ⟨lc, ls, get⟩ := (ok.targets hen).get
  generalize hcs : targetCells e.fn.sig.params e.vals e.args.spans = cs at lc get
  have cells : cellsOf e.run e.scope = cs.reverse := by rw [cellsOf_scope, hcs]
  -- at reversed positions, a cell, its span and its value
  have at_ : ∀ i c, (cellsOf e.run e.scope)[i]? = some c → ∃ s v,
      e.args.spans[cs.length - 1 - i]? = some s ∧ en.targets.reverse[i]? = some v ∧
        i < cs.length ∧ TargetOk width e.mem c s v := fun i c hc => by
    rw [cells] at hc
    have lt : i < cs.length := by simpa using (List.getElem?_eq_some_iff.1 hc).1
    rw [List.getElem?_reverse lt] at hc
    obtain ⟨s, v, hs, hv, ok⟩ := get _ c hc
    refine ⟨s, v, hs, ?_, lt, ok⟩
    rw [List.getElem?_reverse (by omega)]
    simpa [lc] using hv
  have member : ∀ c ∈ cellsOf e.run e.scope, ∃ i s v, e.args.spans[cs.length - 1 - i]? = some s ∧
      i < cs.length ∧ TargetOk width e.mem c s v := fun c hc => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨s, v, hs, -, lt, tok⟩ := at_ i c hi
    exact ⟨i, s, v, hs, lt, tok⟩
  have spansLen : e.args.spans.length = cs.length := by omega
  have app : ∀ {k : Nat} {s : Span}, e.args.spans[k]? = some s →
      (e.args.spans ++ (Lower.hiddenSpan e.conv e.words).toList)[k]? = some s := fun h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  refine
    { runOk :=
        { coreWidth := ok.coreWidth, bits := ok.bits, free := ok.free, block := ok.block
          blockEnd := ok.blockEnd
          targets := fun c hc s hs a ha => by
            obtain ⟨_, s', v, _, _, tok⟩ := member c (by simp [cellsOf, scope, hc])
            rw [tok.span] at hs; cases hs
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
            show e.free a = false
            cases hf : e.free a with
            | false => rfl
            | true =>
              have := ok.free a hf
              rw [readable_covered tok.access.1 ha.1 ha.2] at this
              cases this }
      scopeWidth := rfl
      cells := ⟨by simp [cells, lc], fun i c v hc hv => by
        obtain ⟨s, v', _, hv', _, tok⟩ := at_ i c hc
        rw [hv'] at hv; cases hv
        exact tok.holdsIn _ rfl⟩
      slots := by
        rw [List.flatMap_eq_nil_iff.2]
        · exact List.nodup_nil
        · intro c hc
          obtain ⟨_, s, v, _, _, tok⟩ := member c hc
          simp [Cell.slots, tok.place]
      allocated :=
        { slots := fun n hn => by
            obtain ⟨c, hc, hn⟩ := List.mem_flatMap.1 hn
            obtain ⟨_, s, v, _, _, tok⟩ := member c hc
            simp [Cell.slots, tok.place] at hn
          hidden := fun n hn => by
            simp only [hiddenSlots] at hn
            split at hn <;> simp_all [hiddenCount, scope]
          data := fun v hv => by simp [scope] at hv
          top := Nat.le_refl _ }
      apart := fun i j ne s t hs ht either => by
        obtain ⟨c, hc, cs'⟩ := Option.bind_eq_some_iff.1 hs
        obtain ⟨d, hd, ds⟩ := Option.bind_eq_some_iff.1 ht
        obtain ⟨s', _, hs', _, lti, tok⟩ := at_ i c hc
        obtain ⟨t', _, ht', _, ltj, tok'⟩ := at_ j d hd
        rw [tok.span] at cs'; rw [tok'.span] at ds
        cases cs'; cases ds
        exact exclusiveApart_get apart (i := cs.length - 1 - i) (j := cs.length - 1 - j)
          (by omega) (app hs') (app ht')
          either
      spans := fun c hc s hs => by
        obtain ⟨_, s', v, hs', _, tok⟩ := member c hc
        obtain rfl := Option.some.inj (tok.span.symm.trans hs)
        refine ⟨tok.fits, readable_cons tok.access.1, fun w => ⟨?_, fun a ha => ?_⟩⟩
        · rw [tok.writable] at w; exact writable_cons (tok.access.2 w)
        · exact .inr ⟨s', by simp [run, spansEq, List.mem_of_getElem? hs'] at *,
            by rw [← tok.writable]; exact w, ha⟩
      hiddenBuf := fun bytes h => by
        obtain ⟨-, -, hs⟩ := ok.hiddenSpan h
        obtain ⟨writable, fits⟩ := hiddenOk _ hs
        refine ⟨fits, writable_cons writable, fun a lo hi =>
          ⟨?_, ⟨⟨e.run.hidden, bytes, true⟩, ?_, rfl, ?_⟩⟩, ?_⟩
        · show e.free a = false
          cases hf : e.free a with
          | false => rfl
          | true =>
            have := ok.free a hf
            rw [readable_covered (readable_of_writable writable) lo hi] at this
            cases this
        · show _ ∈ e.view.spans
          rw [spansEq, hs]; simp
        · simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨lo, hi⟩
        · intro c hc s' hs'
          obtain ⟨i, s, v, hidx, lt, tok⟩ := member c hc
          rw [tok.span] at hs'; cases hs'
          exact exclusiveApart_get apart (i := cs.length - 1 - i) (j := e.args.spans.length)
            (by omega) (app hidx) (by simp [hs]) (by simp)
      dataAddr := rfl
      regions := rfl
      untouched := fun _ _ _ => rfl
      world := rfl
      hidden := fun n hn => by
        simp only [hiddenSlots] at hn
        split at hn
        · rename_i bytes h
          simp only [List.mem_singleton] at hn
          subst hn
          obtain ⟨rest, words, -⟩ := ok.hiddenSpan h
          simp [start, Flat.Frame.entry, words, scope]
        · simp at hn
      refsDown := by
        rw [pointsDown_iff]
        intro i v hv
        have lt : i < en.targets.length := by simpa using (List.getElem?_eq_some_iff.1 hv).1
        rw [List.getElem?_reverse lt] at hv
        obtain ⟨c, hc⟩ : ∃ c, cs[en.targets.length - 1 - i]? = some c :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨s, v', -, hv', tok⟩ := get _ c hc
        rw [hv] at hv'; cases hv'
        exact Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _ tok.refFree }

end Entry

/-! ## The parameters -/

/-- `lowerParams` grows the allocation state. -/
theorem grows_lowerParams (width : Width) (body : Exp) : (tys : List Ty) →
    (classes : List ParamClass) → (slot count : Nat) →
    Grows (lowerParams width body tys classes slot count)
  | _ :: tys, _ :: classes, _, _ => by
    simp only [lowerParams]; have := grows_lowerParams width body tys classes; grows
  | [], [], _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp only [lowerParams]; grows

/-- The bytes of a word whose low bytes are the number of some bytes are those bytes. -/
theorem natBytes_of_word {w : Nat} {bytes : List UInt8}
    (h : w % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes) :
    Memory.natBytes w bytes.length = bytes := by
  have mod : Memory.natBytes w bytes.length =
      Memory.natBytes (w % 2 ^ (8 * bytes.length)) bytes.length := by
    conv => lhs; rw [← natBytes_bytesToNat (Memory.natBytes w bytes.length)]
    rw [Layout.bytesToNat_natBytes, Memory.natBytes_length, Nat.pow_mul]
  rw [mod, h, natBytes_bytesToNat]

/-- What a parameter passed in one word and kept in the data block needs: the relation before
its code, with the parameter's slot below the first free slot, and the slot holding a word whose
low bytes encode its value, of a type of at most a word that holds no reference. This is
proof-only evidence. -/
structure FrameParam {width : Width} (e : Entry width) (scope : Scope) (slot : Nat) (a : Alloc)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (v : Val) : Prop where
  /-- the states are related, with the slots from the parameter's on not yet in use -/
  inv : Inv e.run scope { a with nextSlot := slot } st fst
  /-- the parameter's slot was allocated before -/
  slotBelow : slot < a.nextSlot
  /-- the type takes at most a word -/
  small : ty.size width ≤ 8
  /-- the type holds no reference -/
  noRef : Ty.holdsRef ty = false
  /-- the slot holds a word whose low bytes encode the value -/
  word : ∃ w bytes, fst.frame.slots slot = BitVec.ofNat width.bits w ∧ w < 2 ^ width.bits ∧
    ty.encode width v = some bytes ∧ w % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes

/-- The code of a parameter kept in the data block puts its bytes' address in a fresh slot and
writes the word's bytes there, which then hold the value, keeping `Inv` and the slots before. -/
theorem FrameParam.reach {width : Width} {e : Entry width} {scope : Scope} {slot : Nat}
    {a a₁ a₂ : Alloc} {st : State} {fst : Flat.State width.bits} {ty : Ty} {v : Val}
    {off : Nat} {store : Flat.Stmt} (ready : FrameParam e scope slot a st fst ty v)
    (alloc : allocData width ty a = .ok (off, a₁))
    (write : wordToBytes (ty.size width) (.slot slot) a₁.nextSlot 0
      { a₁ with nextSlot := a₁.nextSlot + 1 } = .ok (store, a₂))
    (fits : a₂.dataMax ≤ e.flatFn.dataBytes) :
    ∃ fst', Reaches e.flat (seqs [.frameAddr a₁.nextSlot off, store]) fst fst' ∧
      Inv e.run scope { a with nextSlot := slot } st fst' ∧
      Holds width (homeIn e.run scope) fst' ⟨ty, .mem (e.dataAddr + off), false⟩ v ∧
      (∀ n, n < a.nextSlot → fst'.frame.slots n = fst.frame.slots n) ∧
      FreshHome e.run { a with nextSlot := slot } { a₂ with nextSlot := slot + 1 }
        ⟨ty, .frame off, false⟩ := by
  obtain ⟨inv, slotBelow, small, noRef, w, bytes, word, wSmall, enc, rep⟩ := ready
  have bits := inv.runOk.bits
  obtain ⟨lo, top, sameSlot⟩ := allocData_ok alloc
  have g₁ := grows_allocData width ty a _ _ alloc
  have g₂ := (show Grows (wordToBytes (ty.size width) (.slot slot) a₁.nextSlot 0) by grows) _ _ _
    write
  have len := (Layout.roundTrip width _ _ _ enc).1
  have pow : 2 ^ width.bits = 2 ^ 64 := by rw [bits]
  have blockEnd : e.dataAddr + e.flatFn.dataBytes ≤ 2 ^ 64 := pow ▸ inv.runOk.blockEnd
  have dataTop := g₁.fit inv.allocated.top
  have room : off + ty.size width ≤ e.flatFn.dataBytes := by
    have := g₂.size; simp only at this; omega
  -- the address of the bytes goes to a fresh slot, and the word's bytes are written there
  let addrWord : Word width.bits := BitVec.ofNat width.bits (fst.frame.dataAddr + off)
  let fst₁ : Flat.State width.bits := { fst with frame := fst.frame.set a₁.nextSlot addrWord }
  have addr : (fst₁.frame.slots a₁.nextSlot).toNat + 0 =
      (e.dataAddr + off) % 2 ^ 64 := by
    simp [fst₁, addrWord, inv.dataAddr, Entry.run, pow]
  have wordAt : (Flat.Operand.slot slot).eval fst₁.frame = BitVec.ofNat width.bits w := by
    simp [fst₁, Nat.ne_of_lt (sameSlot ▸ slotBelow), word]
  obtain ⟨fst', reach, fresh⟩ := wordToBytes_reaches (ctx := e.flat) write
    { bits, dstBelow := by simp, wordBelow := fun n h => by cases h; simp; omega, small
      fits := by
        rw [addr]
        rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
        · rw [zero]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      writable := by
        rw [addr]
        rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
        · simp [zero, Memory.writable]
        · rw [Nat.mod_eq_of_lt (by omega)]
          exact (frame_access inv.regions (by simp [Entry.run]) (by simp [Entry.run]; omega)).2 }
  rw [wordAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wSmall, addr] at fresh
  -- the new bytes share none with a cell, as a new variable's would not
  have home : FreshHome e.run { a with nextSlot := slot } { a₂ with nextSlot := slot + 1 }
      ⟨ty, .frame off, false⟩ :=
    { grows := ⟨by simp, Nat.le_trans g₁.top g₂.top, Nat.le_trans g₁.size g₂.size,
        fun h => g₂.fit (g₁.fit h), Nat.le_trans g₁.align g₂.align⟩
      fits := fits
      slots := by simp [varCell, Cell.slots]
      bytes := fun o h => by
        cases h
        refine ⟨lo, show off + ty.size width ≤ a₂.dataTop from ?_⟩
        rw [← top]; simpa using g₂.top }
  have span := home.span inv (s := ⟨e.dataAddr + off, ty.size width, false⟩)
    (by simp [varCell, Cell.span, Entry.run])
  have inv₁ : Inv e.run scope { a with nextSlot := slot } st fst₁ :=
    (OnlyFresh.set (by simp; omega) _).inv inv
  have inv₂ := inv₁.writeApart (addr := (e.dataAddr + off) % 2 ^ 64)
    (data := Memory.natBytes w (ty.size width))
    (fun c hc s hs => by
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
      · simp [Span.disjoint, zero]
      · rw [Nat.mod_eq_of_lt (by omega), Span.disjoint_comm]
        simpa [Span.disjoint] using span.1 c hc s hs)
    (fun x lo' hi' => by
      have pos : 0 < ty.size width := by simp at hi'; omega
      rw [Nat.mod_eq_of_lt (by omega)] at lo' hi'
      exact .inl (span.2.2.2.2.2 x (by simp [Span.contains] at hi' ⊢; omega)))
  refine ⟨fst', (Reaches.frameAddr fst _ off).seqs_cons reach,
    (fresh.mono (by simp; omega)).inv inv₂, ?_, fun n lt => ?_, home⟩
  · -- the bytes written are the value's encoding
    unfold Holds
    refine ⟨bytes, by rw [Ty.encodeIn_eq width _ _ noRef]; exact enc, ?_⟩
    rw [fresh.mem]
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
      simp [Memory.readBytes]
    · rw [Nat.mod_eq_of_lt (by omega), ← len,
        natBytes_of_word rep]
      exact readBytes_writeBytes_self _ _ _
  · rw [fresh.slots n (by simp; omega)]
    simp [fst₁, Nat.ne_of_lt (sameSlot ▸ lt)]

/-- Where the code of the parameters stands before the parameters `tys` of classes `classes`, with
values `vals` and words `words`, the first word in slot `slot`, and their targets' cells at the
levels from `next`: the parameters before are bound, `Inv` holds with the slots from `slot` not
yet in use, and those slots hold the words. This is proof-only evidence. -/
structure ParamsAt {width : Width} (e : Entry width) (tys : List Ty) (classes : List ParamClass)
    (vals : List Val) (words : List Nat) (slot next : Nat) (a : Alloc) (scope : Scope)
    (st : State) (fst : Flat.State width.bits) : Prop where
  /-- the states are related -/
  inv : Inv e.run scope { a with nextSlot := slot } st fst
  /-- the classes are the types' -/
  classOk : ∃ index, paramClasses width index tys = .ok classes
  /-- the words and the caller's memory represent the values -/
  represents : (argsView width e.mem classes tys vals words).represents = true
  /-- the slots from `slot` hold the words -/
  held : ∀ (j : Nat) (h : j < words.length),
    fst.frame.slots (slot + j) = BitVec.ofNat width.bits words[j]
  /-- the words fit in a machine word -/
  small : ∀ w ∈ words, w < 2 ^ width.bits
  /-- the words' slots were allocated before -/
  below : slot + words.length ≤ a.nextSlot
  /-- the targets' cells are at the levels from `next` -/
  targets : ∀ (k : Nat) (c : Cell),
    (targetCells tys vals (argsView width e.mem classes tys vals words).spans)[k]? = some c →
      cellAt (cellsOf e.run scope) (next + k) = some c

/-- What binding one parameter of `wc` words leaves after its code: `Inv` before it is bound, a
new home that holds its value, which points below its cell, and the slots of the words after it
kept. This is proof-only evidence. -/
structure Bound {width : Width} (e : Entry width) (scope : Scope) (slot wc : Nat) (a a₁ : Alloc)
    (st : State) (fst fst₁ : Flat.State width.bits) (nv : Var) (pv : Val) : Prop where
  /-- the states are related -/
  inv : Inv e.run scope { a with nextSlot := slot } st fst₁
  /-- the parameter's home is new -/
  home : FreshHome e.run { a with nextSlot := slot } { a₁ with nextSlot := slot + wc } nv
  /-- the home holds the parameter's value -/
  holds : Holds width (homeIn e.run scope) fst₁ (varCell e.dataAddr nv) pv
  /-- the value points below its cell -/
  below : Borrow.NoAlias.pointsBelow st.cells.length pv = true
  /-- the words after the parameter's keep their slots -/
  slots : ∀ n, slot + wc ≤ n → n < a.nextSlot → fst₁.frame.slots n = fst.frame.slots n

/-- Binding a parameter moves `ParamsAt` to the parameters after it. -/
theorem ParamsAt.next {width : Width} {e : Entry width} {ty : Ty} {tys : List Ty}
    {cls : ParamClass} {classes : List ParamClass} {v pv : Val} {vals : List Val}
    {words : List Nat} {slot next : Nat} {a a₁ : Alloc} {scope : Scope} {st : State}
    {fst fst₁ : Flat.State width.bits} {nv : Var} {pre : List Cell}
    (at_ : ParamsAt e (ty :: tys) (cls :: classes) (v :: vals) words slot next a scope st fst)
    (bound : Bound e scope slot cls.wordCount a a₁ st fst fst₁ nv pv)
    (wcLe : cls.wordCount ≤ words.length) (grows : a.nextSlot ≤ a₁.nextSlot)
    (shift : ∀ spans, targetCells (ty :: tys) (v :: vals)
      ((paramView width e.mem cls ty v (words.take cls.wordCount)).span.toList ++ spans) =
        pre ++ targetCells tys vals spans) :
    ParamsAt e tys classes vals (words.drop cls.wordCount) (slot + cls.wordCount)
      (next + pre.length) a₁ (scope.push nv) (st.push pv) fst₁ := by
  obtain ⟨inv, ⟨index, cls'⟩, rep, held, small, below, targets⟩ := at_
  simp only [paramClasses, bind, Except.bind] at cls'
  split at cls'; · cases cls'
  split at cls'; · cases cls'
  simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq] at cls'
  obtain ⟨rfl, rfl⟩ := cls'
  simp only [argsView, Bool.and_eq_true] at rep targets
  have down : Borrow.NoAlias.pointsDown (st.push pv) = true := by
    have := pointsDown_iff.1 inv.refsDown
    refine pointsDown_iff.2 fun i w h => ?_
    cases i with
    | zero =>
      simp only [State.push, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simpa [State.push] using bound.below
    | succ i =>
      simp only [State.push, List.length_cons, List.getElem?_cons_succ] at h ⊢
      rw [show st.cells.length + 1 - 1 - (i + 1) = st.cells.length - 1 - i by omega]
      exact this i w h
  refine ⟨bound.inv.push bound.home bound.holds down, ⟨_, ‹_›⟩, rep.2, fun j h => ?_,
    fun w h => small w (List.mem_of_mem_drop h), by simp; omega, fun k c h => ?_⟩
  · simp only [List.length_drop] at h
    rw [Nat.add_assoc, bound.slots _ (by omega) (by omega), held _ (by omega)]
    simp
  · have whole := targets (pre.length + k) c (by
      rw [shift, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h)
    rw [cellsOf_push, Nat.add_assoc, cellAt_cons _ (by
      unfold cellAt at whole; split at whole <;> simp_all)]
    exact whole

/-- A parameter kept in its own slots, which are the slots from its first word's, has a new
home. -/
theorem FreshHome.ofSlots {width : Width} {run : Run width} {a a₁ : Alloc} {slot wc : Nat}
    {nv : Var} (g : Alloc.Grows a a₁) (fits : a₁.dataMax ≤ run.dataBytes)
    (slots : ∀ n ∈ (varCell run.dataAddr nv).slots, slot ≤ n ∧ n < slot + wc)
    (notFrame : ∀ off, nv.home ≠ .frame off) :
    FreshHome run { a with nextSlot := slot } { a₁ with nextSlot := slot + wc } nv :=
  ⟨⟨by simp, g.top, g.size, g.fit, g.align⟩, fits, slots, fun off h => absurd h (notFrame off)⟩

/-- A parameter passed in one word and kept in the data block is bound by its code, which
`FrameParam.reach` follows, leaving `ParamsAt` for the parameters after it. -/
theorem ParamsAt.frame {width : Width} {e : Entry width} {ty : Ty} {tys : List Ty} {b : Nat}
    {classes : List ParamClass} {v : Val} {vals : List Val} {words : List Nat}
    {slot next count off : Nat} {a a₁ a₃ a' : Alloc} {scope : Scope} {st : State}
    {fst : Flat.State width.bits} {store : Flat.Stmt} {rest : Params}
    (at_ : ParamsAt e (ty :: tys) (.word b :: classes) (v :: vals) words slot next a scope st fst)
    (ready : FrameParam e scope slot a st fst ty v) (sized : b = ty.size width)
    (byRef : ty.isByRef = false) (wcLe : 1 ≤ words.length)
    (alloc : allocData width ty a = .ok (off, a₁))
    (write : wordToBytes b (.slot slot) a₁.nextSlot 0 { a₁ with nextSlot := a₁.nextSlot + 1 } =
      .ok (store, a₃))
    (restOk : lowerParams width e.fn.body tys classes (slot + 1) count a₃ = .ok (rest, a'))
    (fits : a'.dataMax ≤ e.flatFn.dataBytes) :
    ∃ fst₁, Reaches e.flat (seqs [.frameAddr a₁.nextSlot off, store]) fst fst₁ ∧
      ParamsAt e tys classes vals (words.drop 1) (slot + 1) (next + ([] : List Cell).length) a₃
        (scope.push ⟨ty, .frame off, false⟩) (st.push v) fst₁ := by
  subst sized
  have g := grows_lowerParams width e.fn.body tys classes _ _ _ _ _ restOk
  have refFree : Borrow.NoAlias.refFree v = true :=
    let ⟨_, _, _, _, enc, _⟩ := ready.word; Borrow.NoAlias.encode_refFree width _ _ _ enc
  obtain ⟨fst₁, reach, inv, holds, slots, home⟩ := ready.reach alloc write
    (Nat.le_trans g.size fits)
  have g₁ := grows_allocData width ty a _ _ alloc
  have g₃ := (show Grows (wordToBytes (ty.size width) (.slot slot) a₁.nextSlot 0) by grows) _ _ _
    write
  exact ⟨fst₁, reach, at_.next (cls := .word (ty.size width))
    ⟨inv, home, by simpa [varCell] using holds,
      Borrow.NoAlias.pointsBelow_mono (Nat.zero_le _) _ refFree,
      fun n _ lt => slots n lt⟩
    wcLe (by have := g₁.slots; have := g₃.slots; simp at this; omega)
    (fun spans => by
      rw [paramView_span byRef]
      cases ty <;> simp_all [Ty.isByRef, targetCells])⟩

/-- The code of one parameter binds it, leaving `ParamsAt` for the parameters after it, whose
code is lowered from there. -/
theorem ParamsAt.step {width : Width} {e : Entry width} {ty : Ty} {tys : List Ty}
    {cls : ParamClass} {classes : List ParamClass} {v : Val} {vals : List Val}
    {words : List Nat} {slot next count : Nat} {a a' : Alloc} {scope : Scope}
    {st : State} {fst : Flat.State width.bits} {en : EntryCells} {params : Params}
    (at_ : ParamsAt e (ty :: tys) (cls :: classes) (v :: vals) words slot next a scope st fst)
    (lowered : lowerParams width e.fn.body (ty :: tys) (cls :: classes) slot count a =
      .ok (params, a'))
    (entry : entryCells (ty :: tys) (v :: vals) next = some en)
    (fits : a'.dataMax ≤ e.flatFn.dataBytes) :
    ∃ (nv : Var) (code : Flat.Stmt) (rest : Params) (a₁ : Alloc) (fst₁ : Flat.State width.bits)
      (pv : Val) (pre : List Cell) (later : EntryCells),
      params = ⟨nv :: rest.vars, .seq code rest.entry⟩ ∧
      lowerParams width e.fn.body tys classes (slot + cls.wordCount) count a₁ = .ok (rest, a') ∧
      Reaches e.flat code fst fst₁ ∧
      ParamsAt e tys classes vals (words.drop cls.wordCount) (slot + cls.wordCount)
        (next + pre.length) a₁ (scope.push nv) (st.push pv) fst₁ ∧
      entryCells tys vals (next + pre.length) = some later ∧ en.params = pv :: later.params ∧
      cls.wordCount ≤ words.length ∧ nv.ty = ty ∧ nv.writable = false := by
  obtain ⟨index, clsOk⟩ := at_.classOk
  simp only [paramClasses, bind, Except.bind] at clsOk
  split at clsOk; · cases clsOk
  rename_i c hc
  split at clsOk; · cases clsOk
  simp only [pure, Except.pure, Except.ok.injEq, List.cons.injEq] at clsOk
  obtain ⟨rfl, -⟩ := clsOk
  have here := at_.represents
  simp only [argsView, Bool.and_eq_true] at here
  replace here := here.1
  have inv := at_.inv
  have bits := inv.runOk.bits
  have held := at_.held
  have small := at_.small
  have below := at_.below
  -- the parameter's first word, when it has one
  have first : ∀ w rest, words.take c.wordCount = w :: rest → rest.length + 1 = c.wordCount →
      c.wordCount ≤ words.length ∧ fst.frame.slots slot = BitVec.ofNat width.bits w ∧
        w < 2 ^ width.bits ∧ slot < a.nextSlot :=
    fun w rest h hl => by
      have len := congrArg List.length h
      simp only [List.length_take, List.length_cons] at len
      have pos : 0 < words.length := by omega
      have w0 : words[0] = w := by
        have := congrArg List.head? h; simp [List.head?_take] at this
        cases words <;> simp_all
      exact ⟨by omega, by simpa [w0] using held 0 pos, small w (w0 ▸ List.getElem_mem pos),
        by omega⟩
  cases ty with
  | unit =>
    simp only [ParamClass.ofTy, Except.ok.injEq] at hc
    subst hc
    simp only [lowerParams, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := lowered
    have g := grows_lowerParams width e.fn.body tys classes _ _ _ _ _ restOk
    simp only [entryCells, Option.map_eq_some_iff] at entry
    obtain ⟨later, laterOk, rfl⟩ := entry
    simp only [ParamClass.wordCount, List.take_zero, paramView, beq_iff_eq] at here
    subst here
    exact ⟨_, _, rest, a, fst, .unit, [], later, rfl, restOk, Reaches.skip fst,
      at_.next ⟨inv, FreshHome.ofSlots (Alloc.Grows.refl a) (Nat.le_trans g.size fits)
          (by simp [varCell, Cell.slots]) (by simp), by simp [varCell, Holds], rfl,
          fun _ _ _ => rfl⟩
        (Nat.zero_le _) (Nat.le_refl _)
        (fun spans => by rw [paramView_span rfl]; simp [targetCells]),
      laterOk, rfl, Nat.zero_le _, rfl, rfl⟩
  | scalar s =>
    have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
    have sBytes : s.bytes width ≤ 8 := by cases s <;> simp [Scalar.bytes, bytes8]
    simp only [ParamClass.ofTy, bytes8, sBytes, ↓reduceIte, Except.ok.injEq] at hc
    subst hc
    simp only [entryCells, Option.map_eq_some_iff] at entry
    obtain ⟨later, laterOk, rfl⟩ := entry
    obtain ⟨w, hw⟩ : ∃ w, words.take (ParamClass.word (s.bytes width)).wordCount = [w] := by
      cases hw : words.take (ParamClass.word (s.bytes width)).wordCount with
      | nil => simp [hw, paramView] at here
      | cons x r => cases r <;> simp_all [paramView]
    obtain ⟨wcLe, slotWord, wSmall, slotBelow⟩ := first w [] hw rfl
    replace hw : words.take 1 = [w] := hw
    -- the word's low bytes are the scalar's number
    obtain ⟨n, rfl, nLt, rep⟩ : ∃ n, v = .scalar s n ∧ n < s.size width ∧
        w % 2 ^ (8 * s.bytes width) = n := by
      simp only [ParamClass.wordCount, paramView, hw] at here
      cases v <;> simp [Ty.encode] at here
      rename_i s' n
      by_cases ok : s = s' ∧ n < s.size width
      · obtain ⟨rfl, lt⟩ := ok
        simp only [lt, and_self, ↓reduceIte, beq_iff_eq, Layout.bytesToNat_natBytes] at here
        refine ⟨n, rfl, lt, here.trans (Nat.mod_eq_of_lt ?_)⟩
        exact Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
      · simp [ok] at here
    simp only [lowerParams] at lowered
    split at lowered
    · -- a borrowed scalar is kept in the data block
      simp only [M.bind_ok, M.pure_ok] at lowered
      obtain ⟨off, a₁, alloc, t, a₂, fresh, store, a₃, write, _, _, ⟨rfl, rfl⟩, rest, _, restOk,
        rfl, rfl⟩ := lowered
      obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 fresh
      have nSmall := Nat.lt_of_lt_of_le nLt (Layout.scalar_size_le width s)
      obtain ⟨fst₁, reach, nextAt⟩ := at_.frame
        ⟨inv, slotBelow, by simpa [Ty.size, Ty.shape] using sBytes, rfl,
          w, Memory.natBytes n (s.bytes width), slotWord, wSmall, by simp [Ty.encode, nLt],
          by simpa [Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt nSmall, Nat.pow_mul] using rep⟩
        (by simp [Ty.size, Ty.shape]) rfl wcLe alloc write restOk fits
      exact ⟨_, _, rest, a₃, fst₁, _, [], later, rfl, restOk, reach, nextAt, laterOk, rfl, wcLe, rfl, rfl⟩
    · -- an unborrowed scalar stays in its slot, cut to its bytes when it is narrower than a word
      have bind : ∀ {code : Flat.Stmt} {fst₁ : Flat.State width.bits} {rest : Params},
          lowerParams width e.fn.body tys classes (slot + 1) count a = .ok (rest, a') →
          Reaches e.flat code fst fst₁ →
          Inv e.run scope { a with nextSlot := slot } st fst₁ →
          fst₁.frame.slots slot = BitVec.ofNat width.bits n →
          (∀ m, slot + 1 ≤ m → fst₁.frame.slots m = fst.frame.slots m) →
          ∃ (nv : Var) (code' : Flat.Stmt) (rest' : Params) (a₁ : Alloc)
            (fst₁ : Flat.State width.bits) (pv : Val) (pre : List Cell) (later' : EntryCells),
            ({ vars := ⟨.scalar s, .slot slot, false⟩ :: rest.vars, entry := code.seq rest.entry } :
              Params) = ⟨nv :: rest'.vars, .seq code' rest'.entry⟩ ∧
            lowerParams width e.fn.body tys classes (slot + 1) count a₁ = .ok (rest', a') ∧
            Reaches e.flat code' fst fst₁ ∧
            ParamsAt e tys classes vals (words.drop 1) (slot + 1) (next + pre.length) a₁
              (scope.push nv) (st.push pv) fst₁ ∧
            entryCells tys vals (next + pre.length) = some later' ∧
            Val.scalar s n :: later.params = pv :: later'.params ∧ 1 ≤ words.length ∧
            nv.ty = .scalar s ∧ nv.writable = false :=
        fun restOk reach inv₁ value kept =>
          have g := grows_lowerParams width e.fn.body tys classes _ _ _ _ _ restOk
          ⟨_, _, _, a, _, .scalar s n, [], later, rfl, restOk, reach,
            at_.next (cls := .word (s.bytes width))
              ⟨inv₁, FreshHome.ofSlots (Alloc.Grows.refl a) (Nat.le_trans g.size fits)
                (by simp [varCell, Cell.slots, ParamClass.wordCount]) (by simp),
                by simpa [varCell, Holds, Ty.admits, wordOf, nLt] using value, rfl,
                fun m lo _ => kept m lo⟩
              wcLe (Nat.le_refl _) (fun spans => by rw [paramView_span rfl]; simp [targetCells]),
            laterOk, rfl, wcLe, rfl, rfl⟩
      have wn : w < 2 ^ 64 := bits ▸ wSmall
      have nSmall : n < 2 ^ 64 := by rw [← rep]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) wn
      split at lowered
      · simp only [M.bind_ok, M.pure_ok] at lowered
        obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := lowered
        refine bind restOk (Reaches.bin fst _ _ _ _)
          ((OnlyFresh.set (by simp) _).inv inv) ?_ (fun m lo => by simp; omega)
        rename_i narrow
        simp only [Frame.set_slots, ↓reduceIte, Operand.eval_slot, Operand.eval_imm, slotWord,
          Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat, bits]
        rw [Nat.mod_eq_of_lt wn, Nat.mod_eq_of_lt (by
            have : 2 ^ (8 * s.bytes width) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
            omega),
          Nat.and_two_pow_sub_one_eq_mod, rep, Nat.mod_eq_of_lt nSmall]
      · simp only [M.bind_ok, M.pure_ok] at lowered
        obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := lowered
        rename_i wide
        have eight : s.bytes width = 8 := by omega
        rw [eight, Nat.mod_eq_of_lt wn] at rep
        exact bind restOk (Reaches.skip fst) inv (by rw [slotWord, rep]) (fun _ _ => rfl)
  | ref ex target =>
    simp only [ParamClass.ofTy] at hc
    split at hc; · cases hc
    simp only [Except.ok.injEq] at hc
    subst hc
    simp only [lowerParams, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := lowered
    have g := grows_lowerParams width e.fn.body tys classes _ _ _ _ _ restOk
    simp only [entryCells, Option.map_eq_some_iff] at entry
    obtain ⟨later, laterOk, rfl⟩ := entry
    -- the word is the address of the target, whose cell is at level `next`
    obtain ⟨addr, hw⟩ : ∃ addr, words.take ParamClass.ref.wordCount = [addr] := by
      cases hw : words.take ParamClass.ref.wordCount with
      | nil => simp [hw, paramView] at here
      | cons addr rest => cases rest <;> simp_all [paramView]
    obtain ⟨wcLe, slotWord, -, -⟩ := first addr [] hw rfl
    replace hw : words.take 1 = [addr] := hw
    obtain ⟨bytes, henc⟩ : ∃ bytes, target.encode width v = some bytes := by
      cases henc : target.encode width v <;> simp_all [paramView, ParamClass.wordCount]
    have cell := at_.targets 0 ⟨target, .mem addr, ex⟩
      (by simp [argsView, paramView, hw, henc, targetCells, ParamClass.wordCount])
    rw [Nat.add_zero] at cell
    have home : homeIn e.run scope ⟨next, []⟩ = some ⟨addr, target, ex⟩ := by
      simp [homeIn, pathHome, cell, selAddr]
    have lt : next < st.cells.length := by
      rw [inv.cells.1]; unfold cellAt at cell; split at cell <;> simp_all
    exact ⟨_, _, rest, a, fst, .ref ⟨next, []⟩, [⟨target, .mem addr, ex⟩], later, rfl, restOk,
      Reaches.skip fst,
      at_.next ⟨inv, FreshHome.ofSlots (Alloc.Grows.refl a) (Nat.le_trans g.size fits)
          (by simp [varCell, Cell.slots, ParamClass.wordCount]) (by simp),
          by simpa [varCell, Holds, Ty.admits, wordOf, refAddr, home] using slotWord,
          by simpa [Borrow.NoAlias.pointsBelow] using lt, fun _ _ _ => rfl⟩
        wcLe (Nat.le_refl _)
        (fun spans => by simp [paramView, hw, henc, targetCells, ParamClass.wordCount]),
      laterOk, rfl, wcLe, rfl, rfl⟩
  | slice ex elem =>
    simp only [ParamClass.ofTy] at hc
    split at hc; · cases hc
    simp only [Except.ok.injEq] at hc
    subst hc
    simp only [lowerParams, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨_, _, ⟨rfl, rfl⟩, rest, _, restOk, rfl, rfl⟩ := lowered
    have g := grows_lowerParams width e.fn.body tys classes _ _ _ _ _ restOk
    obtain ⟨elems, rfl⟩ : ∃ elems, v = .agg elems := by cases v <;> simp_all [entryCells]
    simp only [entryCells, Option.map_eq_some_iff] at entry
    obtain ⟨later, laterOk, rfl⟩ := entry
    -- the words are the address and the length of the elements, whose cell is at level `next`
    obtain ⟨addr, len, hw⟩ : ∃ addr len, words.take ParamClass.slice.wordCount = [addr, len] := by
      cases hw : words.take ParamClass.slice.wordCount with
      | nil => simp [hw, paramView] at here
      | cons x r => rcases r with _ | ⟨y, _ | ⟨z, r⟩⟩ <;> simp_all [paramView]
    obtain ⟨wcLe, slotWord, -, -⟩ := first addr [len] hw rfl
    replace hw : words.take 2 = [addr, len] := hw
    obtain ⟨bytes, henc⟩ : ∃ bytes,
        (Ty.arr elem elems.length).encode width (.agg elems) = some bytes := by
      cases henc : (Ty.arr elem elems.length).encode width (.agg elems) <;>
        simp_all [paramView, ParamClass.wordCount]
    have lenEq : len = elems.length := by
      simp [paramView, hw, henc, ParamClass.wordCount] at here; exact here.1.1
    subst lenEq
    have second : words[1]? = some elems.length := by
      have := congrArg (·[1]?) hw; simpa using this
    have lenWord := held 1 (by simp [ParamClass.wordCount] at wcLe; omega)
    rw [(List.getElem_eq_iff _).2 second] at lenWord
    have lenSmall := small _ (List.mem_of_getElem? second)
    have cell := at_.targets 0 ⟨.arr elem elems.length, .mem addr, ex⟩
      (by simp [argsView, paramView, hw, henc, targetCells, ParamClass.wordCount])
    rw [Nat.add_zero] at cell
    have home : homeIn e.run scope ⟨next, []⟩ = some ⟨addr, .arr elem elems.length, ex⟩ := by
      simp [homeIn, pathHome, cell, selAddr]
    have lt : next < st.cells.length := by
      rw [inv.cells.1]; unfold cellAt at cell; split at cell <;> simp_all
    exact ⟨_, _, rest, a, fst, .slice ⟨next, []⟩ 0 elems.length,
      [⟨.arr elem elems.length, .mem addr, ex⟩], later, rfl, restOk, Reaches.skip fst,
      at_.next ⟨inv, FreshHome.ofSlots (Alloc.Grows.refl a) (Nat.le_trans g.size fits)
          (by simp [varCell, Cell.slots, ParamClass.wordCount]) (by simp),
          by simpa [varCell, Holds, SliceHolds, home] using ⟨lenSmall, slotWord, lenWord⟩,
          by simpa [Borrow.NoAlias.pointsBelow] using lt, fun _ _ _ => rfl⟩
        wcLe (Nat.le_refl _)
        (fun spans => by simp [paramView, hw, henc, targetCells, ParamClass.wordCount]),
      laterOk, rfl, wcLe, rfl, rfl⟩
  | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
    -- an aggregate of at most a word is kept in the data block
    simp only [ParamClass.ofTy] at hc
    split at hc; · cases hc
    rename_i noRef
    split at hc <;> try (cases hc; done)
    rename_i fitsWord
    simp only [Except.ok.injEq] at hc
    subst hc
    simp only [entryCells, Option.map_eq_some_iff] at entry
    obtain ⟨later, laterOk, rfl⟩ := entry
    obtain ⟨w, hw⟩ : ∃ w, words.take 1 = [w] := by
      cases hw : words.take 1 with
      | nil => simp [hw, paramView, ParamClass.wordCount] at here
      | cons x r => cases r <;> simp_all [paramView, ParamClass.wordCount]
    obtain ⟨wcLe, slotWord, wSmall, slotBelow⟩ := first w [] hw rfl
    obtain ⟨bytes, enc, rep⟩ : ∃ bytes, Ty.encode width _ v = some bytes ∧
        w % 2 ^ (8 * bytes.length) = Layout.bytesToNat bytes := by
      simp only [ParamClass.wordCount, paramView, hw] at here
      split at here
      · rename_i bytes enc
        exact ⟨bytes, enc, by simpa [← (Layout.roundTrip width _ _ _ enc).1] using here⟩
      · cases here
    simp only [lowerParams, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨off, a₁, alloc, t, a₂, fresh, store, a₃, write, _, _, ⟨rfl, rfl⟩, rest, _, restOk,
      rfl, rfl⟩ := lowered
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 fresh
    obtain ⟨fst₁, reach, nextAt⟩ := at_.frame
      ⟨inv, slotBelow, by simp [Width.bytes, bits] at fitsWord; omega, by simpa using noRef,
        w, bytes, slotWord, wSmall, enc, rep⟩ rfl rfl wcLe alloc write restOk fits
    exact ⟨_, _, rest, a₃, fst₁, _, [], later, rfl, restOk, reach, nextAt, laterOk, rfl, wcLe, rfl, rfl⟩

/-- The code of the parameters binds each of them, as `Inv.push` binds a variable. -/
theorem ParamsAt.entry {width : Width} {e : Entry width} : ∀ {tys : List Ty}
    {classes : List ParamClass} {vals : List Val} {words : List Nat} {slot next count : Nat}
    {a a' : Alloc} {params : Params} {scope : Scope} {st : State}
    {fst : Flat.State width.bits} {en : EntryCells},
    ParamsAt e tys classes vals words slot next a scope st fst →
    lowerParams width e.fn.body tys classes slot count a = .ok (params, a') →
    entryCells tys vals next = some en →
    a'.dataMax ≤ e.flatFn.dataBytes →
    params.vars.map (·.ty) = tys ∧ (∀ v ∈ params.vars, v.writable = false) ∧
      ∃ fst', Reaches e.flat params.entry fst fst' ∧
      Inv e.run { scope with vars := params.vars.reverse ++ scope.vars }
        { a' with nextSlot := slot + words.length }
        { st with cells := en.params.reverse ++ st.cells } fst'
  | [], [], [], words, slot, next, count, a, a', params, scope, st, fst, en, at_, lowered,
      entry, fits => by
    simp only [lowerParams, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    obtain rfl : en = ⟨[], []⟩ := by simpa [entryCells] using entry.symm
    have none : words = [] := by
      have := at_.represents; cases words <;> simp_all [argsView]
    subst none
    exact ⟨rfl, by simp, fst, Reaches.skip fst, by simpa using at_.inv⟩
  | ty :: tys, cls :: classes, v :: vals, words, slot, next, count, a, a', params, scope, st,
      fst, en, at_, lowered, entry, fits => by
    obtain ⟨nv, code, rest, a₁, fst₁, pv, pre, later, rfl, restOk, reach, nextAt, laterOk,
      enParams, wcLe, nvTy, nvW⟩ := ParamsAt.step at_ lowered entry fits
    obtain ⟨tysEq, restW, fst', reachRest, inv⟩ := ParamsAt.entry nextAt restOk laterOk fits
    refine ⟨by simp [nvTy, tysEq], by simpa [nvW] using restW, fst', reach.seq reachRest, ?_⟩
    simp only [List.length_drop, Scope.push, State.push, enParams] at inv ⊢
    rw [show slot + cls.wordCount + (words.length - cls.wordCount) = slot + words.length by omega]
      at inv
    simpa using inv
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, entry, _
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, lowered, _, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, lowered, _, _
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, entry, _ => by
    first | simp [entryCells] at entry | simp [lowerParams, refuse, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at lowered

/-- The words after the hidden result pointer are those from its count on. -/
theorem Entry.paramWords_eq {width : Width} (e : Entry width) :
    paramWords e.conv e.words = e.words.drop e.hiddenCount := by
  cases h : e.conv.result <;> simp [paramWords, Entry.hiddenCount, h]

/-- At the end of the parameters' code, every parameter is bound and `Inv` holds of the scope
of the function's body, with the parameters' types. -/
theorem Entry.Ok.paramsInv {width : Width} {e : Entry width} (ok : e.Ok) {en : EntryCells}
    (hen : entryCells e.fn.sig.params e.vals 0 = some en) {params : Params} {a' : Alloc}
    (lowered : lowerParams width e.fn.body e.fn.sig.params e.conv.params e.hiddenCount
      e.fn.sig.params.length { nextSlot := e.conv.argWords } = .ok (params, a'))
    (fits : a'.dataMax ≤ e.flatFn.dataBytes) :
    params.vars.map (·.ty) = e.fn.sig.params ∧ (∀ v ∈ params.vars, v.writable = false) ∧
      ∃ fst', Reaches e.flat params.entry e.start fst' ∧
      Inv e.run { e.scope with vars := params.vars.reverse } a'
        { cells := en.params.reverse ++ en.targets.reverse, world := e.world, steps := 0 } fst' := by
  obtain ⟨len, rep, -, -, -⟩ := ok.parts
  obtain ⟨lc, ls, -⟩ := (ok.targets hen).get
  have hw := e.paramWords_eq
  have count : e.hiddenCount ≤ 1 := by unfold Entry.hiddenCount; split <;> simp
  have argWords : e.conv.argWords = e.hiddenCount + (paramWords e.conv e.words).length := by
    rw [hw, List.length_drop, ← len]
    have : e.hiddenCount ≤ e.words.length := by
      rw [len]; unfold Convention.argWords Entry.hiddenCount; split <;> simp_all
    omega
  have at_ : ParamsAt e e.fn.sig.params e.conv.params e.vals (paramWords e.conv e.words)
      e.hiddenCount 0 { nextSlot := e.conv.argWords } e.scope
      { cells := en.targets.reverse, world := e.world, steps := 0 } e.start :=
    { inv := ok.baseInv hen
      classOk := ⟨0, (ofSig_classes ok.conv).1⟩
      represents := rep
      held := fun j h => by
        simp only [hw, List.length_drop] at h
        simp [hw, Entry.start, Flat.Frame.entry, List.getD_eq_getElem?_getD,
          show e.hiddenCount + j < e.words.length by omega]
      small := fun w h => ok.small w (by rw [hw] at h; exact List.mem_of_mem_drop h)
      below := by show _ ≤ e.conv.argWords; omega
      targets := fun k c h => by
        change (targetCells e.fn.sig.params e.vals e.args.spans)[k]? = some c at h
        rw [cellsOf_scope, Nat.zero_add]
        have lt := (List.getElem?_eq_some_iff.1 h).1
        simp only [cellAt, List.length_reverse, lt, ↓reduceIte]
        rw [List.getElem?_reverse (by omega), Nat.sub_sub_self (by omega)]
        exact h }
  obtain ⟨tys, writable, fst', reach, inv⟩ := at_.entry lowered hen fits
  have g := grows_lowerParams width e.fn.body _ _ _ _ _ _ _ lowered
  rw [show e.scope.vars = [] from rfl, List.append_nil] at inv
  refine ⟨tys, writable, fst', reach,
    inv.realloc (inv.allocated.grow ⟨?_, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _⟩)⟩
  show e.hiddenCount + _ ≤ a'.nextSlot; have := g.slots; simp at this; omega

end Millipede.Lower.Sim
