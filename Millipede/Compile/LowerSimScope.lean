module

public import Millipede.Compile.LowerSimBytes
public import Millipede.Compile.BorrowSoundCall

/-!
# Entering and leaving a variable's scope in the simulation of lower

A `let`, a loop and a `match` arm bind a variable, and `Inv.push` extends `Inv` to the scope with
one more innermost cell, given a home allocated after the outer cells that holds the value;
`Inv.pop` drops the cell again. Both rest on `Holds.congrHome`: every reference points at an older
cell, so the cells below the new one hold their values whether or not it is in scope.

`ScopeBracket` packages the shared single-variable scope entry, body execution, and scope exit
via `Inv.push`, `DestOk.push`, `ScopeBracket.keepsPop`, and `Inv.pop` for `letIn`, `matchEnum`
arms, and `loop` counters.

`Inv.writeApart` shows that writing bytes that share none with a cell, and that the run may
change, keeps `Inv`, which is how writing fresh storage or the hidden result buffer keeps it. The
file also holds what `ret_sim` in `Compile/LowerSim.lean` needs of the lowering of `return`: the
result class of a type, `ofTy_ok`, the result words of a scalar and of bytes read from memory, and
the type `atomSrc` gives an atom, `atomSrc_typed`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias

/-! ## Levels of the store -/

/-- The cells of a scope with one more variable are its cell and the scope's. -/
public theorem cellsOf_push {width : Width} (run : Run width) (scope : Scope) (v : Var) :
    cellsOf run (scope.push v) = varCell width run.dataAddr v :: cellsOf run scope := by
  simp [cellsOf, Scope.push]

/-- A new innermost cell leaves the cells at the existing levels where they were. -/
public theorem cellAt_cons {cells : List Cell} {level : Nat} (cell : Cell)
    (lt : level < cells.length) : cellAt (cell :: cells) level = cellAt cells level := by
  simp only [cellAt, List.length_cons, show level < cells.length + 1 by omega, lt, ↓reduceIte]
  rw [show cells.length + 1 - 1 - level = (cells.length - 1 - level) + 1 by omega,
    List.getElem?_cons_succ]

/-- A new innermost cell leaves where the paths into the existing cells live. -/
private theorem pathHome_cons {width : Width} {cells : List Cell} {path : Path} (cell : Cell)
    (lt : path.root < cells.length) :
    pathHome width (cell :: cells) path = pathHome width cells path := by
  simp only [pathHome, cellAt_cons cell lt]

/-! ## Where references point -/

/-- Two functions agree on each element of a list, so mapping either gives the same. -/
public theorem mapM_congr {α β : Type} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (.head _), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

section congr

-- the width of a word
variable {width : Width}
-- two ways of finding where a path lives
variable {homeOf homeOf' : Path → Option PathHome}
-- the level below which they agree
variable {lvl : Nat}

mutual
/-- A value's encoding depends only on where the paths its references name live. -/
private theorem Ty.encodeIn_congr (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path) :
    (ty : Ty) →
      (v : Val) →
      pointsBelow lvl v = true → Ty.encodeIn width homeOf' ty v = Ty.encodeIn width homeOf ty v
  | .unit, _, _ | .scalar _, _, _ | .slice .., _, _ | .slots .., _, _ => by simp [Ty.encodeIn]
  | .arr elem _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    rw [mapM_congr _ fun x mem => Ty.encodeIn_congr agree elem x (allPointBelow_iff.1 h x mem)]
  | .struct fields _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    next elems => rw [TyList.encodeFieldsIn_congr agree fields elems 0 h]
  | .enum payloads _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    next tag payload => rw [TyList.encodeAtIn_congr agree payloads tag payload h]
  | .ref _ _, v, h => by
    cases v <;> simp only [Ty.encodeIn]
    rename_i p
    simp only [refAddr, agree p (by simpa [pointsBelow] using h)]
/-- A structure's encoding depends only on where the paths its references name live. -/
private theorem TyList.encodeFieldsIn_congr
    (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path) :
    (fields : TyList) →
      (vs : List Val) →
      (offset : Nat) →
      allPointBelow lvl vs = true →
        TyList.encodeFieldsIn width homeOf' fields vs offset =
          TyList.encodeFieldsIn width homeOf fields vs offset
  | .nil, _, _, _ | .cons _ _, [], _, _ => by simp [TyList.encodeFieldsIn]
  | .cons t ts, v :: rest, offset, h => by
    simp only [allPointBelow, Bool.and_eq_true] at h
    simp only [TyList.encodeFieldsIn, Ty.encodeIn_congr agree t v h.1,
      TyList.encodeFieldsIn_congr agree ts rest _ h.2]
/-- An enum payload's encoding depends only on where the paths its references name live. -/
private theorem TyList.encodeAtIn_congr
    (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path) :
    (payloads : TyList) →
      (tag : Nat) →
      (v : Val) →
      pointsBelow lvl v = true →
        TyList.encodeAtIn width homeOf' payloads tag v =
          TyList.encodeAtIn width homeOf payloads tag v
  | .nil, _, _, _ => by simp [TyList.encodeAtIn]
  | .cons t ts, 0, v, h => by simp only [TyList.encodeAtIn, Ty.encodeIn_congr agree t v h]
  | .cons t ts, k + 1, v, h => by
    simp only [TyList.encodeAtIn, TyList.encodeAtIn_congr agree ts k v h]
end

/-- Whether a cell holds a value depends only on where the paths the value's references name
live. -/
private theorem Holds.congrHome {fst : Flat.State width.bits} {cell : Cell} {v : Val}
    (agree : ∀ path, path.root < lvl → homeOf' path = homeOf path)
    (below : pointsBelow lvl v = true) (h : Holds width homeOf fst cell v) :
    Holds width homeOf' fst cell v := by
  have below₀ := below
  unfold Holds at h ⊢
  split at h <;> (try unfold wordOf at h ⊢) <;> (try split at h) <;>
    (try simp only [pointsBelow, decide_eq_true_eq, refAddr, SliceHolds] at below h ⊢)
  all_goals
    first
    | exact h
    | ( rcases h with ⟨b, enc, rd⟩
        exact ⟨b, (Ty.encodeIn_congr agree _ _ below₀).trans enc, rd⟩)
    | ( rw [agree _ below]
        exact h)

end congr

/-! ## Spans -/

/-- Two spans that share no byte are disjoint. -/
private theorem Span.disjoint_of_bytes {s t : Span}
    (apart : ∀ a, s.contains a = true → t.contains a = true → False) : s.disjoint t = true :=
  Classical.byContradiction fun h => by
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    exact
      apart (max s.addr t.addr)
        (by
          simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
          omega)
        (by
          simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
          omega)

/-- Disjointness of spans does not depend on their order. -/
public theorem Span.disjoint_comm (s t : Span) : s.disjoint t = t.disjoint s := by
  apply Bool.eq_iff_iff.2
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- The bytes of the data block below its size are readable and writable. -/
public theorem frame_access {mem : Memory} {dataAddr dataBytes addr len : Nat} {rest : List Region}
    (regions : mem.regions = frameRegion dataAddr dataBytes :: rest) (lo : dataAddr ≤ addr)
    (hi : addr + len ≤ dataAddr + dataBytes) :
    mem.readable addr len = true ∧ mem.writable addr len = true := by
  simp [Memory.readable, Memory.writable, regions, frameRegion, Region.contains]
  constructor <;> intros <;> omega

/-! ## References point down -/

/-- Every reference in the store points at a cell older than its own: the cell at index `i`,
level `length - 1 - i`, points below that level. -/
public theorem pointsDown_iff {st : State} :
    pointsDown st = true ↔
      ∀ i v, st.cells[i]? = some v → pointsBelow (st.cells.length - 1 - i) v = true := by
  simp only [pointsDown, State.cellAt, List.all_eq_true, List.mem_range]
  constructor
  · intro h i v hv
    have hi := (List.getElem?_eq_some_iff.1 hv).1
    have h' := h (st.cells.length - 1 - i) (by omega)
    simpa [show st.cells.length - 1 - i < st.cells.length by omega,
      show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega, hv] using h'
  · intro h level lt
    cases hc : st.cells[st.cells.length - 1 - level]?
    · simp
    · simp only [lt, ↓reduceIte]
      have hLvl : st.cells.length - 1 - (st.cells.length - 1 - level) = level := by omega
      rw [← hLvl]
      exact h _ _ hc

/-- A path into a cell of a scope lives where it did once a variable is pushed. -/
private theorem homeIn_push {width : Width} {run : Run width} {scope : Scope} {nv : Var}
    {path : Path} (lt : path.root < (cellsOf run scope).length) :
    homeIn run (scope.push nv) path = homeIn run scope path := by
  simp only [homeIn, cellsOf_push, pathHome_cons _ lt]

/-! ## Shared state contexts and scope bracketing -/

/-- Shared run and scope pair for lemmas that do not depend on allocator or state. This is data. -/
public structure RunScope (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope

/-- Shared run, scope, and allocator triple for `Keeps` lemmas. This is data. -/
public structure SimEnv (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc

/-- Expression simulation context starting from `Before`. This is data. -/
public structure BeforeCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered expression bundle -/
  low : Lowered
  /-- type- and borrow-checked expression bundle -/
  chk : Checked
  /-- Core expression being lowered -/
  exp : Exp
  /-- Core state before the expression -/
  state : State
  /-- Flat state before the expression -/
  flatState : Flat.State width.bits

/-- Target allocation, variable, and value for extending `Inv` by one pushed variable. This is
data. -/
public structure PushVar where
  /-- allocator state after allocating the variable -/
  alloc' : Alloc
  /-- newly bound variable -/
  nv : Var
  /-- Core value bound to `nv` -/
  val : Val

/-- Address and byte payload for `Inv.writeApart`. This is data. -/
public structure BytesWrite where
  /-- starting memory address -/
  addr : Nat
  /-- bytes written at `addr` -/
  data : List UInt8

/-- Shared state tuple for lemmas parameterized by a single `Inv` relation. This is data. -/
public structure InvStateCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Core state -/
  state : State
  /-- Flat state -/
  flatState : Flat.State width.bits

/-- Shared context for expression simulation lemmas starting from `Before`. This is data. -/
public structure ExpSimCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered expression bundle -/
  low : Lowered
  /-- type- and borrow-checked expression bundle -/
  chk : Checked
  /-- Core state before the expression -/
  state : State
  /-- Flat state before the expression -/
  flatState : Flat.State width.bits

/-- A run's first visit is the term's own. -/
public theorem visits_self (ctx : Core.Ctx) (e : Exp) (st : State) :
    (⟨e, st⟩ : Borrow.NoAlias.Visit) ∈ Borrow.NoAlias.visits ctx e st := by
  cases e <;> simp [Borrow.NoAlias.visits]

/-- `Inv` does not read whether the code is inside a loop. -/
public theorem Inv.withLoop {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (b : Bool) :
    Inv c.run { c.scope with inLoop := b } c.alloc c.state c.flatState :=
  { inv with
    allocated :=
      ⟨inv.allocated.slots, inv.allocated.hidden, inv.allocated.data, inv.allocated.top⟩ }

/-! ## Leaving a scope -/

/-- Dropping the innermost variable's cell keeps `Inv`, because the cells below it hold no
reference to it. The proof restricts each component of `Inv` to the tail of `cellsOf`. -/
public theorem Inv.pop {width : Width} {c : InvStateCtx width} {nv : Var}
    (inv : Inv c.run (c.scope.push nv) c.alloc c.state c.flatState) :
    Inv c.run c.scope c.alloc c.state.pop c.flatState := by
  have len := inv.cells.1
  rw [cellsOf_push, List.length_cons] at len
  have down := pointsDown_iff.1 inv.refsDown
  have mem : ∀ cell ∈ cellsOf c.run c.scope, cell ∈ cellsOf c.run (c.scope.push nv) := fun cell h =>
    by simp [cellsOf_push, h]
  refine
    { inv with
      cells :=
        ⟨by simp [State.pop, len], fun i cell v hc hv => by
          simp only [State.pop, List.getElem?_tail] at hv
          have lt := (List.getElem?_eq_some_iff.1 hc).1
          exact
            (inv.cells.2 (i + 1) cell v (by simpa [cellsOf_push] using hc) hv).congrHome
              (fun _ lt => (homeIn_push lt).symm)
              (pointsBelow_mono (by omega) v (down (i + 1) v hv))⟩
      slots := (List.nodup_append.1 (by simpa [cellsOf_push] using inv.slots)).2.1
      allocated :=
        { inv.allocated with
          slots := fun n h => inv.allocated.slots n (by simp [cellsOf_push, h])
          data := fun v h => inv.allocated.data v (List.mem_cons_of_mem _ h) }
      apart := fun i j ne s t hs ht =>
        inv.apart (i + 1) (j + 1) (by omega) s t (by simpa [cellsOf_push] using hs)
          (by simpa [cellsOf_push] using ht)
      spans := fun cell h => inv.spans cell (mem cell h)
      hiddenBuf := fun bytes h =>
        let ⟨hEnd, hWr, hRest⟩ := inv.hiddenBuf bytes h
        ⟨hEnd, hWr, hRest.1, fun cell hc => hRest.2 cell (mem cell hc)⟩
      refsDown :=
        pointsDown_iff.2 fun i v hv => by
          cases hcs : c.state.cells with
          | nil => simp [State.pop, hcs] at hv
          | cons _ cs =>
            simp only [State.pop, hcs, List.tail_cons] at hv ⊢
            simpa [hcs, show cs.length - (i + 1) = cs.length - 1 - i by omega] using
              down (i + 1) v (by simpa [hcs] using hv) }

/-! ## Entering a scope -/

/-- What a new variable's home must be for `Inv` to extend to it: its slots and bytes were
allocated from `alloc` on and before `alloc'`, which fits in the data block. This is proof-only
evidence. -/
public structure FreshHome {width : Width} (run : Run width) (alloc alloc' : Alloc) (nv : Var) :
    Prop where
  /-- the allocation state grows -/
  grows : Alloc.Grows alloc alloc'
  /-- the data block holds what is allocated -/
  fits : alloc'.dataMax ≤ run.dataBytes
  /-- the variable's slots are new -/
  slots : ∀ n ∈ (varCell width run.dataAddr nv).slots, alloc.nextSlot ≤ n ∧ n < alloc'.nextSlot
  /-- the variable's bytes are new -/
  bytes :
    ∀ off, nv.home = .frame off → alloc.dataTop ≤ off ∧ off + nv.ty.size width ≤ alloc'.dataTop

/-- New storage from a later allocation state is new from an earlier one. -/
public theorem FreshHome.mono {width : Width} {run : Run width} {a b c : Alloc} {nv : Var}
    (h : FreshHome run b c nv) (grows : Alloc.Grows a b) : FreshHome run a c nv :=
  ⟨grows.trans h.grows, h.fits, fun n hn =>
    ⟨Nat.le_trans grows.slots (h.slots n hn).1, (h.slots n hn).2⟩, fun off hh =>
    ⟨Nat.le_trans grows.top (h.bytes off hh).1, (h.bytes off hh).2⟩⟩

/-- A variable's cell has a span only when its home is in the data block. -/
public theorem varCell_span {width : Width} {dataAddr : Nat} {v : Var} {s : Span}
    (h : (varCell width dataAddr v).span width = some s) :
    ∃ off, v.home = .frame off ∧ s = ⟨dataAddr + off, v.ty.size width, v.writable⟩ := by
  cases hv : v.home
  · simp only [varCell, hv, Cell.span, reduceCtorEq] at h
  · simp only [varCell, hv] at h
    split at h <;> cases ht : v.ty <;> simp only [ht, Cell.span, reduceCtorEq] at h
  · simp only [varCell, hv, Cell.span, Option.some.injEq] at h
    exact ⟨_, rfl, h.symm⟩

/-- Destination context for `DestOk` preservation lemmas. This is data. -/
public structure DestCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- current allocator state -/
  alloc : Alloc
  /-- Flat state holding destination base slots -/
  fst : Flat.State width.bits
  /-- destination type -/
  ty : Ty
  /-- destination descriptor -/
  dest : Dest

/-- A destination fresh relative to `d.scope` stays fresh when pushing a variable with
`FreshHome`, because the pushed variable's slots and bytes lie above `d.alloc`. -/
public theorem DestOk.push {width : Width} {d : DestCtx width} {b : Alloc} {nv : Var}
    (h : DestOk d.run d.scope d.alloc d.fst d.ty d.dest) (home : FreshHome d.run d.alloc b nv) :
    DestOk d.run (d.scope.push nv) d.alloc d.fst d.ty d.dest
    where
  below := h.below
  fits := h.fits
  noWrap := h.noWrap
  fresh := by
    obtain ⟨freeSlots, freeBytes⟩ := h.fresh
    simp only [cellsOf_push, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun n hn => ⟨fun inCell => ?_, freeSlots n hn⟩, fun cell hc s hs pos => ?_⟩
    · have := (home.slots n inCell).1
      have := (h.below n hn).1
      omega
    obtain ⟨lo, hi, apart⟩ := freeBytes cell hc s hs pos
    refine ⟨lo, hi, fun t ht => ?_, apart⟩
    obtain ⟨off, hh, rfl⟩ := varCell_span ht
    have := (home.bytes off hh).1
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

/-- Structured properties of a fresh variable's memory span, shared by `Inv.push` and borrowed
loop-counter stores. This is proof-only evidence. -/
public structure FreshSpan {width : Width} (run : Run width) (scope : Scope) (mem : Memory)
    (span : Span) : Prop where
  /-- the span shares no byte with existing cells -/
  apartCells : ∀ c ∈ cellsOf run scope, ∀ t, c.span width = some t → span.disjoint t = true
  /-- the span shares no byte with the hidden result buffer -/
  apartHidden :
    ∀ bytes, scope.result = .hidden bytes → span.disjoint ⟨run.hidden, bytes, true⟩ = true
  /-- the span ends below `2 ^ bits` -/
  endBound : span.addr + span.len ≤ 2 ^ width.bits
  /-- the span is readable -/
  readable : mem.readable span.addr span.len = true
  /-- the span is writable -/
  writable : mem.writable span.addr span.len = true
  /-- every byte of the span lies in the free stack -/
  inFree : ∀ a, span.contains a = true → run.free a = true

/-- Query tuple for `FreshHome.span`: post-allocation state, variable, and memory span. This is
data. -/
public structure FreshSpanQuery where
  /-- allocator state after allocating the variable -/
  alloc' : Alloc
  /-- newly bound variable -/
  nv : Var
  /-- memory span of `nv` -/
  span : Span

/-- A new variable's cell in fresh storage shares no byte with the scope's cells or hidden result
buffer, and its bytes are readable, writable, and inside the free stack. The proof splits on
whether an existing cell is a frame variable below `dataTop` or a caller target outside `free`. -/
public theorem FreshHome.span {width : Width} {c : InvStateCtx width} {q : FreshSpanQuery}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (home : FreshHome c.run c.alloc q.alloc' q.nv)
    (hs : (varCell width c.run.dataAddr q.nv).span width = some q.span) :
    FreshSpan c.run c.scope c.flatState.mem q.span := by
  obtain ⟨off, homeEq, hSpanEq⟩ := varCell_span hs
  rcases q with ⟨alloc', nv, span⟩
  dsimp only at homeEq hSpanEq home ⊢
  subst hSpanEq
  obtain ⟨lo, hi⟩ := home.bytes off homeEq
  have top := home.grows.fit inv.allocated.top
  have fits := home.fits
  have blockEnd := inv.runOk.blockEnd
  have free :
    ∀ a,
      Span.contains ⟨c.run.dataAddr + off, nv.ty.size width, nv.writable⟩ a = true →
        c.run.free a = true :=
    fun a h => by
    simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h
    exact inv.runOk.block a (by omega) (by omega)
  have hAcc :=
    frame_access inv.regions (addr := c.run.dataAddr + off) (len := nv.ty.size width)
      (Nat.le_add_right _ _) (by omega)
  refine ⟨fun cell hc t ht => ?_, fun bytes hRes => ?_, ?_, hAcc.1, hAcc.2, free⟩
  · simp only [cellsOf, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩ | target
    · obtain ⟨off', hh, rfl⟩ := varCell_span ht
      have := inv.allocated.data w hw off' hh
      simp [Span.disjoint]
      omega
    · exact
        Span.disjoint_of_bytes fun a h h' => by
          simpa [inv.runOk.targets cell target t ht a h'] using free a h
  · exact
      Span.disjoint_of_bytes fun a h h' => by
        obtain ⟨_, _, hRest⟩ := inv.hiddenBuf bytes hRes
        simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at h'
        have h₂ := (hRest.1 a h'.1 (by omega)).1
        rw [free a h] at h₂
        cases h₂
  · dsimp only
    omega

/-- Context for a single-variable scope extension that pushes `var`, allocated from `outer.alloc`
to `inBody`, holding `val` at Flat state `fstB`, runs a body into `dest`, and pops `var` back into
`outer.scope`. This is data. -/
public structure ScopeBracket (width : Width) where
  /-- outer run, scope, allocator, pre-push Core state, and pre-term Flat state -/
  outer : InvStateCtx width
  /-- allocator state at entry to the inner scope -/
  inBody : Alloc
  /-- newly bound variable -/
  var : Var
  /-- destination of the enclosing term -/
  dest : Dest
  /-- bound Core value -/
  val : Val
  /-- Flat state at entry to the inner scope -/
  fstB : Flat.State width.bits

/-- Repackages `FreshHome.span` for a `ScopeBracket`'s variable into `FreshSpan`. -/
public theorem ScopeBracket.freshSpan {width : Width} {b : ScopeBracket width} {span : Span}
    (inv : Inv b.outer.run b.outer.scope b.outer.alloc b.outer.state b.outer.flatState)
    (home : FreshHome b.outer.run b.outer.alloc b.inBody b.var)
    (hs : (varCell width b.outer.run.dataAddr b.var).span width = some span) :
    FreshSpan b.outer.run b.outer.scope b.outer.flatState.mem span :=
  FreshHome.span (c := b.outer) (q := ⟨b.inBody, b.var, span⟩) inv home hs

/-- Pushing a variable in fresh storage preserves `Allocated` at `b.inBody`. -/
private theorem Inv.push_allocated {width : Width} {b : ScopeBracket width}
    (inv : Inv b.outer.run b.outer.scope b.outer.alloc b.outer.state b.outer.flatState)
    (home : FreshHome b.outer.run b.outer.alloc b.inBody b.var) :
    Allocated b.outer.run (b.outer.scope.push b.var) b.inBody
    where
  slots n h := by
    rw [cellsOf_push, List.flatMap_cons, List.mem_append] at h
    exact
      h.elim
        (fun h =>
          ⟨(home.slots n h).2, fun mem => by
            have := inv.allocated.hidden n mem
            have := (home.slots n h).1
            omega⟩)
        fun h =>
        ⟨Nat.lt_of_lt_of_le (inv.allocated.slots n h).1 home.grows.slots,
          (inv.allocated.slots n h).2⟩
  hidden n h := Nat.lt_of_lt_of_le (inv.allocated.hidden n h) home.grows.slots
  data w h off hw :=
    (List.mem_cons.1 h).elim
      (fun eq => by
        subst eq
        exact (home.bytes off hw).2)
      fun h => Nat.le_trans (inv.allocated.data w h off hw) home.grows.top
  top := home.grows.fit inv.allocated.top

/-- Pushing a variable in fresh storage preserves `CellsApart`. -/
private theorem Inv.push_apart {width : Width} {b : ScopeBracket width}
    (inv : Inv b.outer.run b.outer.scope b.outer.alloc b.outer.state b.outer.flatState)
    (home : FreshHome b.outer.run b.outer.alloc b.inBody b.var) :
    CellsApart width (cellsOf b.outer.run (b.outer.scope.push b.var)) := by
  intro i j ne s t hs ht ex
  rw [cellsOf_push] at hs ht
  rcases i with _ | i <;> rcases j with _ | j
  · exact absurd rfl ne
  · obtain ⟨c, hc, span⟩ := Option.bind_eq_some_iff.1 ht
    exact (b.freshSpan inv home hs).apartCells c (List.mem_of_getElem? hc) t span
  · obtain ⟨c, hc, span⟩ := Option.bind_eq_some_iff.1 hs
    rw [Span.disjoint_comm]
    exact (b.freshSpan inv home ht).apartCells c (List.mem_of_getElem? hc) s span
  · exact inv.apart i j (by omega) s t hs ht ex

/-- Proof obligations for extending `Inv` with a new variable via `Inv.push`. This is proof-only
evidence. -/
public structure PushReady {width : Width} (c : InvStateCtx width) (p : PushVar) : Prop where
  /-- the new variable lives in fresh storage between `c.alloc` and `p.alloc'` -/
  home : FreshHome c.run c.alloc p.alloc' p.nv
  /-- the Flat state holds `p.val` at `p.nv`'s cell -/
  holds : Holds width (homeIn c.run c.scope) c.flatState (varCell width c.run.dataAddr p.nv) p.val
  /-- references in the extended store still point down -/
  down : pointsDown (c.state.push p.val) = true

/-- A new innermost variable in fresh storage holding its value extends `Inv` to the extended
scope whenever references in the updated store still point down. The proof extends `Allocated`,
`CellsApart`, `SpansOk`, and `HiddenOk` using `FreshHome.span` and shifts existing cell proofs
with `Holds.congrHome`. -/
public theorem Inv.push {width : Width} {c : InvStateCtx width} {p : PushVar}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (ready : PushReady c p) :
    Inv c.run (c.scope.push p.nv) p.alloc' (c.state.push p.val) c.flatState := by
  let b : ScopeBracket width := ⟨c, p.alloc', p.nv, .none, p.val, c.flatState⟩
  have home := ready.home
  have holds := ready.holds
  have down := ready.down
  have len := inv.cells.1
  have pushDown := pointsDown_iff.1 down
  refine
    { inv with
      cells := ⟨by simp [State.push, cellsOf_push, len], fun i cell w hc hw => ?_⟩
      slots := by
        rw [cellsOf_push, List.flatMap_cons, List.nodup_append]
        refine ⟨?_, inv.slots, fun a ha c' hc' eq => ?_⟩
        · unfold Cell.slots
          split <;> simp
        · rw [eq] at ha
          have := (inv.allocated.slots c' hc').1
          have := (home.slots c' ha).1
          omega
      allocated := Inv.push_allocated (b := b) inv home
      apart := Inv.push_apart (b := b) inv home
      spans := fun cell h s hs => by
        rw [cellsOf_push] at h
        rcases List.mem_cons.1 h with rfl | hOld
        · have info := b.freshSpan inv home hs
          exact
            ⟨info.endBound, info.readable, fun _ =>
              ⟨info.writable, fun a h => .inl (info.inFree a h)⟩⟩
        · exact inv.spans cell hOld s hs
      hiddenBuf := fun bytes h =>
        let ⟨hEnd, hWr, hRest⟩ := inv.hiddenBuf bytes h
        ⟨hEnd, hWr, hRest.1, fun cell hc s hs => by
          rw [cellsOf_push] at hc
          rcases List.mem_cons.1 hc with rfl | hcOld
          · exact (b.freshSpan inv home hs).apartHidden bytes h
          · exact hRest.2 cell hcOld s hs⟩
      refsDown := down }
  rw [cellsOf_push] at hc
  have below := pushDown i w hw
  simp only [State.push, List.length_cons] at below hw
  rcases i with _ | i <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hc hw
  · subst hc hw
    exact holds.congrHome (fun _ lt => homeIn_push lt) (by simpa [len] using below)
  · have := (List.getElem?_eq_some_iff.1 hc).1
    exact
      (inv.cells.2 i cell w hc hw).congrHome (fun _ lt => homeIn_push lt)
        (pointsBelow_mono (by omega) w below)

/-! ## Single-variable scope bracket -/

/-- Proof obligations for entering a `ScopeBracket`: prefix code kept outer cells, outer cells lie
in `b.outer.alloc`, `b.var` occupies fresh storage up to `b.inBody`, `Inv` holds at `b.fstB`, and
`b.var`'s cell holds `b.val`. This is proof-only evidence. -/
public structure ScopeBracket.Ready {width : Width} (b : ScopeBracket width) : Prop where
  /-- prefix code before the body kept outer slots and memory -/
  keeps : Keeps b.outer.run b.outer.scope b.outer.alloc none .none b.outer.flatState b.fstB
  /-- outer cells lie in `b.outer.alloc` -/
  allocated : Allocated b.outer.run b.outer.scope b.outer.alloc
  /-- the bound variable occupies fresh storage -/
  fresh : FreshHome b.outer.run b.outer.alloc b.inBody b.var
  /-- outer `Inv` holds at `b.fstB` -/
  inv : Inv b.outer.run b.outer.scope b.outer.alloc b.outer.state b.fstB
  /-- the bound variable's cell holds `b.val` -/
  holds :
    Holds width (homeIn b.outer.run b.outer.scope) b.fstB (varCell width b.outer.run.dataAddr b.var)
      b.val

/-- Pushing the bound variable onto the scope preserves `Keeps` across `b`. -/
private theorem ScopeBracket.keepsPush {width : Width} {b : ScopeBracket width}
    (h : Keeps b.outer.run b.outer.scope b.outer.alloc none .none b.outer.flatState b.fstB) :
    Keeps b.outer.run (b.outer.scope.push b.var) b.outer.alloc none .none b.outer.flatState b.fstB
    where
  slots n below cells := h.slots n below fun cell hc => cells cell (by simp [cellsOf_push, hc])
  bytes addr lo hi cells :=
    h.bytes addr lo hi fun cell hc => cells cell (by simp [cellsOf_push, hc])

/-- What a term in the pushed scope leaves alone it leaves alone in the outer scope from an earlier
allocation state below the variable's fresh storage. -/
public theorem ScopeBracket.keepsPop {width : Width} {b : ScopeBracket width} {ty : Option Ty}
    {fstE : Flat.State width.bits} (fresh : FreshHome b.outer.run b.outer.alloc b.inBody b.var)
    (h : Keeps b.outer.run (b.outer.scope.push b.var) b.inBody ty b.dest b.fstB fstE) :
    Keeps b.outer.run b.outer.scope b.outer.alloc ty b.dest b.fstB fstE
    where
  slots n below cells notDest :=
    h.slots n (Nat.lt_of_lt_of_le below fresh.grows.slots)
      (fun c hc hn => by
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · have := (fresh.slots n hn).1
          omega
        · exact cells c hc hn)
      notDest
  bytes addr lo hi cells _ :=
    h.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left fresh.grows.top _))
      (fun c hc t ht => by
        rw [cellsOf_push] at hc
        rcases List.mem_cons.1 hc with rfl | hc
        · obtain ⟨off, hh, rfl⟩ := varCell_span ht
          have := (fresh.bytes _ hh).1
          simp [Span.contains]
          omega
        · exact cells c hc t ht)
      ‹_›

/-- Body execution parameters for `ScopeBracket.run`. This is data. -/
public structure ScopeBody (width : Width) where
  /-- enclosing scope bracket -/
  bracket : ScopeBracket width
  /-- allocator state after lowering the body -/
  after : Alloc
  /-- body Core expression -/
  exp : Exp
  /-- lowered body statement -/
  code : Flat.Stmt
  /-- outer checked metadata -/
  chk : Checked
  /-- body checked metadata -/
  chkB : Checked
  /-- Core outcome of the body -/
  out : Core.Outcome

/-- Proof obligations for running a `let` body or `match` arm inside a `ScopeBracket`. This is
proof-only evidence. -/
public structure ScopeBody.Ready {width : Width} (sb : ScopeBody width) : Prop where
  /-- pre-body scope bracket evidence -/
  bound : sb.bracket.Ready
  /-- body simulation hypothesis -/
  sim : ExpSim width sb.exp
  /-- every visit of the body is sound -/
  sound :
    ∀
      visit ∈
        Borrow.NoAlias.visits sb.bracket.outer.run.core sb.exp
          (sb.bracket.outer.state.push sb.bracket.val),
      VisitOk width sb.bracket.outer.run.core visit
  /-- constructor building `Before` for the body from its pushed `Inv` and `DestOk` -/
  mkBefore :
    Inv sb.bracket.outer.run (sb.bracket.outer.scope.push sb.bracket.var) sb.bracket.inBody
        (sb.bracket.outer.state.push sb.bracket.val) sb.bracket.fstB →
      (∀ t,
        sb.chkB.ty = some t →
          DestOk sb.bracket.outer.run (sb.bracket.outer.scope.push sb.bracket.var) sb.bracket.inBody
            sb.bracket.fstB t sb.bracket.dest) →
      Before sb.bracket.outer.run
        ⟨sb.bracket.outer.scope.push sb.bracket.var, sb.bracket.dest, sb.bracket.inBody, sb.after,
          sb.code⟩
        sb.chkB sb.exp (sb.bracket.outer.state.push sb.bracket.val) sb.bracket.fstB
  /-- outer destination is valid for the outer checked type -/
  destOk :
    ∀ t,
      sb.chk.ty = some t →
        DestOk sb.bracket.outer.run sb.bracket.outer.scope sb.bracket.outer.alloc
          sb.bracket.outer.flatState t sb.bracket.dest
  /-- body checked type implies outer checked type -/
  same : ∀ t, sb.chkB.ty = some t → sb.chk.ty = some t
  /-- normal body result holds no reference to the bound variable -/
  escape :
    ∀ v',
      sb.out.signal = .normal v' →
        Borrow.NoAlias.pointsBelow (cellsOf sb.bracket.outer.run sb.bracket.outer.scope).length v' =
          true
  /-- body evaluates to `sb.out` -/
  eval :
    sb.exp.eval sb.bracket.outer.run.core (sb.bracket.outer.state.push sb.bracket.val) = some sb.out

/-- Runs a body in a single-variable `ScopeBracket` via `Inv.push` and pops the variable back into
the enclosing term's `Finish` via `Inv.pop` and `ScopeBracket.keepsPop`. -/
public theorem ScopeBracket.run {width : Width} {sb : ScopeBody width} (h : sb.Ready) :
    ∃ fuel,
      Finish sb.bracket.outer.run sb.bracket.outer.scope sb.bracket.outer.alloc sb.chk.ty
        sb.bracket.dest sb.bracket.outer.flatState sb.out.pop
        (Flat.exec sb.bracket.outer.run.flat fuel sb.code sb.bracket.fstB) := by
  have b := h.bound
  have destBody := fun t ht =>
    (DestOk.push (d :=
          ⟨sb.bracket.outer.run, sb.bracket.outer.scope, sb.bracket.outer.alloc,
            sb.bracket.outer.flatState, t, sb.bracket.dest⟩)
          (h.destOk t (h.same t ht)) b.fresh).keep
      (sb.bracket.keepsPush b.keeps) b.fresh.grows
  have down := ((Bool.and_eq_true _ _).mp (h.sound _ (visits_self _ _ _)).1).1
  obtain ⟨fuel, fin⟩ :=
    h.sim sb.bracket.outer.run _ sb.chkB _ sb.bracket.fstB sb.out
      (h.mkBefore
        (Inv.push (c :=
          ⟨sb.bracket.outer.run, sb.bracket.outer.scope, sb.bracket.outer.alloc,
            sb.bracket.outer.state, sb.bracket.fstB⟩)
          (p := ⟨sb.bracket.inBody, sb.bracket.var, sb.bracket.val⟩) b.inv ⟨b.fresh, b.holds, down⟩)
        fun t ht => (destBody t ht).1)
      h.eval
  refine ⟨fuel, Finish.retype ?_ h.same⟩
  have keeps := fun {fstE} k =>
    b.keeps.trans (sb.bracket.keepsPop b.fresh (fstE := fstE) k) (Alloc.Grows.refl _) fun t ht =>
      (destBody t ht).2
  have popInv :=
    fun {st fstE}
      (inv :
        Inv sb.bracket.outer.run (sb.bracket.outer.scope.push sb.bracket.var) sb.bracket.inBody st
          fstE) =>
    (Inv.pop (c := ⟨sb.bracket.outer.run, sb.bracket.outer.scope, sb.bracket.inBody, st, fstE⟩)
          inv).realloc
      b.allocated
  generalize Flat.exec sb.bracket.outer.run.flat fuel sb.code sb.bracket.fstB = o at fin
  match o, fin with
  | .normal fstE, ⟨k, rest⟩ =>
    refine ⟨keeps k, ?_⟩
    revert rest
    simp only [Outcome.pop]
    cases signal : sb.out.signal with
    | normal v =>
      rintro ⟨tyOk, inv, holds⟩
      exact
        ⟨tyOk, popInv inv, fun t cell ht hc =>
          (holds t cell ht hc).congrHome
            (fun _ lt => by simp only [homeIn, cellsOf_push, pathHome_cons _ lt])
            (h.escape v signal)⟩
    | _ => exact id
  | .branch _ _, ⟨k, signal, inv⟩ => exact ⟨keeps k, signal, popInv inv⟩
  | .ret _ _, ⟨v, signal, returns, inv⟩ => exact ⟨v, signal, returns, popInv inv⟩

/-! ## Writing the hidden result buffer -/

/-- Context for `Holds` preservation across state changes with matching frame. This is data. -/
public structure HoldsCtx (width : Width) where
  /-- path-to-home map used to encode references -/
  homeOf : Path → Option PathHome
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- cell whose stored value is preserved -/
  cell : Cell
  /-- Core value held by `cell` -/
  val : Val

/-- A cell holds a value in a state whose frame is the same and whose memory agrees with it on
the cell's bytes. -/
public theorem Holds.congrMem {width : Width} {c : HoldsCtx width} {fst' : Flat.State width.bits}
    (h : Holds width c.homeOf c.fst c.cell c.val) (frame : fst'.frame = c.fst.frame)
    (mem :
      ∀ s,
        c.cell.span width = some s →
          ∀ a, s.contains a = true → fst'.mem.bytes a = c.fst.mem.bytes a) :
    Holds width c.homeOf fst' c.cell c.val := by
  unfold Holds at h ⊢
  split at h <;> try simpa only [SliceHolds, frame] using h
  next addr place =>
    obtain ⟨bytes, enc, read⟩ := h
    have len := Ty.encodeIn_length width c.homeOf c.cell.ty c.val bytes enc
    exact
      ⟨bytes, enc,
        Eq.trans
          (List.map_congr_left fun i hi =>
            mem ⟨addr, c.cell.ty.size width, c.cell.writable⟩ (by simp [Cell.span, place])
              (addr + i)
              (by
                have := List.mem_range.1 hi
                simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
                omega))
          read⟩

/-- A byte that a write changes lies in the bytes written. -/
public theorem writeBytes_changed {mem : Memory} {addr : Nat} {data : List UInt8} {a : Nat}
    (ne : (mem.writeBytes addr data).bytes a ≠ mem.bytes a) : addr ≤ a ∧ a < addr + data.length :=
  Classical.byContradiction fun h => ne (by simp [Memory.writeBytes, h])

/-! ## Writing storage no cell occupies -/

section writeOnly

-- the width of a word
variable {width : Width}
-- the enclosing function run
variable {run : Run width}
-- the active variable scope
variable {scope : Scope}
-- the allocation state
variable {alloc : Alloc}
-- the Core store
variable {st : Core.State}
-- the starting Flat state
variable {fst : Flat.State width.bits}

/-- Proof obligations for `Inv.writeOnly` stating that a write span shares no byte with any cell
in scope and lies inside bytes `run` may write. This is proof-only evidence. -/
public structure WriteOnlyOk (run : Run width) (scope : Scope) (span : Span) : Prop where
  /-- the written span is disjoint from every cell in scope -/
  apart : ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.disjoint span = true
  /-- every byte in the written span may be written by `run` -/
  may : ∀ a, span.contains a = true → run.mayWrite a

/-- Updating memory while keeping regions and writing only inside a span disjoint from all cells
in scope and permitted by `run.mayWrite` keeps `Inv`. -/
public theorem Inv.writeOnly {span : Span} {mem' : Memory} (inv : Inv run scope alloc st fst)
    (writes : Memory.WritesOnly span fst.mem mem') (ok : WriteOnlyOk run scope span) :
    Inv run scope alloc st { fst with mem := mem' } := by
  refine
    { inv with
      cells :=
        ⟨inv.cells.1, fun i cell v hc hv =>
          Holds.congrMem (c := ⟨homeIn run scope, fst, cell, v⟩) (inv.cells.2 i cell v hc hv) rfl
            fun s hs a ha =>
            writes.eq_of_disjoint (ok.apart cell (List.mem_of_getElem? hc) s hs) ha⟩
      spans := by
        simpa only [SpansOk, Memory.readable, Memory.writable, writes.regions] using inv.spans
      hiddenBuf := by simpa only [HiddenOk, Memory.writable, writes.regions] using inv.hiddenBuf
      regions := writes.regions.trans inv.regions
      untouched := fun a notFree notSpans => by
        cases hc : span.contains a with
        | false =>
          rw [writes.outside a hc]
          exact inv.untouched a notFree notSpans
        | true =>
          rcases ok.may a hc with free | ⟨s, hSpan⟩
          · rw [free] at notFree
            cases notFree
          · rw [notSpans s hSpan.1 hSpan.2.1] at hSpan
            cases hSpan.2.2 }

/-- Updating memory only inside a span starting at or above `run.dataAddr + alloc.dataTop` keeps
what every term keeps. -/
public theorem Keeps.writeOnly {span : Span} {mem' : Memory}
    (writes : Memory.WritesOnly span fst.mem mem')
    (above : run.dataAddr + alloc.dataTop ≤ span.addr) :
    Keeps run scope alloc none .none fst { fst with mem := mem' }
    where
  slots _n _below _cells _notDest := rfl
  bytes addr _lo hi _cells _notDest := by
    apply writes.outside addr
    simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (by omega)

end writeOnly

/-- Writing bytes that share none with a cell and that the run may change keeps `Inv`, by
delegating to `Inv.writeOnly` with `Memory.WritesOnly.writeBytes`. -/
public theorem Inv.writeApart {width : Width} {c : InvStateCtx width} {w : BytesWrite}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (apart :
      ∀ cell ∈ cellsOf c.run c.scope,
        ∀ s, cell.span width = some s → s.disjoint ⟨w.addr, w.data.length, true⟩ = true)
    (may : ∀ a, w.addr ≤ a → a < w.addr + w.data.length → c.run.mayWrite a) :
    Inv c.run c.scope c.alloc c.state
      { c.flatState with mem := c.flatState.mem.writeBytes w.addr w.data } :=
  inv.writeOnly (Memory.WritesOnly.writeBytes c.flatState.mem w.addr w.data)
    ⟨apart, fun a ha => by
      simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact may a ha.1 ha.2⟩

/-! ## Result classes and words -/

/-- What the result class of a type says of the type: it holds no reference, and the class is
no word for a type of no bytes, one word for at most a word's bytes, two words for at most two
words' bytes, and the hidden pointer otherwise. -/
public theorem ofTy_ok {width : Width} {ty : Ty} {cls : ResultClass}
    (h : ResultClass.ofTy width ty = .ok cls) :
    Ty.holdsRef ty = false ∧
      (cls = .none ∧ ty.size width = 0 ∨
        cls = .words 1 (ty.size width) ∧ 0 < ty.size width ∧ ty.size width ≤ width.bytes ∨
        cls = .words 2 (ty.size width) ∧
          width.bytes < ty.size width ∧ ty.size width ≤ 2 * width.bytes ∨
        cls = .hidden (ty.size width) ∧ 2 * width.bytes < ty.size width) := by
  unfold ResultClass.ofTy at h
  split at h
  · cases h
  next noRef =>
    refine ⟨by simpa using noRef, ?_⟩
    split at h
    · cases h
      exact .inl ⟨rfl, rfl⟩
    · dsimp only at h
      repeat' split at h
      all_goals
        cases h
        simp
        omega

/-- The checker gives the atom of a `return` the function's result type. -/
public theorem typed_ret {ctx : Check.Ctx} {a : Atom} {ty : Option Ty}
    (h : Check.typeOf ctx (.ret a) = .ok ty) : Check.atomTy ctx a = .ok ctx.result := by
  simp only [Check.typeOf, Check.expectAtom, except_bind_ok] at h
  obtain ⟨_, hExpect, -⟩ := h
  obtain ⟨t, typed, same⟩ := hExpect
  cases hb : (t == ctx.result) <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure, reduceCtorEq] at same
  rw [← beq_iff_eq.1 hb]
  exact typed

/-- The single result word of a scalar is its number. -/
public theorem resultWords_scalar {width : Width} {s : Scalar} {n : Nat}
    (small : s.bytes width ≤ width.bytes) (fits : n < s.size width) :
    resultWords width (Memory.natBytes n (s.bytes width)) 1 = [n] := by
  have lt := Nat.lt_of_lt_of_le fits (Layout.scalar_size_le width s)
  simp only [resultWords, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Layout.window,
    List.drop_zero, List.cons.injEq, and_true]
  rw [List.take_of_length_le (by simp [small]), Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt lt]

/-- The result words of the bytes of at most two words read from memory are the numbers of their
first word's bytes and of the rest. -/
public theorem resultWords_read (width : Width) (mem : Memory) (addr size : Nat) :
    resultWords width (mem.readBytes addr size) 1 =
        [Layout.bytesToNat (mem.readBytes addr (min size width.bytes))] ∧
      resultWords width (mem.readBytes addr size) 2 =
        [Layout.bytesToNat (mem.readBytes addr (min size width.bytes)),
          Layout.bytesToNat
            (mem.readBytes (addr + width.bytes) (min (size - width.bytes) width.bytes))] := by
  have window :
    ∀ k,
      Layout.window (mem.readBytes addr size) (width.bytes * k) width.bytes =
        mem.readBytes (addr + width.bytes * k) (min (size - width.bytes * k) width.bytes) := by
    intro k
    apply List.ext_getElem <;> simp [Layout.window, Memory.readBytes, Nat.min_comm, Nat.add_assoc]
  refine ⟨?_, ?_⟩ <;> simp [resultWords, List.range_succ, window]

/-- Extracts the third component equality from an equality of nested triples. -/
private theorem triple_third_eq {α β γ : Type} {a a' : α} {b b' : β} {c c' : γ}
    (h : (a, b, c) = (a', b', c')) : c = c' := by
  cases h
  rfl

/-- Inputs and outputs of an `atomSrc` call paired with the checked atom type. This is data. -/
public structure AtomSrcCall where
  /-- atom being lowered -/
  atom : Atom
  /-- checked Core type of the atom -/
  expectedTy : Ty
  /-- allocator before `atomSrc` -/
  alloc : Alloc
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- emitted Flat statement -/
  code : Flat.Stmt
  /-- emitted source descriptor -/
  src : Src
  /-- type reported by `atomSrc` -/
  ty : Ty

/-- The type `atomSrc` gives an atom is the type the checker gives it. -/
public theorem atomSrc_typed {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx)
    (call : AtomSrcCall) (typed : Check.atomTy ctx call.atom = .ok call.expectedTy)
    (lowered :
      atomSrc scope call.atom call.alloc = .ok ((call.code, call.src, call.ty), call.mid)) :
    call.ty = call.expectedTy := by
  cases ha : call.atom with
  | unit =>
    rw [ha] at typed lowered
    simp only [atomSrc, Check.atomTy, M.pure_ok, Except.ok.injEq] at lowered typed
    exact (triple_third_eq lowered.1).symm.trans typed
  | lit =>
    rw [ha] at typed lowered
    simp only [atomSrc, Check.atomTy] at lowered typed
    split at lowered <;> simp only [M.pure_ok] at lowered <;>
      (split at typed <;> simp only [Except.ok.injEq, reduceCtorEq] at typed) <;>
      exact (triple_third_eq lowered.1).symm.trans typed
  | var idx =>
    rw [ha] at typed lowered
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    simp only [atomSrc, varSrc] at lowered
    cases hc : ctx.vars[idx]? <;> cases hv : scope.vars[idx]? <;>
      simp only [hc, hv, List.getElem?_map, Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq, Except.ok.injEq] at typed same lowered
    rename_i v
    rw [← typed, same]
    cases hh : v.home <;> simp only [hh] at lowered
    · exact (triple_third_eq (M.pure_ok.1 lowered).1).symm
    · cases hty : v.ty <;> simp only [hty] at lowered
      all_goals (try split at lowered)
      all_goals exact (triple_third_eq (M.pure_ok.1 lowered).1).symm
    · have hStep := freshSlot_bind_ok lowered
      exact (triple_third_eq (M.pure_ok.1 hStep).1).symm

/-! ## Returning -/

/-- Executing `ret ops` ends immediately with the evaluated return words. -/
public theorem Ends.ret {w : Nat} {ctx : Flat.Ctx w} (st : Flat.State w) (ops : List Flat.Operand) :
    Ends ctx (.ret ops) st (.ret (ops.map (·.eval st.frame)) st) :=
  ⟨by simp, 1, rfl⟩

/-- `OnlyFresh` at a larger allocation watermark also holds at any smaller watermark. -/
public theorem OnlyFresh.mono {w : Nat} {a b : Alloc} {fst fst' : Flat.State w}
    (h : OnlyFresh b fst fst') (le : a.nextSlot ≤ b.nextSlot) : OnlyFresh a fst fst' :=
  ⟨fun n lt => h.slots n (Nat.lt_of_lt_of_le lt le), h.dataAddr, h.mem, h.world, h.cost⟩

/-- Reading back the exact byte slice just written to memory returns `data`. -/
public theorem readBytes_writeBytes_self (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).readBytes addr data.length = data := by
  apply List.ext_getElem
  · simp [Memory.readBytes]
  · intro i hi₁ hi₂
    simp only [Memory.readBytes, Memory.writeBytes, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some,
      Nat.add_sub_cancel_left]
    split <;>
      first
      | rfl
      | omega

/-- Postcondition of `bytesToWord_fresh` stating that `code` reaches `fst'` using only fresh slots,
allocates two slots, and places the little-endian byte value in `mid.nextSlot`. This is proof-only
evidence. -/
public abbrev BytesToWordFreshRun {w : Nat} (ctx : Flat.Ctx w) (mid after : Alloc)
    (size src off : Nat) (code : Flat.Stmt) (fst fst' : Flat.State w) : Prop :=
  Reaches ctx code fst fst' ∧
    OnlyFresh mid fst fst' ∧
    after.nextSlot = mid.nextSlot + 2 ∧
    fst'.frame.slots mid.nextSlot =
      BitVec.ofNat w
        (Layout.bytesToNat (fst.mem.readBytes ((fst.frame.slots src).toNat + off) size))

/-- Parameters of a fresh `bytesToWord` execution. This is data. -/
public structure BytesToWordSite (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- allocator state before reserving the destination slot -/
  mid : Alloc
  /-- allocator state after `bytesToWord` -/
  after : Alloc
  /-- number of bytes to read -/
  size : Nat
  /-- base address slot -/
  src : Nat
  /-- byte offset from the base slot -/
  off : Nat
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- starting Flat state -/
  fst : Flat.State w

/-- `bytesToWord` into the first free slot leaves there the number of the bytes it reads,
changes no slot allocated before, and takes one more fresh slot. -/
public theorem bytesToWord_fresh {w : Nat} (site : BytesToWordSite w)
    (lowered :
      bytesToWord (w / 8) site.size site.src site.off site.mid.nextSlot
          { site.mid with nextSlot := site.mid.nextSlot + 1 } =
        .ok (site.code, site.after))
    (ok :
      WordReadOk { site.mid with nextSlot := site.mid.nextSlot + 1 } site.fst site.size site.src
        site.off site.mid.nextSlot) :
    ∃ fst',
      BytesToWordFreshRun site.ctx site.mid site.after site.size site.src site.off site.code
        site.fst fst' := by
  obtain ⟨fst', reach, fresh⟩ := bytesToWord_reaches lowered ok
  refine
    ⟨fst', reach, (OnlyFresh.set (Nat.le_refl _) _).trans (fresh.mono (by simp)), ?_, by
      simpa using fresh.slots site.mid.nextSlot (by simp)⟩
  simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨_, a₁, hStep⟩ := lowered
  have ha₁ : a₁ = { site.mid with nextSlot := site.mid.nextSlot + 1 + 1 } := hStep.1.2
  have hafter : a₁ = site.after := hStep.2.2
  rw [← hafter, ha₁]

/-- The number of at most eight bytes is below `2 ^ 64`. -/
public theorem bytesToNat_readBytes_lt (mem : Memory) (a : Nat) {n : Nat} (le : n ≤ 8) :
    Layout.bytesToNat (mem.readBytes a n) < 2 ^ 64 := by
  have := bytesToNat_lt (mem.readBytes a n)
  have : (256 : Nat) ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) le
  simp only [readBytes_length] at *
  omega

/-- Inputs to `resultRepresents` packed for length lemmas. This is data. -/
public structure ResultRepSite where
  /-- target word width -/
  width : Width
  /-- ABI result class -/
  cls : ResultClass
  /-- Core result type -/
  ty : Ty
  /-- Core result value -/
  val : Val
  /-- call argument words -/
  words : List Nat
  /-- returned machine words -/
  results : List Nat
  /-- post-call memory -/
  mem : Memory

/-- Results that represent a value are as many as the result class's words. -/
public theorem resultRepresents_length (site : ResultRepSite)
    (h :
      resultRepresents site.width site.cls site.ty site.val site.words site.results site.mem =
        true) :
    site.results.length = site.cls.wordCount := by
  cases hcls : site.cls
  · simp only [hcls, resultRepresents, ResultClass.wordCount, Bool.and_eq_true] at h ⊢
    simp only [List.isEmpty_iff.1 h.1, List.length_nil]
  · simp only [hcls, resultRepresents, ResultClass.wordCount] at h ⊢
    split at h <;> simp only [resultWordsFor, resultWords, beq_iff_eq, Bool.false_eq_true] at h
    split at h
    · next hc =>
        rw [h, hc.2.1]
        rfl
    · rw [h, List.length_map, List.length_range]
  · simp only [hcls, resultRepresents, ResultClass.wordCount] at h ⊢
    split at h <;> simp only [Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
    rw [h.1]
    rfl

/-- Postcondition of `sext32_reaches` stating that `sext32 t op` reaches `fst'` using only fresh
slots and stores the sign-extended low 32 bits of `op` in slot `t`. This is proof-only evidence. -/
public abbrev Sext32Run {width : Width} (ctx : Flat.Ctx width.bits) (alloc : Alloc) (t : Nat)
    (op : Flat.Operand) (fst fst' : Flat.State width.bits) : Prop :=
  Reaches ctx (sext32 t op) fst fst' ∧
    OnlyFresh alloc fst fst' ∧
    (fst'.frame.slots t).toNat = Scalar.word .w64 .i32 ((op.eval fst.frame).toNat % 2 ^ 32)

/-- Execution site for `sext32_reaches`. This is data. -/
public structure Sext32Site (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- allocator state before the sign extension -/
  alloc : Alloc
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- destination slot -/
  dst : Nat
  /-- source operand to sign-extend -/
  op : Flat.Operand

/-- Running `sext32 t op` puts the sign-extended low 32 bits of `op` into slot `t`, touching no
earlier slot. -/
public theorem sext32_reaches {width : Width} (bits : width.bits = 64) (site : Sext32Site width)
    (ht : site.alloc.nextSlot ≤ site.dst) :
    ∃ fst', Sext32Run site.ctx site.alloc site.dst site.op site.fst fst' := by
  have wEq : width = .w64 := by
    cases width
    cases bits
    rfl
  subst wEq
  let shl := Flat.BinOp.shl.eval (site.op.eval site.fst.frame) (BitVec.ofNat Width.w64.bits 32)
  let fst₁ : Flat.State Width.w64.bits := { site.fst with frame := site.fst.frame.set site.dst shl }
  refine
    ⟨{ fst₁ with frame := fst₁.frame.set site.dst _ },
      (Reaches.bin site.fst site.dst .shl site.op (.imm 32)).seq
        (Reaches.bin fst₁ site.dst .sar (.slot site.dst) (.imm 32)),
      (OnlyFresh.set ht _).trans (OnlyFresh.set ht _), ?_⟩
  have hMod := Nat.mod_lt (site.op.eval site.fst.frame).toNat (by decide : 0 < 2 ^ 32)
  have hSext :
    Flat.BinOp.sar.eval shl (BitVec.ofNat Width.w64.bits 32) =
      BitVec.ofNat Width.w64.bits
        (Scalar.word .w64 .i32 ((site.op.eval site.fst.frame).toNat % 2 ^ 32)) :=
    sext_eval (site.op.eval site.fst.frame)
  have hEvalSlot : Flat.Operand.eval fst₁.frame (.slot site.dst) = shl := by
    simp [fst₁, Flat.Operand.eval, Frame.set_slots]
  simp only [fst₁, Frame.set_slots, ↓reduceIte, hEvalSlot,
    show Flat.Operand.eval fst₁.frame (.imm 32) = BitVec.ofNat Width.w64.bits 32 from rfl, hSext,
    BitVec.toNat_ofNat, Scalar.word, show Width.w64.bits = 64 from rfl]
  split <;> omega

end Millipede.Lower.Sim
