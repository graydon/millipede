module

public import Millipede.Compile.LowerSimBuild
import Millipede.Core.SemSteps

/-!
# Resolving a place in the simulation of lower

`resolvePlace` computes where a place lives before a term reads, borrows, slices or writes it,
and `resolvePlace_found` shows once what its code leaves: a whole variable's cell for a place
that is a variable kept in slots or nowhere, and otherwise the address of the home that
`homeIn` gives the path `Place.resolve` finds, held in a slot plus an offset, through fields,
indices into arrays and slices with their bounds, and dereferences. The slot is a temporary or
a reference variable's, which no code writes. A place the checker lets the code write is in a
cell that may be written.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Whole cells -/

/-- A whole cell holds the value at its path. -/
private theorem Inv.rootHolds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {root : Nat} {c : Cell}
    (h : cellAt (cellsOf run scope) root = some c) {v : Val} (get : st.get ⟨root, []⟩ = some v) :
    Holds width (homeIn run scope) fst c v := by
  obtain ⟨lt, idx⟩ := cellAt_index h; rw [← inv.cells.1] at idx lt
  refine inv.cells.2 _ _ _ idx ?_
  simp only [State.get, State.cellAt_index lt] at get
  cases e : st.cells[st.cells.length - 1 - root]? <;> simp only [e, Val.get, reduceCtorEq] at get;
  exact get

/-! ## Where a resolved place is -/

/-- The slots a location uses. -/
@[expose] public def locSlots : Loc → List Nat
  | .none => []
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | .mem a _ => [a]

/-- The place of a cell that a location names, for a location that is a whole cell. -/
@[expose] public def cellPlaceOf : Loc → Option Place
  | .none => some .none
  | .slot n => some (.slot n)
  | .pair n => some (.pair n)
  | .mem _ _ => none

/-- Where the place at a path, of type `ty`, lives in `fst` when `resolvePlace` gave the
location: a whole cell kept in slots or nowhere, or bytes in memory at the path's home, whose
address is the slot's word plus the offset, without wrapping when the place has bytes. The slot
of an address is a temporary or a reference's. This is proof-only evidence. -/
@[expose] public def LocAt {width : Width} (run : Run width) (scope : Scope) (fst : Flat.State width.bits) (ty : Ty)
    (path : Path) : Loc → Prop
  | .mem a o =>
    ∃ home,
      homeIn run scope path = some home ∧
        home.ty = ty ∧
        (0 < ty.size width → (fst.frame.slots a).toNat + o = home.addr) ∧
        fst.frame.slots a + BitVec.ofNat width.bits o = BitVec.ofNat width.bits home.addr ∧
        ∀ c ∈ cellsOf run scope, a ∈ c.slots → c.isRef = true
  | loc =>
    path.sel = [] ∧
      ∃ c,
        cellAt (cellsOf run scope) path.root = some c ∧ cellPlaceOf loc = some c.place ∧ c.ty = ty

/-- The cell at a path's root may be written. -/
@[expose] public def RootWritable {width : Width} (run : Run width) (scope : Scope) (path : Path) : Prop :=
  ∃ c, cellAt (cellsOf run scope) path.root = some c ∧ c.writable = true

/-- What the code that resolves a place leaves, from `fst` to `fst'`: it changes only
temporaries, and the place lives where the location says, in slots allocated before `mid`.
Proof-only evidence. -/
public structure PlaceFound {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (r : Resolved) (fst fst' : Flat.State width.bits) (path : Path) : Prop where
  /-- the code runs -/
  reach : Reaches run.flat r.code fst fst'
  /-- it changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the place lives where the location says -/
  at_ : LocAt run scope fst' r.ty path r.loc
  /-- the location's slots were allocated before `mid` and are not the hidden pointer's -/
  below : ∀ n ∈ locSlots r.loc, n < mid.nextSlot ∧ n ∉ hiddenSlots scope

/-! ## Facts the cases share -/

/-- A slot at or above the first free slot is no cell's and not the hidden pointer's. -/
public theorem Allocated.temp {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    (h : Allocated run scope alloc) {t : Nat} (ge : alloc.nextSlot ≤ t) :
    (∀ c ∈ cellsOf run scope, t ∉ c.slots) ∧ t ∉ hiddenSlots scope :=
  ⟨fun c hc ht => by
    have := (h.slots t (List.mem_flatMap.2 ⟨c, hc, ht⟩)).1; omega, fun ht => by
    have := h.hidden t ht; omega⟩

/-- The place a reference's word names lives in memory at that word, read from a slot. -/
private theorem Inv.derefAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {home : PathHome} {path : Path}
    (h : homeIn run scope path = some home) {k : Nat}
    (slot : fst.frame.slots k = BitVec.ofNat width.bits home.addr)
    (refSlot : ∀ c ∈ cellsOf run scope, k ∈ c.slots → c.isRef = true) :
    LocAt run scope fst home.ty path (.mem k 0) :=
  ⟨home, h, rfl, fun pos => by
    have := (inv.pathValue h).1;
    rw [slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_zero], by
    rw [slot]; simp, refSlot⟩

/-- A path's home is readable. -/
public theorem Inv.homeReadable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    fst.mem.readable home.addr (home.ty.size width) = true := by
  obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within h
  obtain ⟨-, readable, -⟩ := inv.spans _ (List.mem_of_getElem? cell) _ rfl
  simpa [Nat.add_sub_cancel' lo] using
    readable_within readable (start := home.addr - base) (len := home.ty.size width)
      (by
        simp only; omega)

/-- A slot of a cell that holds a reference is no other cell's, so no code writes it. -/
private theorem Inv.refSlot {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {root n : Nat} {c : Cell}
    (h : cellAt (cellsOf run scope) root = some c) (inC : n ∈ c.slots) (isRef : c.isRef = true) :
    ∀ d ∈ cellsOf run scope, n ∈ d.slots → d.isRef = true := by
  intro d hd inD; obtain ⟨j, hj⟩ := List.getElem?_of_mem hd; have hi := (cellAt_index h).2
  by_cases same : (cellsOf run scope).length - 1 - root = j
  · rw [same, hj] at hi; cases hi; exact isRef
  · exact absurd inD (slots_apart inv.slots same hi hj inC)

/-- `indexAddr` puts into a fresh slot the base plus the index times the element size, and
changes only temporaries. -/
private theorem indexAddr_reaches {w : Nat} {ctx : Flat.Ctx w} {base index : Flat.Operand} {es : Nat}
    {alloc after : Alloc} {code : Flat.Stmt} {t : Nat} (fst : Flat.State w)
    (lowered : indexAddr base index es alloc = .ok ((code, t), after))
    (reads : ∀ k, (base = .slot k ∨ index = .slot k) → k < alloc.nextSlot) :
    alloc.nextSlot ≤ t ∧
      t < after.nextSlot ∧
      ∃ fst',
        Reaches ctx code fst fst' ∧
          OnlyFresh alloc fst fst' ∧
          fst'.frame.slots t = base.eval fst.frame + index.eval fst.frame * BitVec.ofNat w es := by
  simp only [indexAddr, M.bind_ok, freshSlot_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rest⟩ := lowered; split at rest
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest; subst es
    exact
      ⟨Nat.le_refl _, by simp, _, Reaches.bin fst _ _ _ _, OnlyFresh.set (Nat.le_refl _) _, by
        simp [Flat.BinOp.eval]⟩
  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest;
    obtain ⟨u, a₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := rest
    exact
      ⟨Nat.le_refl _, by
        simp only; omega, _, Reaches.seqs_cons (Reaches.bin fst _ _ _ _) (Reaches.bin _ _ _ _ _),
        (OnlyFresh.set (by simp) _).trans (OnlyFresh.set (Nat.le_refl _) _), by
        simp [Flat.BinOp.eval,
          (OnlyFresh.set (alloc := alloc) (fst := fst) (Nat.le_succ _) _).operand fun k h =>
              reads k (.inl h)]⟩

private theorem LocAt.step {width : Width} {run : Run width} {scope : Scope}
    {fst : Flat.State width.bits} {ty subTy : Ty} {path : Path} {idx delta a o : Nat}
    (at_ : LocAt run scope fst ty path (.mem a o))
    (sel : ∀ addr, selAddr width ty addr [idx] = some (addr + delta, subTy)) :
    LocAt run scope fst subTy { path with sel := path.sel ++ [idx] } (.mem a (o + delta)) := by
  obtain ⟨home, hh, rfl, addr, word, refs⟩ := at_; have s := sel home.addr;
  have within := selAddr_within width _ _ _ _ _ s
  exact
    ⟨⟨home.addr + delta, subTy, home.writable⟩, by simp [homeIn_snoc hh, s], rfl, fun pos => by
      rw [← Nat.add_assoc, addr (by omega)], by
      rw [BitVec.ofNat_add home.addr delta, ← word, BitVec.ofNat_add]; ac_rfl, refs⟩

private theorem ite_throw_ok {α : Type} {c : Prop} [Decidable c] {msg : String} {x r : α}
    (h : (if c then (throw msg : Except String α) else pure x) = .ok r) : ¬c ∧ r = x := by
  split at h <;>
    simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at h
  exact ⟨‹_›, h.symm⟩

private theorem atomOperand_usize {width : Width} {run : Run width} {scope : Scope}
    {alloc after : Alloc} {st : State} {fst : Flat.State width.bits} {x : Atom} {n : Nat}
    {c : Flat.Stmt} {op : Flat.Operand} (inv : Inv run scope alloc st fst)
    (ok : atomOperand scope x alloc = .ok ((c, op), after))
    (ev : Atom.evalScalar width st.cells .usize x = some n) :
    ∃ fst',
      Reaches run.flat c fst fst' ∧
        OnlyFresh alloc fst fst' ∧ op.eval fst'.frame = BitVec.ofNat width.bits n := by
  obtain ⟨fuel, fst', exec, fresh, h⟩ := atomOperand_word inv ok (Atom.evalScalar_eval ev)
  rw [Scalar.word_of_ne width (by decide)] at h; exact ⟨fst', ⟨fuel, exec⟩, fresh, h⟩

section found

variable {width : Width} {run : Run width} {scope : Scope} {ctx : Check.Ctx} {alloc : Alloc}
  {st : State} {fst : Flat.State width.bits}

/-- How a place was lowered, typed and resolved. This is proof-only evidence. -/
public structure Resolves (scope : Scope) (ctx : Check.Ctx) (st : State) (alloc : Alloc) (p : Core.Place)
    (r : Resolved) (mid : Alloc) (t : Ty) (path : Path) : Prop where
  /-- `resolvePlace` gave `r` -/
  lowered : resolvePlace scope p alloc = .ok (r, mid)
  /-- the checker gave the place the type `t` -/
  typed : Check.placeTy ctx p = .ok t
  /-- Core resolved the place to `path` -/
  resolved : p.resolve scope.width st = some path

/-- What `resolvePlace_found` gives: the type, where the code leaves the place, and that a place
the checker lets the code write is in a cell that may be written. This is proof-only evidence. -/
public structure Found (run : Run width) (scope : Scope) (ctx : Check.Ctx) (alloc mid : Alloc)
    (fst : Flat.State width.bits) (p : Core.Place) (r : Resolved) (t : Ty) (path : Path) :
    Prop where
  /-- the resolved type is the checker's -/
  ty : r.ty = t
  /-- the code leaves the place where the location says -/
  found : ∃ fst', PlaceFound run scope alloc mid r fst fst' path
  /-- a place that may be written is in a cell that may be written -/
  writable : Check.placeWritable ctx p = .ok true → RootWritable run scope path

/-- The type `resolvePlace` gives a place is the checker's. -/
public theorem resolvePlace_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope p a = .ok (r, a') → Check.placeTy ctx p = .ok t → r.ty = t
  | .var idx, a, a', r, t, low, typed => by
    cases hv : scope.vars[idx]? with
    | none => simp only [resolvePlace, hv, M.refuse_ok] at low
    | some
      var =>
      obtain ⟨cv, hc, rfl⟩ : ∃ cv, ctx.vars[idx]? = some cv ∧ cv.ty = t := by
        simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
        split at typed; exact ⟨_, ‹_›, Except.ok.inj typed⟩; cases typed
      have tyEq : cv.ty = var.ty := by
        simpa only [hc, hv, List.getElem?_map, Option.map_some, Option.some.injEq] using
          congrArg (·[idx]?) agrees.vars
      simp only [resolvePlace, hv] at low; rw [tyEq]; rcases var with ⟨vty, home, w⟩
      cases home with
      | none => exact (M.pure_ok.1 low).1 ▸ rfl
      | frame _ =>
        obtain ⟨_, _, -, h⟩ := M.bind_ok.1 low; exact (M.pure_ok.1 h).1 ▸ rfl
      | slot _ => cases vty <;> exact (M.pure_ok.1 low).1 ▸ rfl
  | .field base k, a, a', r, t, low, typed => by
    obtain ⟨⟨_, loc, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain rfl := resolvePlace_ty agrees base baseOk tb
    cases ty₁ with
    | struct fields =>
      cases loc <;> simp only [M.refuse_ok] at rest
      cases hg : fields.get? k <;> cases ho : (fields.fieldOffsets scope.width)[k]? <;>
        simp only [hg, ho, M.refuse_ok, StateT.pure, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at rest hty
      exact rest.1 ▸ hty
    | _ => simp only [M.refuse_ok] at rest
  | .index base _, a, a', r, t, low, typed => by
    obtain ⟨⟨_, loc, ty₁⟩, a₁, baseOk, _, _, _, rest⟩ := by
      simpa only [resolvePlace, M.bind_ok] using low
    obtain ⟨_, -, t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain rfl := resolvePlace_ty agrees base baseOk tb
    cases ty₁ <;> (cases loc <;> simp only [M.refuse_ok] at rest) <;>
      simp only [pure, Except.pure, Except.ok.injEq] at hty
    · split at rest
      · exact (M.pure_ok.1 rest).1 ▸ hty
      · obtain ⟨_, _, -, h⟩ := M.bind_ok.1 rest; exact (M.pure_ok.1 h).1 ▸ hty
    · obtain ⟨_, _, -, h⟩ := M.bind_ok.1 rest; exact (M.pure_ok.1 h).1 ▸ hty
  | .deref base, a, a', r, t, low, typed => by
    obtain ⟨⟨_, loc, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain rfl := resolvePlace_ty agrees base baseOk tb
    cases ty₁ <;> (cases loc <;> simp only [M.refuse_ok] at rest) <;>
      simp only [pure, Except.pure, Except.ok.injEq] at hty
    · exact (M.pure_ok.1 rest).1 ▸ hty
    · obtain ⟨_, _, -, h⟩ := M.bind_ok.1 rest; exact (M.pure_ok.1 h).1 ▸ hty

/-- A variable resolves to its cell: in slots or nowhere, in place, or in memory at the address
of its bytes, which `frameAddr` puts in a fresh slot. -/
private theorem found_var (inv : Inv run scope alloc st fst) (agrees : Agrees scope ctx) {idx : Nat}
    {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.var idx) r mid t path) :
    Found run scope ctx alloc mid fst (.var idx) r t path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  cases hv : scope.vars[idx]? with
  | none => simp only [resolvePlace, hv, M.refuse_ok] at lowered
  | some
    var =>
    have lt : idx < st.cells.length := by
      rw [inv.cells.1]; exact (List.getElem?_eq_some_iff.1 (cellsOf_var (run := run) hv)).1
    have cell :
      cellAt (cellsOf run scope) (st.cells.length - 1 - idx) = some (varCell width run.dataAddr var) := by
      simp only [cellAt, ← inv.cells.1, show st.cells.length - 1 - idx < st.cells.length by omega,
        ↓reduceIte, show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega,
        cellsOf_var hv]
    simp only [Core.Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved; subst resolved
    refine ⟨resolvePlace_ty agrees _ lowered typed, ?_, fun w => ⟨_, cell, ?_⟩⟩
    · cases home : var.home
      case none =>
        simp only [resolvePlace, hv, home] at lowered
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
        exact
          ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
            ⟨rfl, _, cell, by simp only [varCell, home, cellPlaceOf], by simp only [varCell, home]⟩,
            fun m hm =>
            inv.allocated.slots m
              (List.mem_flatMap.2
                ⟨_, List.mem_of_getElem? (cellsOf_var hv), by
                  simp only [varCell, home, Cell.slots, locSlots] at hm ⊢; exact hm⟩)⟩
      case slot =>
        cases hty : var.ty with
        | scalar s =>
          simp only [resolvePlace, hv, home, hty] at lowered
          rw [inv.scopeWidth] at lowered
          by_cases hw : Ty.isWide width (.scalar s) = true
          · simp only [hw, ↓reduceIte] at lowered
            obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
            exact
              ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
                ⟨rfl, _, cell, by simp only [varCell, home, hty, hw, ↓reduceIte, cellPlaceOf], by
                  simp only [varCell, home, hty, hw, ↓reduceIte]⟩,
                fun m hm =>
                inv.allocated.slots m
                  (List.mem_flatMap.2
                    ⟨_, List.mem_of_getElem? (cellsOf_var hv), by
                      simp only [varCell, home, hty, hw, ↓reduceIte, Cell.slots, locSlots,
                          List.mem_cons, List.not_mem_nil] at hm ⊢ <;>
                        exact hm⟩)⟩
          · have hw' : Ty.isWide width (.scalar s) = false := Bool.eq_false_iff.2 hw
            simp only [hw', Bool.false_eq_true, ↓reduceIte] at lowered
            obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
            exact
              ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
                ⟨rfl, _, cell, by simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte, cellPlaceOf], by
                  simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte]⟩,
                fun m hm =>
                inv.allocated.slots m
                  (List.mem_flatMap.2
                    ⟨_, List.mem_of_getElem? (cellsOf_var hv), by
                      simp only [varCell, home, hty, hw', Bool.false_eq_true, ↓reduceIte, Cell.slots, locSlots,
                          List.mem_cons, List.not_mem_nil] at hm ⊢ <;>
                        exact hm⟩)⟩
        | _ =>
          simp only [resolvePlace, hv, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte] at lowered
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
          exact
            ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
              ⟨rfl, _, cell, by simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte, cellPlaceOf], by
                simp only [varCell, home, hty, Ty.isWide, Bool.false_eq_true, ↓reduceIte]⟩,
              fun m hm =>
              inv.allocated.slots m
                (List.mem_flatMap.2
                  ⟨_, List.mem_of_getElem? (cellsOf_var hv), by
                    simp only [varCell, home, hty, Ty.isWide, Cell.slots, locSlots, List.mem_cons,
                        List.not_mem_nil, if_neg Bool.false_ne_true] at hm ⊢ <;>
                      exact hm⟩)⟩
      case frame
        off =>
        obtain ⟨t', a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
          simpa only [resolvePlace, hv, home, M.bind_ok, M.pure_ok, freshSlot_ok] using lowered
        have vc : varCell width run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ := by
          simp only [varCell, home]
        obtain ⟨fits, -⟩ :=
          inv.spans _ (List.mem_of_getElem? (cellsOf_var hv)) _
            (by
              rw [vc]; rfl)
        have temp := inv.allocated.temp (Nat.le_refl alloc.nextSlot)
        refine
          ⟨_, Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
            ⟨⟨run.dataAddr + off, var.ty, var.writable⟩, by
              simp only [homeIn, pathHome, cell, vc, selAddr, Option.map_some], rfl, fun pos => by
              simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte,
                BitVec.toNat_ofNat] at fits pos ⊢;
              exact Nat.mod_eq_of_lt (by omega), by
              simp only [inv.dataAddr, Frame.set_slots, ↓reduceIte, BitVec.add_zero], fun c hc ht =>
              absurd ht (temp.1 c hc)⟩,
            fun m hm => by
            simp only [locSlots, List.mem_singleton] at hm; subst hm;
            exact ⟨Nat.lt_succ_self _, temp.2⟩⟩
    · have hw := congrArg (·[idx]?) agrees.writable
      cases hc : ctx.vars[idx]? <;>
        simp only [Check.placeWritable, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
          List.getElem?_map, hv, Option.map_some, Option.some.injEq] at w hw
      · cases w
      · unfold varCell; split <;> (try split) <;> (try split) <;> dsimp only <;> rw [← hw] <;> exact Except.ok.inj w

/-- The induction hypothesis of `resolvePlace_found` for a place's base. -/
public abbrev BaseFound (run : Run width) (scope : Scope) (ctx : Check.Ctx) (st : State) (alloc : Alloc)
    (fst : Flat.State width.bits) (base : Core.Place) : Prop :=
  ∀ {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
    Resolves scope ctx st alloc base r mid t path → Found run scope ctx alloc mid fst base r t path

/-- A field resolves to its offset past its structure's address. -/
private theorem found_field (inv : Inv run scope alloc st fst) {base : Core.Place} {k : Nat} {r : Resolved}
    {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.field base k) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.field base k) r t path := by
  obtain ⟨low, typed, resolved⟩ := h
  obtain ⟨⟨code₁, loc₁, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
  simp only [Core.Place.resolve] at resolved;
  split at resolved <;> simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb; subst resolved
  obtain ⟨t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  obtain ⟨rfl, ⟨fst₁, fb⟩, wb⟩ := ih ⟨baseOk, tb, hb⟩
  cases ty₁ with
  | struct fields =>
    cases loc₁ <;> simp only [M.refuse_ok] at rest
    cases hget : fields.get? k <;> cases hoff : (fields.fieldOffsets scope.width)[k]? <;>
      simp only [hget, hoff, M.refuse_ok] at rest
    rename_i fty off; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
    obtain rfl : fty = t := by simpa only [hget, pure, Except.pure, Except.ok.injEq] using typed
    rw [inv.scopeWidth] at hoff
    exact
      ⟨rfl,
        ⟨fst₁, fb.reach, fb.fresh, fb.at_.step fun addr => by simp only [selAddr, hget, hoff],
          fb.below⟩,
        wb⟩
  | _ => simp only [M.refuse_ok] at rest

/-- The target of a reference's word is a home of the reference's target type, in a cell that
may be written when the reference is exclusive. -/
private theorem refTarget {width : Width} {run : Run width} {scope : Scope} {ex : Bool} {target : Ty}
    {p : Path} {w : Nat} (h : refAddr (homeIn run scope) ex target p = some w) :
    ∃ home,
      homeIn run scope p = some home ∧
        home.ty = target ∧ (ex = true → RootWritable run scope p) ∧ w = home.addr := by
  unfold refAddr at h;
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next home hh cond =>
    obtain ⟨_, _, hc, -⟩ := homeIn_cell hh;
    exact
      ⟨home, hh, cond.1, fun e =>
        ⟨_, hc, by
          simp [e] at cond; exact cond.2⟩,
        h.symm⟩

/-- A dereference resolves to the address its reference holds: the reference's slot, or a
fresh slot loaded from the reference's bytes. -/
private theorem found_deref (inv : Inv run scope alloc st fst) {base : Core.Place} {r : Resolved}
    {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.deref base) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.deref base) r t path := by
  obtain ⟨low, typed, resolved⟩ := h; have bits := width.valid
  obtain ⟨⟨code₁, loc₁, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
  simp only [Core.Place.resolve] at resolved;
  split at resolved <;> (try split at resolved) <;>
    simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb _ target' hv; subst resolved
  obtain ⟨t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  obtain ⟨rfl, ⟨fst₁, fb⟩, -⟩ := ih ⟨baseOk, tb, hb⟩; have inv₁ := fb.fresh.inv inv
  cases ty₁ with
  | ref ex
    target =>
    obtain rfl : target = t := by simpa only [pure, Except.pure, Except.ok.injEq] using typed
    have wderef :
      ∀ {p : Path},
        (ex = true → RootWritable run scope p) →
          Check.placeWritable ctx (.deref base) = .ok true → RootWritable run scope p :=
      fun wr w =>
      wr
        (by
          simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure] at w;
          obtain ⟨_, ⟨⟩, w⟩ := w; exact Except.ok.inj w)
    cases loc₁ with
    | slot n =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest; obtain ⟨sel, c, hc, cplace, cty⟩ := fb.at_
      simp only [cellPlaceOf, Option.some.injEq] at cplace
      obtain ⟨-, w, hw, slot⟩ := by
        simpa only [Holds, ← cplace, cty, wordOf] using
          inv.rootHolds hc
            (by
              rw [← hv]; rcases bp with ⟨r₀, s₀⟩; dsimp at sel; subst sel; rfl)
      obtain ⟨home, hh, rfl, wr, rfl⟩ := refTarget hw;
      have inN : n ∈ c.slots := by simp only [Cell.slots, ← cplace, List.mem_singleton]
      refine
        ⟨rfl,
          ⟨fst₁, fb.reach, fb.fresh,
            inv₁.derefAt hh ?_ (inv.refSlot hc inN (by simp only [Cell.isRef, cty])), by
            simpa only [locSlots] using fb.below⟩,
          wderef wr⟩
      rw [fb.fresh.slots n
          (inv.allocated.slots n
              (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? (cellAt_index hc).2, inN⟩)).1,
        slot]
    | mem a
      o =>
      obtain ⟨wAcc, a_w, wOk, t', a₂, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
        simpa only [M.bind_ok, freshSlot_ok] using rest
      rw [inv.scopeWidth] at wOk
      obtain ⟨wAccBytes, rfl⟩ := accessOf_ok wOk
      obtain ⟨home₁, hh₁, homeTy, addr, -, -⟩ := fb.at_;
      obtain ⟨fits, v₁, get, bytes, enc, read⟩ := inv₁.pathValue hh₁
      obtain rfl := Option.some.inj (hv.symm.trans get); simp only [homeTy] at enc fits
      obtain ⟨w, hw, rfl⟩ := by simpa only [Ty.encodeIn, Option.map_eq_some_iff] using enc
      obtain ⟨home, hh, rfl, wr, rfl⟩ := refTarget hw
      have sizeW : Ty.size width (.ref ex home.ty) = width.bytes := by
        simp only [Ty.size, Ty.shape]
      rw [sizeW] at fits addr
      have at_ : effectiveAddr (fst₁.frame.slots a) o = home₁.addr := by
        rw [effectiveAddr_of_fits (size := width.bytes)
            (by rcases width.valid with h | h <;> simp [Width.bytes, h] at fits ⊢ <;> omega)
            (by
              rw [addr (by rcases width.valid with h | h <;> simp [Width.bytes, h] at fits ⊢ <;> omega)]
              rcases width.valid with h | h <;> simp [Width.bytes, h] at fits ⊢ <;> omega),
          addr (by rcases width.valid with h | h <;> simp [Width.bytes, h] at fits ⊢ <;> omega)]
      have readable := inv₁.homeReadable hh₁; rw [homeTy, sizeW, ← wAccBytes] at readable
      have grows := (grows_resolvePlace _ _ _ _ _ baseOk).slots;
      have temp := inv.allocated.temp grows
      refine
        ⟨rfl,
          ⟨_, fb.reach.seq (Reaches.load (dst := a_w.nextSlot) (width := wAcc) at_ readable),
            fb.fresh.trans (OnlyFresh.set grows _),
            ((OnlyFresh.set (alloc := alloc) grows _).inv inv₁).derefAt hh ?_
              (fun c hc ht => absurd ht (temp.1 c hc)),
            fun m hm => by
            simp only [locSlots, List.mem_singleton] at hm; subst hm;
            exact ⟨Nat.lt_succ_self _, temp.2⟩⟩,
          wderef wr⟩
      rw [Memory.natBytes_length, ← wAccBytes] at read
      simp only [Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat, read,
        Layout.bytesToNat_natBytes]
      apply BitVec.eq_of_toNat_eq
      have hbits : wAcc.bytes * 8 = width.bits := by
        rw [wAccBytes]; rcases width.valid with h | h <;> simp [Width.bytes, h]
      have hpow : 256 ^ wAcc.bytes = 2 ^ width.bits := by
        rw [wAccBytes]; rcases width.valid with h | h <;> simp [Width.bytes, h] <;> decide
      simp only [BitVec.toNat_ofNat, hbits, hpow]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
    | _ => simp only [M.refuse_ok] at rest
  | _ => simp only [M.refuse_ok] at rest

/-- An index resolves to the element's address, computed from the address of the array, or the
address of a slice's first element, by `indexAddr`. -/
private theorem found_index (inv : Inv run scope alloc st fst) {base : Core.Place} {i : Atom} {r : Resolved}
    {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.index base i) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.index base i) r t path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  have bits := width.valid; have sw := inv.scopeWidth
  obtain ⟨⟨code₁, loc₁, ty₁⟩, a₁, baseOk, ⟨icode, iop⟩, a₂, idxOk, rest⟩ := by
    simpa only [resolvePlace, M.bind_ok] using lowered
  simp only [Core.Place.resolve] at resolved; split at resolved;
  case h_2 => simp only [reduceCtorEq] at resolved
  rename_i bp iv hb hi
  obtain ⟨_, -, t₁, tb, typed⟩ := by
    simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
  obtain ⟨rfl, ⟨fst₁, fb⟩, wb⟩ := ih ⟨baseOk, tb, hb⟩
  have g₁ := grows_resolvePlace _ _ _ _ _ baseOk; have g₂ := grows_atomOperand _ _ _ _ _ idxOk
  rw [sw] at hi
  have inv₁ := (fb.fresh.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fst₂, reach₂, fresh₂, iopv⟩ := atomOperand_usize inv₁ idxOk hi
  have iopBelow : ∀ k, iop = .slot k → k < a₂.nextSlot := fun k hk => by
    subst hk; exact atomOperand_below inv₁ idxOk
  have fresh := fb.fresh.trans (fresh₂.mono g₁.slots)
  have index :
    ∀ {elem : Ty} {path' : Path} {w : Bool} (a o B : Nat) {acode tSlot a₃},
      a < a₁.nextSlot →
        indexAddr (.slot a) iop (Ty.size width elem) a₂ = .ok ((acode, tSlot), a₃) →
        (0 < Ty.size width elem → (fst₁.frame.slots a).toNat + o = B) →
        fst₁.frame.slots a + BitVec.ofNat width.bits o = BitVec.ofNat width.bits B →
        homeIn run scope path' = some ⟨B + iv * Ty.size width elem, elem, w⟩ →
        ∃ fst₃,
          PlaceFound run scope alloc a₃ ⟨seqs [code₁, icode, acode], .mem tSlot o, elem⟩ fst fst₃
            path' := by
    intro elem path' w a o B acode tSlot a₃ aBelow addrOk hB word newHome
    have fits := (inv.pathValue newHome).1; simp only at fits
    obtain ⟨ge, lt, fst₃, reach₃, fresh₃, value⟩ :=
      indexAddr_reaches (ctx := run.flat) fst₂ addrOk fun k hk =>
        hk.elim
          (fun h => by
            cases h; exact Nat.lt_of_lt_of_le aBelow g₂.slots)
          (iopBelow k)
    rw [Operand.eval_slot, fresh₂.slots a aBelow, iopv] at value
    have tmp := inv.allocated.temp (Nat.le_trans (g₁.trans g₂).slots ge)
    refine
      ⟨fst₃, Reaches.seqs_cons fb.reach (Reaches.seqs_cons reach₂ reach₃),
        fresh.trans (fresh₃.mono (g₁.trans g₂).slots),
        ⟨_, newHome, rfl, fun pos => by
          simp only at pos ⊢; have := hB pos
          simp only [value, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod,
            Nat.add_mod_mod]
          rw [Nat.mod_eq_of_lt (by omega)]; omega, by
          rw [value, BitVec.ofNat_add, ← word, BitVec.ofNat_mul]; ac_rfl, fun c hc ht =>
          absurd ht (tmp.1 c hc)⟩,
        fun m hm => by
        simp only [locSlots, List.mem_singleton] at hm; subst hm; exact ⟨lt, tmp.2⟩⟩
  cases ty₁ with
  | arr elem n =>
    cases loc₁ with
    | mem a o =>
      simp only [pure, Except.pure, Except.ok.injEq] at rest typed; subst typed
      obtain ⟨home, hh, homeTy, addr, word, refs⟩ := fb.at_;
      obtain ⟨-, v, get, bytes, enc, -⟩ := inv.pathValue hh
      cases v <;> simp only [homeTy, Ty.encodeIn, reduceCtorEq] at enc; rename_i elems
      have len : elems.length = n := by
        split at enc; exact ‹elems.length = n›; cases enc
      simp only [get] at resolved;
      split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved; subst resolved
      have sel :
        selAddr width home.ty home.addr [iv] =
          some (home.addr + iv * Ty.size width elem, elem) := by
        simp only [homeTy, selAddr, show iv < n by omega, ↓reduceIte]
      have := selAddr_within width _ _ _ _ _ sel
      have wb' : Check.placeWritable ctx (.index base i) = .ok true → RootWritable run scope bp :=
        fun w => by
        simp only [Check.placeWritable, tb, except_bind_ok] at w; obtain ⟨_, ⟨⟩, w⟩ := w; exact wb w
      rw [sw] at rest; split at rest
      · next ty v =>
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
          obtain rfl : v = iv := by
            have hev := Atom.evalScalar_eval hi; simp only [Atom.eval] at hev;
            split at hev <;> cases hev; rfl
          exact
            ⟨rfl,
              ⟨fst₁, fb.reach, fb.fresh,
                fb.at_.step fun addr => by simp only [selAddr, show v < n by omega, ↓reduceIte],
                fun m hm =>
                ⟨Nat.lt_of_lt_of_le (fb.below m (by simpa only [locSlots] using hm)).1 g₂.slots,
                  (fb.below m (by simpa only [locSlots] using hm)).2⟩⟩,
              wb'⟩
      · obtain ⟨⟨acode, tSlot⟩, a₃, addrOk, rest⟩ := by simpa only [M.bind_ok] using rest
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
        exact
          ⟨rfl,
            index (w := home.writable) a o home.addr
              (fb.below a (by simp only [locSlots, List.mem_singleton])).1 addrOk
              (fun _ =>
                addr
                  (by
                    rw [← homeTy]; omega))
              word (by simp only [homeIn_snoc hh, sel, Option.map_some]),
            wb'⟩
    | _ => simp only [M.refuse_ok] at rest
  | slice ex elem =>
    cases loc₁ with
    | pair f =>
      simp only [pure, Except.pure, Except.ok.injEq, M.bind_ok] at rest typed; subst typed
      obtain ⟨⟨acode, tSlot⟩, a₃, addrOk, rest⟩ := rest; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
      rw [sw] at addrOk; obtain ⟨sel, c, hc, cplace, cty⟩ := fb.at_;
      simp only [cellPlaceOf, Option.some.injEq] at cplace
      cases hv : st.get bp with
      | none => simp only [hv, reduceCtorEq] at resolved
      | some
        v =>
        have holds :=
          inv.rootHolds hc
            (by
              rw [← hv]; rcases bp with ⟨r₀, s₀⟩; dsimp at sel; subst sel; rfl)
        cases v <;> simp only [Holds, ← cplace, cty] at holds
        obtain ⟨home, count, hh, homeTy, inside, hw, -, slotF, -⟩ := holds; rename_i array start len
        simp only [hv] at resolved;
        split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved;
        subst resolved
        have sel :
          selAddr width home.ty home.addr [start + iv] =
            some (home.addr + (start + iv) * Ty.size width elem, elem) := by
          simp only [homeTy, selAddr, show start + iv < count by omega, ↓reduceIte]
        have newHome :
          homeIn run scope { array with sel := array.sel ++ [start + iv] } =
            some
              ⟨home.addr + start * Ty.size width elem + iv * Ty.size width elem, elem,
                home.writable⟩ := by
          simp only [homeIn_snoc hh, sel, Option.map_some, Nat.add_mul, Nat.add_assoc]
        have fits := (inv.pathValue newHome).1
        have fBelow : f < alloc.nextSlot :=
          (inv.allocated.slots f
              (List.mem_flatMap.2
                ⟨c, List.mem_of_getElem? (cellAt_index hc).2, by
                  simp only [Cell.slots, ← cplace, List.mem_cons, true_or]⟩)).1
        refine
          ⟨rfl,
            index f 0 _ (Nat.lt_of_lt_of_le fBelow g₁.slots) addrOk
              (fun _ => by
                simp only at fits;
                rw [fb.fresh.slots f fBelow, slotF, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)];
                rfl)
              (by
                rw [fb.fresh.slots f fBelow, slotF]; simp only [BitVec.add_zero])
              newHome,
            fun w => by
            obtain ⟨_, _, hc', -⟩ := homeIn_cell hh
            simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure] at w
            obtain ⟨_, ⟨⟩, w⟩ := w; cases Except.ok.inj w;
            simp only [Bool.not_true, Bool.false_or] at hw; exact ⟨_, hc', hw⟩⟩
    | _ => simp only [M.refuse_ok] at rest
  | _ => cases loc₁ <;> simp only [M.refuse_ok] at rest

/-- The code of a resolved place leaves the place where its location says, from related states
and a checker's context that describes the scope, by induction over the place. -/
public theorem resolvePlace_found (inv : Inv run scope alloc st fst) (agrees : Agrees scope ctx) :
    ∀ p : Core.Place, BaseFound run scope ctx st alloc fst p
  | .var _, _, _, _, _, h => found_var inv agrees h
  | .field base _, _, _, _, _, h => found_field inv h (resolvePlace_found inv agrees base)
  | .index base _, _, _, _, _, h => found_index inv h (resolvePlace_found inv agrees base)
  | .deref base, _, _, _, _, h => found_deref inv h (resolvePlace_found inv agrees base)

end found

/-- A term on a place resolves the place after its tick as `resolvePlace_found` says, when Core
resolves it before the tick. -/
public theorem Before.placeFound {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {e : Exp} {st : State} {fst : Flat.State width.bits} (before : Before run low chk e st fst)
    {p : Core.Place} {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (lowered : resolvePlace low.scope p low.before = .ok (r, mid))
    (typed : Check.placeTy chk.ctx p = .ok t) (resolved : p.resolve run.core.width st = some path) :
    Found run low.scope chk.ctx low.before mid { fst with cost := fst.cost + 1 } p r t path :=
  resolvePlace_found (before.inv.tick) before.agrees p
    ⟨lowered, typed, by
      rw [before.inv.runOk.coreWidth] at resolved; rw [before.inv.scopeWidth]
      exact (Core.Place.resolve_addSteps _ st 1 p).trans resolved⟩

/-- A cell of an array type holds the array's elements, as many as its type says. -/
public theorem Holds.arr {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {elem : Ty} {n : Nat} {place : Place} {writable : Bool} {v : Val}
    (holds : Holds width homeOf fst ⟨.arr elem n, place, writable⟩ v) :
    ∃ elems, v = .agg elems ∧ elems.length = n := by
  cases place with
  | none => cases holds.1
  | pair _ => cases holds
  | slot _ =>
    obtain ⟨-, w, hw, -⟩ := holds; cases v <;> cases hw
  | mem _ =>
    obtain ⟨bytes, enc, -⟩ := holds
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
    split at enc <;>
      first
      | exact ⟨_, rfl, ‹_›⟩
      | cases enc

/-- A cell of a slice type holds a slice in its pair of slots. -/
public theorem Holds.slice {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {ex : Bool} {elem : Ty} {place : Place} {writable : Bool} {v : Val}
    (holds : Holds width homeOf fst ⟨.slice ex elem, place, writable⟩ v) :
    ∃ f array start len,
      place = .pair f ∧
        v = .slice array start len ∧ SliceHolds width homeOf fst f ex elem array start len := by
  cases place with
  | none => cases holds.1
  | mem _ =>
    obtain ⟨bytes, enc, -⟩ := holds; cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
  | slot _ =>
    obtain ⟨-, w, hw, -⟩ := holds; cases v <;> cases hw
  | pair f =>
    cases v with
    | slice array start len => exact ⟨f, array, start, len, rfl, rfl, holds⟩
    | _ => cases holds

/-! ## Reading a place -/

/-- The value at a resolved place is where its location says, as a source to copy from. -/
public theorem LocAt.srcOk {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Path} {loc : Loc} {v : Val} (at_ : LocAt run scope fst ty path loc)
    (below : ∀ n ∈ locSlots loc, n < mid.nextSlot ∧ n ∉ hiddenSlots scope)
    (get : st.get path = some v) : SrcOk run scope mid fst ty v loc.src := by
  cases loc with
  | mem a o =>
    obtain ⟨home, hh, rfl, addr, -, -⟩ := at_;
    obtain ⟨-, v', get', bytes, enc, read⟩ := inv.pathValue hh
    obtain rfl := Option.some.inj (get.symm.trans get')
    have len := Ty.encodeIn_length width _ _ _ _ enc; simp only at len
    refine
      ⟨⟨bytes, enc, fun pos => by
          have := (inv.pathValue hh).1; rw [addr (by omega)]; omega, by
          rcases Nat.eq_zero_or_pos bytes.length with zero | pos
          · simp [zero, Memory.readable]
          · rw [addr (by omega), len]; exact inv.homeReadable hh, by
          rcases Nat.eq_zero_or_pos bytes.length with zero | pos
          · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
          · rw [addr (by omega)]; exact read⟩,
        fun n hn =>
        (below n
            (by
              simp only [Loc.src, srcSlots] at hn; simp [locSlots, hn])).1,
        by simp [Loc.src], fun t o' h => by
        cases h; exact ⟨path, home, hh, rfl, addr⟩⟩
  | _ =>
    obtain ⟨sel, c, hc, place, rfl⟩ := at_
    have holds :=
      inv.rootHolds hc
        (by
          cases path; dsimp at sel; subst sel; exact get)
    simp only [cellPlaceOf, Option.some.injEq] at place
    refine
      ⟨by simpa only [Loc.src, SrcAt, Holds, ← place, Flat.Operand.eval] using holds, fun n hn =>
        (below n
            (by
              simp only [Loc.src, srcSlots] at hn; simp only [locSlots, hn])).1,
        fun f hf => ?_, fun _ _ h => by simp only [Loc.src, reduceCtorEq] at h⟩
    revert hf; simp only [Loc.src, Src.pair.injEq, reduceCtorEq, false_implies]
    try
      (intro hf; subst hf;
       exact
         ⟨c, List.mem_of_getElem? (cellAt_index hc).2, by
           simp only [Cell.slots, ← place, List.mem_cons, true_or], by
           simp only [Cell.slots, ← place, List.mem_cons, true_or, or_true]⟩)

/-- If `resolvePlace` returns a memory location whose base slot was allocated before `resolvePlace`,
that slot belongs to a cell in `cellsOf run scope`. -/
private theorem indexAddr_slot {base idx : Flat.Operand} {sz : Nat} {a a' : Alloc} {c : Flat.Stmt} {t : Nat}
    (h : indexAddr base idx sz a = .ok ((c, t), a')) : a.nextSlot ≤ t := by
  by_cases h1 : sz = 1 <;> simp only [indexAddr, h1, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok,
    Prod.mk.injEq] at h
  · obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩ := h; exact Nat.le_refl _
  · obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h; simp at h; omega

private theorem resolvePlace_mem_slot {width : Width} {run : Run width} (scope : Scope)
    (hsw : scope.width = width) (q : Core.Place) (alloc mid' : Alloc) (rq : Resolved)
    (hq : resolvePlace scope q alloc = .ok (rq, mid'))
    (a' : Nat) (ha' : a' ∈ locSlots rq.loc) (hlt : a' < alloc.nextSlot) :
    ∃ c ∈ cellsOf run scope, a' ∈ c.slots := by
  match q with
  | .var idx =>
    cases hv : scope.vars[idx]? with
    | none => simp [resolvePlace, hv] at hq
    | some var =>
      simp only [resolvePlace, hv] at hq
      cases home : var.home with
      | none =>
        simp only [home, M.pure_ok, Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq; simp [locSlots] at ha'
      | slot s =>
        cases hty : var.ty <;> simp only [home, hty, M.pure_ok, Prod.mk.injEq] at hq
        all_goals
          first
          | (obtain ⟨rfl, rfl⟩ := hq
             refine ⟨varCell width run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
             simp only [varCell, home, hty, Cell.slots, locSlots] at ha' ⊢
             exact ha')
          | (by_cases hw : Ty.isWide scope.width var.ty = true
             · have hwW : Ty.isWide width var.ty = true := by rw [← hsw]; exact hw
               simp only [hty] at hw hwW
               simp only [hw, ↓reduceIte] at hq
               obtain ⟨rfl, rfl⟩ := hq
               refine ⟨varCell width run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
               simp only [varCell, home, hty, hwW, ↓reduceIte, Cell.slots, locSlots] at ha' ⊢
               exact ha'
             · have hw' : Ty.isWide scope.width var.ty = false := Bool.eq_false_iff.2 hw
               have hwW : Ty.isWide width var.ty = false := by rw [← hsw]; exact hw'
               simp only [hty] at hw' hwW
               simp only [hw', Bool.false_eq_true, ↓reduceIte] at hq
               obtain ⟨rfl, rfl⟩ := hq
               refine ⟨varCell width run.dataAddr var, List.mem_of_getElem? (cellsOf_var hv), ?_⟩
               simp only [varCell, home, hty, hwW, Bool.false_eq_true, ↓reduceIte, Cell.slots, locSlots] at ha' ⊢
               exact ha')
      | frame _ =>
        simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hq
        obtain ⟨_, _, _, rfl, rfl⟩ := hq
        simp only [locSlots, List.mem_singleton] at ha'; subst ha'; omega
  | .deref base =>
    obtain ⟨⟨_, loc₁, ty₁⟩, a₁, bOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hq
    have g₁ := grows_resolvePlace _ _ _ _ _ bOk
    cases ty₁ with
    | ref _ _ =>
      cases loc₁ with
      | none | pair _ => simp [M.bind_ok] at rest
      | slot s =>
        simp only [M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl⟩ := rest
        exact resolvePlace_mem_slot scope hsw base alloc a₁ _ bOk a' (by simpa [locSlots] using ha') hlt
      | mem _ _ =>
        obtain ⟨wAcc, a_w, wOk, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using rest
        obtain ⟨_, rfl⟩ := accessOf_ok wOk
        simp only [locSlots, List.mem_singleton] at ha'; subst ha'
        have := g₁.slots; omega
    | _ => simp [M.bind_ok] at rest
  | .field base k =>
    obtain ⟨⟨_, loc₁, ty₁⟩, a₁, bOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hq
    cases ty₁ with
    | struct fields =>
      cases loc₁ with
      | none | slot _ | pair _ => simp [M.bind_ok] at rest
      | mem addr _ =>
        cases hget : fields.get? k <;> simp only [hget, M.bind_ok, M.refuse_ok] at rest
        cases hoff : (TyList.fieldOffsets scope.width fields)[k]? <;>
          simp only [hoff, M.bind_ok, M.refuse_ok, M.pure_ok, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl⟩ := rest
        exact resolvePlace_mem_slot scope hsw base alloc a₁ _ bOk a' (by simpa [locSlots] using ha') hlt
    | _ => simp [M.bind_ok] at rest
  | .index base i =>
    obtain ⟨⟨_, loc₁, ty₁⟩, a₁, bOk, _, a₂, iOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using hq
    have g₁₂ := (grows_resolvePlace _ _ _ _ _ bOk).trans (grows_atomOperand _ _ _ _ _ iOk)
    cases ty₁ with
    | arr _ _ =>
      cases loc₁ with
      | none | slot _ | pair _ => simp [M.bind_ok] at rest
      | mem _ _ =>
        cases i <;> simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at rest <;>
          first
          | (obtain ⟨rfl, rfl⟩ := rest
             exact resolvePlace_mem_slot scope hsw base alloc a₁ _ bOk a' (by simpa [locSlots] using ha') hlt)
          | (obtain ⟨⟨_, t'⟩, hrest⟩ := rest
             obtain ⟨a₃, hIdx, hres, rfl⟩ := hrest
             have hge := indexAddr_slot hIdx
             rw [← hres] at ha'
             simp only [locSlots, List.mem_singleton] at ha'; subst ha'
             have := g₁₂.slots; omega)
    | slice _ _ =>
      cases loc₁ with
      | none | slot _ | mem _ _ => simp [M.bind_ok] at rest
      | pair _ =>
        obtain ⟨⟨_, t'⟩, a₃, hIdx, hres, rfl⟩ := by
          simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using rest
        have hge := indexAddr_slot hIdx
        rw [← hres] at ha'
        simp only [locSlots, List.mem_singleton] at ha'; subst ha'
        have := g₁₂.slots; omega
    | _ => simp [M.bind_ok] at rest

/-- Reading a place copies the value at its path, which the resolved place's code leaves where
its location says, to the destination. -/
public theorem read_sim (width : Width) (p : Core.Place) : ExpSim width (.read p) := by
  intro run low chk st fst out before eval
  obtain ⟨r, mid, rOk, copyCode, after, copyOk, lowCode, rfl⟩ := by
    simpa only [lowerExp_read, M.bind_ok, M.pure_ok] using before.lowered
  obtain ⟨t, typedP, chkTy⟩ := by
    simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using before.typed
  simp only [Exp.eval] at eval;
  split at eval <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at eval
  obtain ⟨v, hget, rfl⟩ := eval
  obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := before.placeFound rOk typedP ‹_›
  have src := found.at_.srcOk (found.fresh.inv before.inv.tick) found.below hget
  rw [← lowCode]
  refine
    before.storesCharged chkTy.symm found.fresh
      ⟨grows_resolvePlace _ _ _ _ _ rOk, grows_copy _ _ _ _ _ _ _ copyOk⟩
      (fun unit => (unit ▸ src.holds).unit) fun ready => ?_
  rw [before.inv.scopeWidth] at copyOk
  have pairApart :
      (∀ lo hi g, r.loc.src = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
        (∀ a o g, r.loc.src = .mem a o → low.dest = .pair g → a ≠ g) := by
    refine ⟨fun lo hi g h _ => by cases hloc : r.loc <;> simp [hloc, Loc.src] at h, fun a o g hs hd => ?_⟩
    have hg_old : g < low.before.nextSlot :=
      ((before.start chkTy.symm).dest.below g (by simp [hd, destSlots])).1
    have hg_fresh : ∀ c ∈ cellsOf run low.scope, g ∉ c.slots :=
      fun c hc => (before.start chkTy.symm).dest.fresh.1 g (by simp [hd, destSlots]) c hc
    have ha_in : a ∈ locSlots r.loc := by
      cases hr : r.loc <;> simp [hr, Loc.src] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> simp [locSlots]
    intro heq; subst heq
    obtain ⟨c, hc, hmem⟩ := resolvePlace_mem_slot low.scope before.inv.scopeWidth p low.before mid r rOk a ha_in hg_old
    exact hg_fresh c hc hmem
  cases hr : r.loc with
  | pair n =>
    by_cases hw : Ty.isWide width r.ty = true
    · simp only [hr, hw, ↓reduceIte] at copyOk
      cases hty : r.ty with
      | scalar s =>
        simp only [hty] at hw src hget
        have hw' : width.bytes < s.bytes width := by simpa [Ty.isWide] using hw
        have hw48 : width = .w32 ∧ (s = .u64 ∨ s = .i64) := by
          rcases width.valid with h32 | h64
          · constructor
            · cases width; simp at h32; subst h32; rfl
            · cases s <;> simp [Scalar.bytes, Width.bytes, h32] at hw' ⊢ <;> simp
          · exfalso; cases s <;> simp [Scalar.bytes, Width.bytes, h64] at hw'
        cases hv : v with
        | scalar s' val =>
          subst hv
          have holdsW := src.holds
          simp only [hr, Loc.src, SrcAt, hty, Holds] at holdsW
          obtain ⟨rfl, lt, hadmits, hlo, hhi⟩ := holdsW
          obtain ⟨c, hc, _, hpn1⟩ := src.pairCell n (by simp [hr, Loc.src])
          let srcW : SrcOk run low.scope mid fst₁ (.scalar s) (.scalar s val) (.wide (.slot n) (.slot (n + 1))) :=
            { holds := ⟨s, val, rfl, rfl, hw', hadmits, hlo, hhi⟩
              below := fun k hk => by
                simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
                rcases hk with rfl | rfl <;> exact src.below _ (by simp [hr, Loc.src, srcSlots])
              pairCell := fun _ h => by cases h
              memHome := fun _ _ h => by cases h }
          have pairApartW :
              (∀ lo hi g, Src.wide (.slot n) (.slot (n + 1)) = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
                (∀ a o g, Src.wide (.slot n) (.slot (n + 1)) = .mem a o → low.dest = .pair g → a ≠ g) :=
            ⟨fun lo hi g h1 hd => by
               cases h1
               have hg_fresh := (before.start chkTy.symm).dest.fresh.1 g (by simp [hd, destSlots]) c hc
               intro heq; cases heq; exact hg_fresh hpn1,
             fun _ _ _ h => by cases h⟩
          rw [hty] at copyOk ready
          obtain ⟨fst₂, charged, le, reach, stored⟩ :=
            copy_stored (ctx := run.flat) (srcW.copyReady ready pairApartW) copyOk
          exact ⟨fst₂, charged, by omega, found.reach.seq reach, stored⟩
        | _ =>
          have holdsW := src.holds
          simp only [hr, Loc.src, SrcAt, hty, Holds, hv] at holdsW
      | _ => simp [hty, Ty.isWide] at hw
    · simp only [hr, hw, Bool.false_eq_true, ↓reduceIte] at copyOk
      have copyOk' : copy width r.ty r.loc.src low.dest mid = .ok (copyCode, low.after) := by
        simpa [hr, Loc.src] using copyOk
      obtain ⟨fst₂, charged, le, reach, stored⟩ :=
        copy_stored (ctx := run.flat) (src.copyReady ready pairApart) copyOk'
      exact ⟨fst₂, charged, by omega, found.reach.seq reach, stored⟩
  | none | slot _ | mem _ _ =>
    simp only [hr] at copyOk
    rw [← hr] at copyOk
    obtain ⟨fst₂, charged, le, reach, stored⟩ :=
      copy_stored (ctx := run.flat) (src.copyReady ready pairApart) copyOk
    exact ⟨fst₂, charged, by omega, found.reach.seq reach, stored⟩

/-! ## The length of a place -/

/-- The value at a resolved place is held by a cell of the place's type: its whole cell, or its
home's bytes. -/
public theorem LocAt.holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst fst' : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty} {path : Path}
    {loc : Loc} {v : Val} (at_ : LocAt run scope fst' ty path loc) (get : st.get path = some v) :
    ∃ c : Cell,
      c.ty = ty ∧
        Holds width (homeIn run scope) fst c v ∧ ∀ n, c.place = .pair n → loc = .pair n := by
  cases loc with
  | mem a o =>
    obtain ⟨home, hh, rfl, -⟩ := at_
    obtain ⟨-, v', get', holds⟩ := inv.pathValue hh
    obtain rfl := Option.some.inj (get.symm.trans get')
    exact ⟨_, rfl, holds, fun _ h => nomatch h⟩
  | none
  | slot _
  | pair _ =>
    obtain ⟨sel, c, hc, place, rfl⟩ := at_
    refine
      ⟨c, rfl,
        inv.rootHolds hc
          (by
            rw [← get]; cases path; dsimp at sel; subst sel; rfl),
        fun n h => by
        rw [h] at place; cases place <;> rfl⟩

/-- The length of an array or slice place is a number put at the destination: the array's
length as an immediate, or a slice's length from its second slot. -/
public theorem len_sim (width : Width) (p : Core.Place) : ExpSim width (.len p) := by
  intro run low chk st fst out before eval
  obtain ⟨r, mid, rOk, rest⟩ := by
    simpa only [lowerExp_len, lowerLen, M.bind_ok] using before.lowered
  obtain ⟨t, typedP, chkTy⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  have bits := width.valid
  simp only [Exp.eval] at eval; split at eval; case h_2 => simp only [reduceCtorEq] at eval
  rename_i path hres
  cases hget : st.get path with
  | none => simp only [hget, reduceCtorEq] at eval
  | some v =>
    obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := before.placeFound rOk typedP hres
    obtain ⟨c, cty, holds, pairLoc⟩ := found.at_.holds before.inv hget
    have copied :
      ∀ {code : Flat.Stmt} (op : Flat.Operand) (n : Nat),
        copy low.scope.width .usize (.word op) low.dest mid = .ok (code, low.after) →
          seqs [.tick 1, code] = low.code →
          chk.ty = some .usize →
          n < 2 ^ width.bits →
          (∀ k, op = .slot k → k < mid.nextSlot) →
          op.eval { fst with cost := fst.cost + 1 }.frame = BitVec.ofNat width.bits n →
          out = .value (.usize n) st.tick →
          ∃ fuel,
            Finish run low.scope low.before chk.ty low.dest fst out
              (Flat.exec run.flat fuel low.code fst) :=
      fun {code} op n copyOk lowCode tyU lt below opEval outEq => by
      rw [← lowCode, outEq]
      refine
        before.stores tyU (OnlyFresh.refl _ _)
          ⟨grows_resolvePlace _ _ _ _ _ rOk, grows_copy _ _ _ _ _ _ _ copyOk⟩ (by simp) fun ready =>
          ?_
      rw [before.inv.scopeWidth] at copyOk
      exact
        copy_stored_flat (ctx := run.flat)
          ((⟨⟨by simp [Ty.admits, Scalar.size, lt], n, by simp [wordOf, Scalar.bytes], opEval⟩, fun k hk => by
                  cases op <;> simp only [srcSlots, List.not_mem_nil, List.mem_singleton] at hk;
                  subst hk; exact below k rfl, by simp, by simp⟩ :
                SrcOk run low.scope mid { fst with cost := fst.cost + 1 } .usize (.usize n)
                  (.word op)).copyReady
            ready (by simp))
          copyOk (by simp)
    rcases r with ⟨code, loc, ty⟩; rcases c with ⟨cty', place, writable⟩
    simp only at rest cty pairLoc holds; subst cty
    cases cty' with
    | arr elem n =>
      dsimp only at rest; split at rest;
      · simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
      rename_i small;
      obtain ⟨code', after, copyOk, lowCode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
      obtain ⟨elems, rfl, len⟩ := holds.arr; simp only [hget, Option.some.injEq] at eval;
      rw [before.inv.scopeWidth] at small
      exact
        copied (.imm n) n copyOk lowCode (ite_throw_ok chkTy).2 (by omega) (by simp) (by simp)
          (by rw [← len, eval])
    | slice ex elem =>
      cases loc with
      | pair
        _ =>
        obtain ⟨code', after, copyOk, lowCode, rfl⟩ := by
          simpa only [M.bind_ok, M.pure_ok] using rest
        simp only [pure, Except.pure, Except.ok.injEq] at chkTy
        obtain ⟨g, _, _, len, place, rfl, _, _, -, -, -, -, lt, -, slotLen⟩ := holds.slice
        obtain rfl := (Loc.pair.inj (pairLoc g place)).symm;
        simp only [hget, Option.some.injEq] at eval
        exact
          copied (.slot (g + 1)) len copyOk lowCode chkTy.symm lt
            (fun k hk => by
              cases hk;
              exact
                (found.below (g + 1) (by simp only [locSlots, List.mem_cons, true_or, or_true])).1)
            (by simpa using slotLen) eval.symm
      | _ => simp only [M.refuse_ok] at rest
    | _ => simp only [M.refuse_ok] at rest

/-! ## Borrows -/

/-- A place whose root cell may be written has a home that may be written. -/
public theorem RootWritable.home {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : RootWritable run scope path) (hh : homeIn run scope path = some home) :
    home.writable = true := by
  obtain ⟨_, _, hc', -⟩ := homeIn_cell hh; obtain ⟨c, hc, w⟩ := h
  rw [hc] at hc'; cases Option.some.inj hc'; exact w

/-- A place the checker accepts as written may be written. -/
public theorem expectWritable_ok {ctx : Check.Ctx} {p : Core.Place} {what : String} {u : Unit}
    (h : Check.expectWritable ctx p what = .ok u) : Check.placeWritable ctx p = .ok true := by
  unfold Check.expectWritable at h
  cases hw : Check.placeWritable ctx p <;> (try rename_i b; cases b) <;>
    simp only [hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  rfl

/-- The checker's test that a place may be written when `ex` holds passes, and so does what
follows it. -/
public theorem expectWritableIf_ok {ctx : Check.Ctx} {p : Core.Place} {what : String} {ex : Bool}
    {α : Type} {k : Except String α} {r : α}
    (h : (if ex = true then Check.expectWritable ctx p what >>= fun _ => k else k) = .ok r) :
    (ex = true → Check.placeWritable ctx p = .ok true) ∧ k = .ok r := by
  cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte, except_bind_ok] at h
  · exact ⟨nofun, h⟩
  · obtain ⟨u, ok, rest⟩ := h; exact ⟨fun _ => expectWritable_ok ok, rest⟩

/-- A reference's code does not depend on whether it is exclusive. -/
private theorem toDest_ref {width : Width} (e e' : Bool) (t : Ty) (dest : Dest) (make : Nat → Flat.Stmt) :
    toDest width (.ref e t) dest make = toDest width (.ref e' t) dest make := by cases dest <;> rfl

/-- A borrow puts the address of its place's home at the destination: the address slot of the
resolved place plus its offset. -/
public theorem borrow_sim (width : Width) (exclusive : Bool) (p : Core.Place) :
    ExpSim width (.borrow exclusive p) := by
  intro run low chk st fst out before eval
  obtain ⟨r, mid, rOk, rest⟩ := by
    simpa only [lowerExp_borrow, lowerBorrow, M.bind_ok] using before.lowered
  obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  obtain ⟨wr, rest'⟩ := expectWritableIf_ok checks; have chkTy := (ite_throw_ok rest').2
  obtain ⟨path, hres, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  obtain ⟨rfl, ⟨fst₁, found⟩, writable⟩ := before.placeFound rOk typedP hres
  rcases r with ⟨code, loc, ty⟩; cases loc <;> simp only [M.refuse_ok] at rest; rename_i a o
  obtain ⟨c, after, cOk, lowCode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
  obtain ⟨home, hh, homeTy, -, word, -⟩ := found.at_; rw [← lowCode]
  refine
    before.stores chkTy found.fresh
      ⟨grows_resolvePlace _ _ _ _ _ rOk, grows_toDest _ _ _ _ _ _ _ cOk⟩ (by simp) fun ready => ?_
  rw [before.inv.scopeWidth, toDest_ref false exclusive] at cOk
  obtain ⟨fst₂, reach, stored⟩ :=
    toDest_stored (word := home.addr) (v := .ref path) ready rfl
      (by
        cases exclusive <;> simp [wordOf, refAddr, hh, homeTy]; exact (writable (wr rfl)).home hh)
      (fun t => by simpa [Flat.BinOp.eval, word] using Reaches.bin fst₁ t .add (.slot a) (.imm o))
      cOk
  exact ⟨fst₂, found.reach.seq reach, stored⟩

/-- A double borrow puts the addresses of its two places' homes at the destination, as the two
words of a pair, each the address slot of its resolved place plus its offset. -/
public theorem borrow2_sim (width : Width) (p q : Core.Place) : ExpSim width (.borrow2 p q) := by
  intro run low chk st fst out before eval
  obtain ⟨rp, m₁, pOk, rq, m₂, qOk, rest⟩ := by
    simpa only [lowerExp_borrow2, lowerBorrow2, M.bind_ok] using before.lowered
  obtain ⟨tp, typedP, tq, typedQ, u₁, wp, u₂, wq, rest'⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using before.typed
  have chkTy := (ite_throw_ok rest').2; have bits := width.valid
  simp only [Exp.eval] at eval; split at eval; case h_2 => simp at eval
  rename_i pp qp hp hq
  split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval; subst eval
  have g₁ := grows_resolvePlace _ _ _ _ _ pOk; have g₂ := grows_resolvePlace _ _ _ _ _ qOk
  obtain ⟨rfl, ⟨fst₁, fP⟩, writP⟩ := before.placeFound pOk typedP hp
  have inv₁ := (fP.fresh.inv (before.inv.tick)).realloc (before.inv.allocated.grow g₁)
  obtain ⟨rfl, ⟨fst₂, fQ⟩, writQ⟩ :=
    resolvePlace_found inv₁ before.agrees q
      ⟨qOk, typedQ, by
        rw [before.inv.runOk.coreWidth] at hq; rw [before.inv.scopeWidth];
        exact (Core.Place.resolve_addSteps _ st 1 q).trans hq⟩
  rcases rp with ⟨_, lp, tp'⟩; rcases rq with ⟨_, lq, tq'⟩
  cases lp with
  | mem a o =>
    cases lq with
    | mem b o' =>
      obtain ⟨hP, hhP, homeP, -, wordP, -⟩ := fP.at_; obtain ⟨hQ, hhQ, homeQ, -, wordQ, -⟩ := fQ.at_
      have bBelow : b < m₂.nextSlot := (fQ.below b (by simp [locSlots])).1
      rw [← fQ.fresh.slots a (fP.below a (by simp [locSlots])).1] at wordP
      have fresh := fP.fresh.trans (fQ.fresh.mono g₁.slots)
      have encoded :
        Ty.encodeIn width (homeIn run low.scope) (.pair (.ref true tp') (.ref true tq'))
            (.agg [.ref pp, .ref qp]) =
          some (Memory.natBytes hP.addr width.bytes ++ Memory.natBytes hQ.addr width.bytes) := by
        rcases width.valid with hw | hw <;>
          simp [Ty.encodeIn, TyList.encodeFieldsIn, refAddr, hhP, hhQ, homeP, homeQ, Width.bytes, hw,
            Ty.align, Ty.size, Ty.shape, Layout.roundUp, Layout.structShape, Layout.fieldsEnd,
            Layout.maxAlign, TyList.shapes, Layout.zeros, (writP (expectWritable_ok wp)).home hhP,
            (writQ (expectWritable_ok wq)).home hhQ, Bool.or_true]
        all_goals rfl
      have size2W : Ty.size width (.pair (.ref true tp') (.ref true tq')) = 2 * width.bytes := by
        have := Ty.encodeIn_length width _ _ _ _ encoded; simp [Memory.natBytes_length] at this; omega
      cases hd : low.dest with
      | none =>
        obtain ⟨lowCode, rfl⟩ := by simpa only [hd, M.pure_ok] using rest
        exact
          lowCode ▸
            hd ▸
            before.stores (v := .agg [.ref pp, .ref qp]) chkTy fresh ⟨g₁.trans g₂, .refl _⟩
              (by simp) fun _ => ⟨_, Reaches.seqs_cons fP.reach fQ.reach, hd ▸ OnlyFresh.refl _ _⟩
      | mem d
        e =>
        obtain ⟨_, _, ⟨rfl, rfl⟩, wAcc, a₃, wOk, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, lowCode, lowAfter⟩ := by
          simpa only [hd, memDest, M.bind_ok, M.pure_ok, freshSlot_ok] using rest
        rw [before.inv.scopeWidth] at wOk
        obtain ⟨wAccBytes, rfl⟩ := accessOf_ok wOk
        rw [← lowCode, ← hd]
        refine
          before.stores (v := .agg [.ref pp, .ref qp]) chkTy fresh
            ⟨g₁.trans g₂, by
              rw [← lowAfter]; constructor <;> simp; omega⟩
            (by simp) fun ready => ?_
        rw [hd] at ready ⊢
        obtain ⟨room, writable⟩ :=
          DestOk.room ready
            (by
              rw [size2W]; have := _root_.Millipede.Core.Width.bytes_pos width; omega);
        rw [size2W] at room writable
        have hbp := _root_.Millipede.Core.Width.bytes_pos width
        have dt : d ≠ a₃.nextSlot ∧ d ≠ a₃.nextSlot + 1 := by
          have := ready.dest.reads d (by simp only [destReads, List.mem_singleton]); omega
        have at₁ : effectiveAddr (fst₂.frame.slots d) e = (fst₂.frame.slots d).toNat + e :=
          effectiveAddr_of_fits (size := 2 * width.bytes) (by omega) room
        have at₂ :
          effectiveAddr (fst₂.frame.slots d) (e + width.bytes) = (fst₂.frame.slots d).toNat + e + width.bytes := by
          rw [effectiveAddr_of_fits (size := width.bytes) (by omega) (by omega)]; omega
        have cut : ∀ x, Memory.natBytes (x % 2 ^ width.bits) width.bytes = Memory.natBytes x width.bytes := fun x => by
          exact natBytes_mod width.bits width.valid x width.bytes
            (by rcases width.valid with hw | hw <;> simp [hw, Width.bytes])
        rw [before.inv.scopeWidth]
        refine
          ⟨_,
            Reaches.seqs_cons fP.reach
              (Reaches.seqs_cons fQ.reach
                (Reaches.seqs_cons (Reaches.bin fst₂ a₃.nextSlot .add (.slot a) (.imm o))
                  (Reaches.seqs_cons (Reaches.bin _ (a₃.nextSlot + 1) .add (.slot b) (.imm o'))
                    (Reaches.seqs_cons (ss := [_])
                      (Reaches.store (width := wAcc) (base := .slot d) (offset := e) (src :=
                        .slot a₃.nextSlot)
                        (by
                          simpa only [Flat.Operand.eval, Frame.set_slots, dt.1, dt.2,
                            ite_false] using at₁)
                        (by
                          simpa only [wAccBytes, Nat.add_zero] using
                            writable_within writable (start := 0) (len := width.bytes) (by omega)))
                      (Reaches.store (width := wAcc) (base := .slot d) (offset := e + width.bytes) (src :=
                        .slot (a₃.nextSlot + 1))
                        (by
                          simpa only [Flat.Operand.eval, Frame.set_slots, dt.1, dt.2,
                            ite_false] using at₂)
                        (by
                          simpa only [Memory.writeNat, writable_writeBytes, wAccBytes, Nat.add_assoc] using
                            writable_within writable (start := width.bytes) (len := width.bytes) (by omega))))))),
            _, encoded, fun n lt => by
            simp only [Frame.set_slots, show n ≠ a₃.nextSlot ∧ n ≠ a₃.nextSlot + 1 by omega,
              ite_false],
            rfl, by
            simp only [Frame.set_slots, Flat.Operand.eval, Flat.BinOp.eval, Memory.writeNat,
              wAccBytes, at₁, show b ≠ a₃.nextSlot by omega, ite_false, ite_true,
              show a₃.nextSlot ≠ a₃.nextSlot + 1 by omega, wordP, wordQ, BitVec.toNat_ofNat, cut,
              ← writeBytes_append, Memory.natBytes_length, Nat.add_assoc],
            rfl, rfl⟩
      | slot _
      | pair _
      | wide _ _ => simp only [hd, memDest, M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
    | _ => simp only [M.refuse_ok] at rest
  | _ => cases lq <;> simp only [M.refuse_ok] at rest

/-! ## Slices -/

/-- A move reaches the state with the moved word in its slot. -/
private theorem Reaches.mov_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} {dst : Nat}
    {src : Flat.Operand} {v : Word w} (h : src.eval st.frame = v) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst v } :=
  h ▸ Reaches.mov st dst src

/-- The pieces of a slice's code after its base address, and the slice it makes: the base slot,
the bounds' operands and numbers, and the array, its home, its length and where the slice of
the base starts in it. This is data. -/
public structure SliceArgs where
  /-- the slot of the base address -/
  base : Nat
  /-- the operands of the bounds -/
  lop : Flat.Operand
  hop : Flat.Operand
  /-- the bounds -/
  lo : Nat
  hi : Nat
  /-- the array the slice views, and its home -/
  array : Path
  home : PathHome
  /-- the array's length -/
  count : Nat
  /-- the element the base address is of -/
  start : Nat

/-- What the code of a slice's base address leaves: the base slot, allocated before `m`, holds
the address of the element the base starts from, in an array that has a home, and the bounds lie
inside the array. Proof-only evidence. -/
public structure SliceBase {width : Width} (run : Run width) (scope : Scope) (m : Alloc)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (a : SliceArgs) : Prop where
  /-- the base slot was allocated before -/
  below : a.base < m.nextSlot
  /-- the array has a home of an array type, which may be written when the slice is exclusive -/
  home :
    homeIn run scope a.array = some a.home ∧
      a.home.ty = .arr elem a.count ∧ (!ex || a.home.writable) = true
  /-- the base slot holds the address of the element the base starts from -/
  baseVal :
    fst.frame.slots a.base = BitVec.ofNat width.bits (a.home.addr + a.start * elem.size width)
  /-- the bounds are in order and inside the array -/
  inside : a.lo ≤ a.hi ∧ a.hi < 2 ^ width.bits ∧ a.start + a.hi ≤ a.count

/-- What the code of a slice needs after its base address: the destination may receive the
slice, the base is as `SliceBase` says, and the bounds' operands, whose slots were allocated
before, hold the bounds. Proof-only evidence. -/
public structure SliceTail {width : Width} (run : Run width) (scope : Scope) (m : Alloc) (st : State)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (dest : Dest) (a : SliceArgs) : Prop where
  /-- the destination may receive the slice -/
  ready : StoreReady run scope m st fst (.slice ex elem) dest
  /-- the base slot holds the base address -/
  base : SliceBase run scope m fst ex elem a
  /-- the bounds' slots, if any, were allocated before -/
  below : ∀ k, (a.lop = .slot k ∨ a.hop = .slot k) → k < m.nextSlot
  /-- the bounds' operands hold the bounds -/
  bounds :
    a.lop.eval fst.frame = BitVec.ofNat width.bits a.lo ∧
      a.hop.eval fst.frame = BitVec.ofNat width.bits a.hi

/-- The code after a slice's base address stores the slice from the lower bound to the upper
one at the destination: the address of its first element by `indexAddr`, its length, the two in
fresh slots, and their copy. -/
public theorem SliceTail.stored {width : Width} {run : Run width} {scope : Scope} {m m₅ after : Alloc}
    {st : State} {fst : Flat.State width.bits} {ex : Bool} {elem : Ty} {dest : Dest} {a : SliceArgs}
    {ac c3 : Flat.Stmt} {ptr : Nat} (tail : SliceTail run scope m st fst ex elem dest a)
    (acOk : indexAddr (.slot a.base) a.lop (elem.size width) m = .ok ((ac, ptr), m₅))
    (c3Ok :
      copy width (.slice false elem) (.pair (m₅.nextSlot + 1)) dest
          { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 } =
        .ok (c3, after)) :
    ∃ fst',
      Reaches run.flat
          (seqs
            [ac, .bin m₅.nextSlot .sub a.hop a.lop, .mov (m₅.nextSlot + 1) (.slot ptr),
              .mov (m₅.nextSlot + 1 + 1) (.slot m₅.nextSlot), c3])
          fst fst' ∧
        Stored (homeIn run scope) m (.slice ex elem) (.slice a.array (a.start + a.lo) (a.hi - a.lo))
          fst fst' dest := by
  obtain ⟨ready, ⟨baseBelow, ⟨hh, hty, hw⟩, baseVal, ⟨le, lt, inside⟩⟩, below, ⟨lv, hv⟩⟩ := tail
  have bits := width.valid
  obtain ⟨ge, ptrLt, fst₅, reach₅, fresh₅, ptrVal⟩ :=
    indexAddr_reaches (ctx := run.flat) fst acOk
      (fun k hk =>
        hk.elim
          (fun h => by
            cases h; exact baseBelow)
          (fun h => below k (.inl h)))
  let L := m₅.nextSlot
  have lenVal :
    Flat.BinOp.eval .sub (a.hop.eval fst₅.frame) (a.lop.eval fst₅.frame) =
      BitVec.ofNat width.bits (a.hi - a.lo) := by
    rw [(fresh₅.operand fun k h => below k (.inl h)).trans lv,
      (fresh₅.operand fun k h => below k (.inr h)).trans hv]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) le
  have ptrEq :
    fst₅.frame.slots ptr =
      BitVec.ofNat width.bits (a.home.addr + (a.start + a.lo) * elem.size width) := by
    rw [ptrVal, Operand.eval_slot, baseVal, lv, Nat.add_mul];
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  let f₈ : Flat.State width.bits :=
    { fst₅ with
      frame :=
        (((fst₅.frame.set L (BitVec.ofNat width.bits (a.hi - a.lo))).set (L + 1)
              (BitVec.ofNat width.bits (a.home.addr + (a.start + a.lo) * elem.size width))).set
          (L + 1 + 1) (BitVec.ofNat width.bits (a.hi - a.lo))) }
  obtain ⟨fst', reach, stored⟩ :=
    copy_stored_flat (ctx := run.flat) (alloc := m) (fst := f₈) (ty := .slice ex elem) (mid :=
      { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 }) (v :=
      .slice a.array (a.start + a.lo) (a.hi - a.lo)) (src := .pair (L + 1))
      { grows := by
          simp only; omega
        holds :=
          ⟨a.home, a.count, hh, hty, by omega, hw, by omega, by simp [f₈, Frame.set_slots], by
            simp [f₈, Frame.set_slots]⟩
        srcBelow := by simp [srcSlots, L]
        destBelow := fun n hn => by
          have := ready.dest.reads n hn; simp only; omega
        fits := ready.dest.fits
        room := fun _ _ h _ => by
          have := ready.dest.fits; subst h; simp [destFits] at this
        pairApart :=
          ⟨fun f g hf hg => by
            cases hf; subst hg; have := (ready.dest.below (g + 1) (by simp [destSlots])).1; omega,
           (fun _ _ _ h _ => nomatch h),
           (fun _ _ _ h _ => nomatch h)⟩
        memApart := fun _ _ _ _ h => nomatch h } (by cases dest <;> exact c3Ok) (by simp)
  exact
    ⟨fst',
      Reaches.seqs_cons reach₅
        (Reaches.seqs_cons (Reaches.bin_to lenVal)
          (Reaches.seqs_cons
            (Reaches.mov_to (by simp [Frame.set_slots, show ptr ≠ L by omega, L, ptrEq]))
            (Reaches.seqs_cons (Reaches.mov_to (by simp [Frame.set_slots])) reach))),
      Stored.prefix
        (fresh₅.trans
          ((OnlyFresh.set (by omega) _).trans
            ((OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _))))
        ready.dest.reads stored⟩

/-- A slice of an array or slice place puts the address of its first element and its length in
the destination: the address of the array's or the slice's first element, then
`SliceTail.stored`. -/
public theorem slice_sim (width : Width) (exclusive : Bool) (p : Core.Place) (lo hi : Atom) :
    ExpSim width (.slice exclusive p lo hi) := by
  intro run low chk st fst out before eval
  obtain ⟨r, m₁, rOk, ⟨c1, lop⟩, m₂, loOk, ⟨c2, hop⟩, m₃, hiOk, rest⟩ := by
    simpa only [lowerExp_slice, lowerSlice, M.bind_ok] using before.lowered
  obtain ⟨_, -, _, -, t, typedP, checks⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using before.typed
  have bits := width.valid
  simp only [Exp.eval] at eval; split at eval; case h_2 => simp only [reduceCtorEq] at eval
  rename_i path l h hres hl hh; rw [before.inv.runOk.coreWidth] at hl hh
  have g₁ := grows_resolvePlace _ _ _ _ _ rOk; have g₂ := grows_atomOperand _ _ _ _ _ loOk;
  have g₃ := grows_atomOperand _ _ _ _ _ hiOk
  have inv₀ := before.inv.tick
  obtain ⟨rfl, ⟨fst₁, found⟩, writable⟩ := before.placeFound rOk typedP hres
  have inv₁ := (found.fresh.inv inv₀).realloc (inv₀.allocated.grow g₁)
  obtain ⟨fst₂, reachL, freshL, lv⟩ := atomOperand_usize inv₁ loOk hl
  have inv₂ := (freshL.inv inv₁).realloc (inv₀.allocated.grow (g₁.trans g₂))
  obtain ⟨fst₃, reachH, freshH, hv⟩ := atomOperand_usize inv₂ hiOk hh
  have hLt : h < 2 ^ width.bits := by
    simpa only [Scalar.size, bits] using inv₀.atom_lt (Atom.evalScalar_eval hh)
  have lBelow : ∀ k, lop = .slot k → k < m₂.nextSlot := by
    rintro k rfl; exact atomOperand_below inv₁ loOk
  have below₃ : ∀ k, (lop = .slot k ∨ hop = .slot k) → k < m₃.nextSlot := by
    rintro k (hk | rfl)
    · exact Nat.lt_of_lt_of_le (lBelow k hk) g₃.slots
    · exact atomOperand_below inv₂ hiOk
  have g₁₃ := (g₁.trans g₂).trans g₃
  have fresh₃ := found.fresh.trans ((freshL.mono g₁.slots).trans (freshH.mono (g₁.trans g₂).slots))
  have tail :
    ∀ {elem : Ty} {baseCode ac c3 : Flat.Stmt} {baseSlot ptr : Nat} {m₄ m₅ : Alloc}
      {fst₄ : Flat.State width.bits} {array : Path} {home : PathHome} {count start : Nat},
      indexAddr (.slot baseSlot) lop (elem.size low.scope.width) m₄ = .ok ((ac, ptr), m₅) →
        copy low.scope.width (.slice false elem) (.pair (m₅.nextSlot + 1)) low.dest
            { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 } =
          .ok (c3, low.after) →
        seqs
            [.tick 1, r.code, c1, c2, baseCode, ac, .bin m₅.nextSlot .sub hop lop,
              .mov (m₅.nextSlot + 1) (.slot ptr), .mov (m₅.nextSlot + 1 + 1) (.slot m₅.nextSlot),
              c3] =
          low.code →
        Reaches run.flat baseCode fst₃ fst₄ →
        OnlyFresh m₃ fst₃ fst₄ →
        Alloc.Grows m₃ m₄ →
        chk.ty = some (.slice exclusive elem) →
        out = .value (.slice array (start + l) (h - l)) st.tick →
        SliceBase run low.scope m₄ fst₄ exclusive elem
          ⟨baseSlot, lop, hop, l, h, array, home, count, start⟩ →
        ∃ fuel,
          Finish run low.scope low.before chk.ty low.dest fst out
            (Flat.exec run.flat fuel low.code fst) := by
    intro elem baseCode ac c3 baseSlot ptr m₄ m₅ fst₄ array home count start acOk c3Ok lowCode
      reach₄ fresh₄ g₄ chkTy outEq base
    subst outEq; rw [before.inv.scopeWidth] at acOk c3Ok
    have gI := grows_indexAddr (.slot baseSlot) lop (Ty.size width elem) _ _ _ acOk
    rw [← lowCode]
    refine
      before.stores chkTy (fresh₃.trans (fresh₄.mono g₁₃.slots))
        ⟨g₁₃.trans g₄,
          gI.trans ((Alloc.Grows.bump m₅ (1 + 1 + 1)).trans (grows_copy _ _ _ _ _ _ _ c3Ok))⟩
        (by simp) fun ready => ?_
    obtain ⟨fst', reachT, stored⟩ :=
      SliceTail.stored (a := ⟨baseSlot, lop, hop, l, h, array, home, count, start⟩)
        { ready, base, below := fun k hk => Nat.lt_of_lt_of_le (below₃ k hk) g₄.slots
          bounds :=
            ⟨(fresh₄.operand fun k hk => below₃ k (.inl hk)).trans
                ((freshH.operand lBelow).trans lv),
              (fresh₄.operand fun k hk => below₃ k (.inr hk)).trans hv⟩ }
        acOk c3Ok
    exact
      ⟨fst',
        Reaches.seqs_cons found.reach
          (Reaches.seqs_cons reachL (Reaches.seqs_cons reachH (Reaches.seqs_cons reach₄ reachT))),
        stored⟩
  cases hv' : st.get path with
  | none => simp only [hv', reduceCtorEq] at eval
  | some v =>
    obtain ⟨c, cty, holds, pairLoc⟩ := found.at_.holds before.inv hv'
    rcases r with ⟨code, loc, ty⟩; rcases c with ⟨cty', place, cw⟩
    simp only at rest checks cty pairLoc holds; subst cty
    cases cty' with
    | arr elem n =>
      cases loc with
      | mem a
        o =>
        obtain ⟨⟨ac, ptr⟩, m₅, acOk, c3, _, c3Ok, lowCode, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, and_assoc, exists_and_left,
            exists_eq_left, exists_eq_left'] using rest
        obtain ⟨wr, checks⟩ := expectWritableIf_ok checks; obtain ⟨elems, rfl, len⟩ := holds.arr
        simp only [hv'] at eval;
        split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
        obtain ⟨home, hh, homeTy, -, word, -⟩ := found.at_;
        have aBelow : a < m₁.nextSlot :=
          (found.below a (by simp only [locSlots, List.mem_singleton])).1
        exact
          tail (start := 0) acOk c3Ok lowCode
            (Reaches.bin_to (v := BitVec.ofNat width.bits home.addr)
              (by
                simp only [Flat.BinOp.eval, Flat.Operand.eval,
                  freshH.slots a
                      (by
                        have := g₂.slots; omega),
                  freshL.slots a aBelow, word]))
            (OnlyFresh.set (Nat.le_refl _) _) (Alloc.Grows.bump _ 1)
            (by simpa only [pure, Except.pure, Except.ok.injEq] using checks.symm)
            (by simp only [← eval, Nat.zero_add])
            ⟨by
              simp only; omega,
              ⟨hh, homeTy, by
                cases exclusive <;>
                  simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or];
                exact (writable (wr rfl)).home hh⟩,
              by simp only [Frame.set_slots, ↓reduceIte, Nat.zero_mul, Nat.add_zero], by
              simp only; omega⟩
      | _ => simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
    | slice ex elem =>
      cases loc with
      | pair
        f =>
        obtain ⟨⟨ac, ptr⟩, m₅, acOk, c3, _, c3Ok, lowCode, rfl⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, and_assoc, exists_and_left,
            exists_eq_left, exists_eq_left'] using rest
        obtain ⟨g, array, start, len, rfl, rfl, home, count, hh, homeTy, inside, hw, -, slotF, -⟩ :=
          holds.slice
        obtain rfl : f = g := Loc.pair.inj (pairLoc g rfl)
        simp only [hv'] at eval;
        split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
        obtain ⟨-, c, hc, cplace, -⟩ := found.at_;
        simp only [cellPlaceOf, Option.some.injEq] at cplace
        have fBelow : f < low.before.nextSlot :=
          (before.inv.allocated.slots f
              (List.mem_flatMap.2
                ⟨c, List.mem_of_getElem? (cellAt_index hc).2, by
                  simp only [Cell.slots, ← cplace, List.mem_cons, true_or]⟩)).1
        obtain ⟨hok, chkTy⟩ :=
          ite_throw_ok
            (by
              dsimp only at checks; exact checks)
        exact
          tail acOk c3Ok lowCode (Reaches.skip fst₃) (OnlyFresh.refl _ _) (Alloc.Grows.refl _) chkTy
            eval.symm
            ⟨Nat.lt_of_lt_of_le fBelow g₁₃.slots,
              ⟨hh, homeTy, by
                cases exclusive <;> cases ex <;>
                  first
                  | rfl
                  | exact hw
                  | exact absurd rfl hok⟩,
              by
              rw [fresh₃.slots f fBelow]; exact slotF, by
              simp only; omega⟩
      | _ => simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
    | _ => simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest

end Millipede.Lower.Sim
