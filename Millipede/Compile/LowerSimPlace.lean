module

public import Millipede.Compile.LowerSimBuild
public import Millipede.Core.SemSteps
import Millipede.Meta.ProofTactics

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

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Whole cells -/

/-- The cell of a variable in scope is at its level. -/
theorem Inv.varCellAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {idx : Nat}
    {var : Var} (h : scope.vars[idx]? = some var) :
    idx < st.cells.length ∧
      cellAt (cellsOf run scope) (st.cells.length - 1 - idx) = some (varCell run.dataAddr var) := by
  have cell := cellsOf_var (run := run) h
  have lt : idx < (cellsOf run scope).length := (List.getElem?_eq_some_iff.1 cell).1
  have len := inv.cells.1
  refine ⟨by omega, ?_⟩
  rw [cellAt, len]
  simp only [show (cellsOf run scope).length - 1 - idx < (cellsOf run scope).length by omega,
    ↓reduceIte, show (cellsOf run scope).length - 1 - ((cellsOf run scope).length - 1 - idx) = idx
      by omega, cell]

/-- A whole cell holds the value at its path. -/
theorem Inv.rootHolds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {root : Nat}
    {c : Cell} (h : cellAt (cellsOf run scope) root = some c) {v : Val}
    (get : st.get ⟨root, []⟩ = some v) : Holds width (homeIn run scope) fst c v := by
  obtain ⟨lt, idx⟩ := cellAt_index h
  have len := inv.cells.1
  rw [← len] at idx
  have hv : st.cells[st.cells.length - 1 - root]? = some v := by
    simp only [State.get, State.cellAt_index (show root < st.cells.length by omega)] at get
    cases e : st.cells[st.cells.length - 1 - root]? <;> simp_all [Val.get]
  exact inv.cells.2 _ _ _ idx hv

/-! ## Where a resolved place is -/

/-- The slots a location uses. -/
def locSlots : Loc → List Nat
  | .none => []
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | .mem a _ => [a]

/-- The place of a cell that a location names, for a location that is a whole cell. -/
def cellPlaceOf : Loc → Option Place
  | .none => some .none
  | .slot n => some (.slot n)
  | .pair n => some (.pair n)
  | .mem _ _ => none

/-- Where the place at a path, of type `ty`, lives in `fst` when `resolvePlace` gave the
location: a whole cell kept in slots or nowhere, or bytes in memory at the path's home, whose
address is the slot's word plus the offset, without wrapping when the place has bytes. The slot
of an address is a temporary or a reference's. This is proof-only evidence. -/
def LocAt {width : Width} (run : Run width) (scope : Scope) (fst : Flat.State width.bits)
    (ty : Ty) (path : Path) : Loc → Prop
  | .mem a o => ∃ home, homeIn run scope path = some home ∧ home.ty = ty ∧
      (0 < ty.size width → (fst.frame.slots a).toNat + o = home.addr) ∧
      fst.frame.slots a + BitVec.ofNat width.bits o = BitVec.ofNat width.bits home.addr ∧
      ∀ c ∈ cellsOf run scope, a ∈ c.slots → c.isRef = true
  | loc => path.sel = [] ∧ ∃ c, cellAt (cellsOf run scope) path.root = some c ∧
      cellPlaceOf loc = some c.place ∧ c.ty = ty

/-- The cell at a path's root may be written. -/
def RootWritable {width : Width} (run : Run width) (scope : Scope) (path : Path) : Prop :=
  ∃ c, cellAt (cellsOf run scope) path.root = some c ∧ c.writable = true

/-- What the code that resolves a place leaves, from `fst` to `fst'`: it changes only
temporaries, and the place lives where the location says, in slots allocated before `mid`.
Proof-only evidence. -/
structure PlaceFound {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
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
theorem Allocated.temp {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    (h : Allocated run scope alloc) {t : Nat} (ge : alloc.nextSlot ≤ t) :
    (∀ c ∈ cellsOf run scope, t ∉ c.slots) ∧ t ∉ hiddenSlots scope :=
  ⟨fun c hc ht => by
    have := (h.slots t (List.mem_flatMap.2 ⟨c, hc, ht⟩)).1; omega,
   fun ht => by have := h.hidden t ht; omega⟩

/-- A path's home is in its root cell, which may be written as the home says. -/
theorem homeIn_root {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ c, cellAt (cellsOf run scope) path.root = some c ∧ c.writable = home.writable := by
  unfold homeIn pathHome at h
  split at h
  · next hcell => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, hcell, rfl⟩
  · simp at h

/-- The word of a reference is its target's home's address. -/
theorem refAddr_some {homeOf : Path → Option PathHome} {exclusive : Bool} {target : Ty}
    {path : Path} {w : Nat} (h : refAddr homeOf exclusive target path = some w) :
    ∃ home, homeOf path = some home ∧ home.ty = target ∧ (!exclusive || home.writable) = true ∧
      w = home.addr := by
  unfold refAddr at h
  split at h
  · next home hh => split at h <;> simp_all
  · simp at h

/-- The place a reference's word names lives in memory at that word, read from a slot. -/
theorem Inv.derefAt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {home : PathHome} {path : Path} (h : homeIn run scope path = some home) {k : Nat}
    (slot : fst.frame.slots k = BitVec.ofNat width.bits home.addr)
    (refSlot : ∀ c ∈ cellsOf run scope, k ∈ c.slots → c.isRef = true) :
    LocAt run scope fst home.ty path (.mem k 0) :=
  ⟨home, h, rfl, fun pos => by
    have := (inv.pathValue h).1
    rw [slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_zero],
    by rw [slot]; simp, refSlot⟩

/-- A path's home is readable. -/
theorem Inv.homeReadable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    fst.mem.readable home.addr (home.ty.size width) = true := by
  obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within inv h
  obtain ⟨-, readable, -⟩ := inv.spans _ (List.mem_of_getElem? cell) _ rfl
  simpa [Nat.add_sub_cancel' lo] using readable_within readable
    (start := home.addr - base) (len := home.ty.size width) (by simp only; omega)

/-- A slot of a cell that holds a reference is no other cell's, so no code writes it. -/
theorem Inv.refSlot {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {root n : Nat}
    {c : Cell} (h : cellAt (cellsOf run scope) root = some c) (inC : n ∈ c.slots)
    (isRef : c.isRef = true) : ∀ d ∈ cellsOf run scope, n ∈ d.slots → d.isRef = true := by
  intro d hd inD
  obtain ⟨-, hi⟩ := cellAt_index h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  by_cases same : (cellsOf run scope).length - 1 - root = j
  · rw [same, hj] at hi; cases hi; exact isRef
  · exact absurd inD (slots_apart inv.slots same hi hj inC)

/-- `indexAddr` puts into a fresh slot the base plus the index times the element size, and
changes only temporaries. -/
theorem indexAddr_reaches {w : Nat} {ctx : Flat.Ctx w} {base index : Flat.Operand} {es : Nat}
    {alloc after : Alloc} {code : Flat.Stmt} {t : Nat} (fst : Flat.State w)
    (lowered : indexAddr base index es alloc = .ok ((code, t), after))
    (reads : ∀ k, (base = .slot k ∨ index = .slot k) → k < alloc.nextSlot) :
    alloc.nextSlot ≤ t ∧ t < after.nextSlot ∧ ∃ fst', Reaches ctx code fst fst' ∧
      OnlyFresh alloc fst fst' ∧
      fst'.frame.slots t = base.eval fst.frame + index.eval fst.frame * BitVec.ofNat w es := by
  simp only [indexAddr, M.bind_ok, freshSlot_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rest⟩ := lowered
  split at rest
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest
    subst es
    exact ⟨Nat.le_refl _, by simp, _, Reaches.bin fst _ _ _ _, OnlyFresh.set (Nat.le_refl _) _,
      by simp [Flat.BinOp.eval]⟩
  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨u, a₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := rest
    have keep : ∀ op : Flat.Operand, (∀ k, op = .slot k → k < alloc.nextSlot) → ∀ v,
        op.eval (fst.frame.set (alloc.nextSlot + 1) v) = op.eval fst.frame := by
      intro op h v; cases op <;> simp [Flat.Operand.eval]
      rename_i k; have := h k rfl; omega
    refine ⟨Nat.le_refl _, by simp only; omega, _, Reaches.seqs_cons (Reaches.bin fst _ _ _ _)
      (Reaches.bin _ _ _ _ _), (OnlyFresh.set (by simp) _).trans (OnlyFresh.set (Nat.le_refl _) _),
      ?_⟩
    simp [Flat.BinOp.eval, keep base (fun k h => reads k (.inl h))]

/-- The number of a base plus an index times an element size. -/
theorem toNat_index {w : Nat} (x : BitVec w) (i es : Nat) :
    (x + BitVec.ofNat w i * BitVec.ofNat w es).toNat = (x.toNat + i * es) % 2 ^ w := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod,
    Nat.add_mod_mod]

section found

variable {width : Width} {run : Run width} {scope : Scope} {ctx : Check.Ctx} {alloc : Alloc}
  {st : State} {fst : Flat.State width.bits}

/-- How a place was lowered, typed and resolved. This is proof-only evidence. -/
structure Resolves (scope : Scope) (ctx : Check.Ctx) (st : State) (alloc : Alloc) (p : Core.Place)
    (r : Resolved) (mid : Alloc) (t : Ty) (path : Path) : Prop where
  /-- `resolvePlace` gave `r` -/
  lowered : resolvePlace scope p alloc = .ok (r, mid)
  /-- the checker gave the place the type `t` -/
  typed : Check.placeTy ctx p = .ok t
  /-- Core resolved the place to `path` -/
  resolved : p.resolve scope.width st = some path

/-- What `resolvePlace_found` gives: the type, where the code leaves the place, and that a place
the checker lets the code write is in a cell that may be written. This is proof-only evidence. -/
structure Found (run : Run width) (scope : Scope) (ctx : Check.Ctx) (alloc mid : Alloc)
    (fst : Flat.State width.bits) (p : Core.Place) (r : Resolved) (t : Ty) (path : Path) :
    Prop where
  /-- the resolved type is the checker's -/
  ty : r.ty = t
  /-- the code leaves the place where the location says -/
  found : ∃ fst', PlaceFound run scope alloc mid r fst fst' path
  /-- a place that may be written is in a cell that may be written -/
  writable : Check.placeWritable ctx p = .ok true → RootWritable run scope path

/-- A variable resolves to its cell: in slots or nowhere, in place, or in memory at the address
of its bytes, which `frameAddr` puts in a fresh slot. -/
theorem found_var (inv : Inv run scope alloc st fst) (agrees : Agrees scope ctx) {idx : Nat}
    {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.var idx) r mid t path) :
    Found run scope ctx alloc mid fst (.var idx) r t path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  cases hv : scope.vars[idx]? with
  | none => simp [resolvePlace, hv] at lowered
  | some var =>
  obtain ⟨cv, hc, rfl⟩ : ∃ cv, ctx.vars[idx]? = some cv ∧ cv.ty = t := by
    simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
    split at typed <;> simp_all [bind, Except.bind, pure, Except.pure]
  have tyEq : cv.ty = var.ty := by
    simpa [hc, hv] using congrArg (·[idx]?) agrees.vars
  have wEq : (cv.binder == .local) = var.writable := by
    simpa [hc, hv] using congrArg (·[idx]?) agrees.writable
  obtain ⟨lt, cell⟩ := inv.varCellAt hv
  simp only [Core.Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved
  subst resolved
  have cellW : (varCell run.dataAddr var).writable = var.writable := by
    unfold varCell; split <;> (try split) <;> rfl
  refine ⟨?_, ?_, fun w => ⟨_, cell, ?_⟩⟩
  rotate_right
  · simp only [Check.placeWritable, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at w
    rw [cellW, ← wEq, w]
  all_goals
    have slotsBelow : ∀ n ∈ (varCell run.dataAddr var).slots, n < alloc.nextSlot ∧
        n ∉ hiddenSlots scope := fun n hn =>
      inv.allocated.slots n (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? (cellsOf_var hv), hn⟩)
    simp only [resolvePlace, hv] at lowered
    cases home : var.home with
    | none =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [home] using lowered)
      first
      | exact tyEq.symm
      | exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
          ⟨rfl, _, cell, by simp [varCell, home, cellPlaceOf], by simp [varCell, home]⟩,
          by simp [locSlots]⟩
    | slot n =>
      simp only [home] at lowered
      cases hty : var.ty <;> simp only [hty] at lowered <;> obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
      all_goals first
        | exact (tyEq.trans hty).symm
        | exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
            ⟨rfl, _, cell, by simp [varCell, home, hty, cellPlaceOf],
              by simp [varCell, home, hty]⟩,
            fun m hm => slotsBelow m (by simpa [varCell, home, hty, Cell.slots, locSlots] using hm)⟩
    | frame off =>
      simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok] at lowered
      obtain ⟨t', a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
      first
      | exact tyEq.symm
      | have vc : varCell run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ := by
          simp [varCell, home]
        have homeAt : homeIn run scope ⟨st.cells.length - 1 - idx, []⟩ =
            some ⟨run.dataAddr + off, var.ty, var.writable⟩ := by
          simp [homeIn, pathHome, cell, vc, selAddr]
        obtain ⟨fits, -⟩ := inv.spans _ (List.mem_of_getElem? (cellsOf_var hv)) _
          (by rw [vc]; rfl)
        have temp := inv.allocated.temp (Nat.le_refl alloc.nextSlot)
        refine ⟨_, Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
          ⟨_, homeAt, rfl, fun pos => ?_, by simp [inv.dataAddr],
            fun c hc ht => absurd ht (temp.1 c hc)⟩, fun m hm => ?_⟩
        · simp only [Frame.set_slots, ↓reduceIte, inv.dataAddr, BitVec.toNat_ofNat]
          simp only at fits pos; rw [Nat.mod_eq_of_lt (by omega), Nat.add_zero]
        · simp only [locSlots, List.mem_singleton] at hm; subst hm
          exact ⟨by simp, temp.2⟩

/-- The induction hypothesis of `resolvePlace_found` for a place's base. -/
abbrev BaseFound (run : Run width) (scope : Scope) (ctx : Check.Ctx) (st : State) (alloc : Alloc)
    (fst : Flat.State width.bits) (base : Core.Place) : Prop :=
  ∀ {r : Resolved} {mid : Alloc} {t : Ty} {path : Path},
    Resolves scope ctx st alloc base r mid t path → Found run scope ctx alloc mid fst base r t path

/-- A field resolves to its offset past its structure's address. -/
theorem found_field (inv : Inv run scope alloc st fst) {base : Core.Place} {k : Nat}
    {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.field base k) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.field base k) r t path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  simp only [resolvePlace, M.bind_ok] at lowered
  obtain ⟨r₁, a₁, baseOk, rest⟩ := lowered
  simp only [Core.Place.resolve] at resolved
  cases hb : base.resolve scope.width st with
  | none => simp [hb] at resolved
  | some bp =>
  simp only [hb, Option.some.injEq] at resolved
  subst resolved
  simp only [Check.placeTy, Check.placeWritable.placeTy, bind, Except.bind] at typed
  cases tb : Check.placeWritable.placeTy ctx base with
  | error => simp [tb] at typed
  | ok t₁ =>
  simp only [tb] at typed
  obtain ⟨tyB, ⟨fst₁, fb⟩, wb⟩ := ih ⟨baseOk, tb, hb⟩
  have at₁ := fb.at_
  rcases r₁ with ⟨code₁, loc₁, ty₁⟩
  simp only at rest tyB at₁
  subst tyB
  cases ty₁ <;> cases loc₁ <;> simp only [M.refuse_ok] at rest
  rename_i fields n a o
  cases hget : fields.get? k <;> cases hoff : (fields.fieldOffsets scope.width)[k]? <;>
    simp only [hget, hoff, M.refuse_ok] at rest
  rename_i fty off
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
  simp only [hget, pure, Except.pure, Except.ok.injEq] at typed
  subst typed
  obtain ⟨home, hh, homeTy, addr, word, refs⟩ := at₁
  rw [inv.scopeWidth] at hoff
  have sel : selAddr width home.ty home.addr [k] = some (home.addr + off, fty) := by
    simp [homeTy, selAddr, hget, hoff]
  have within := selAddr_within width _ _ _ _ _ sel
  refine ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, ⟨⟨home.addr + off, fty, home.writable⟩,
    by simp [homeIn_snoc hh, sel], rfl,
    fun pos => ?_, ?_, refs⟩, by simpa [locSlots] using fb.below⟩, fun w => ?_⟩
  · simp only at within pos
    rw [← homeTy] at addr
    rw [← Nat.add_assoc, addr (by omega)]
  · rw [BitVec.ofNat_add home.addr off, ← word, BitVec.ofNat_add]; ac_rfl
  · exact wb (by simpa [Check.placeWritable] using w)

/-- The target of a reference's word is a home of the reference's target type, in a cell that
may be written when the reference is exclusive. -/
theorem refTarget {width : Width} {run : Run width} {scope : Scope} {ex : Bool} {target : Ty}
    {p : Path} {w : Nat} (h : refAddr (homeIn run scope) ex target p = some w) :
    ∃ home, homeIn run scope p = some home ∧ home.ty = target ∧
      (ex = true → RootWritable run scope p) ∧ w = home.addr := by
  obtain ⟨home, hh, hty, hw, rfl⟩ := refAddr_some h
  obtain ⟨c, hc, cw⟩ := homeIn_root hh
  exact ⟨home, hh, hty, fun e => ⟨c, hc, by simp_all⟩, rfl⟩

/-- A dereference resolves to the address its reference holds: the reference's slot, or a
fresh slot loaded from the reference's bytes. -/
theorem found_deref (inv : Inv run scope alloc st fst) {base : Core.Place}
    {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.deref base) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.deref base) r t path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  have bits := inv.runOk.bits
  simp only [resolvePlace, M.bind_ok] at lowered
  obtain ⟨r₁, a₁, baseOk, rest⟩ := lowered
  simp only [Core.Place.resolve] at resolved
  cases hb : base.resolve scope.width st with
  | none => simp [hb] at resolved
  | some bp =>
  cases hv : st.get bp with
  | none => simp [hb, hv] at resolved
  | some v =>
  cases v <;> simp only [hb, hv, reduceCtorEq, Option.some.injEq] at resolved
  subst resolved
  rename_i target'
  simp only [Check.placeTy, Check.placeWritable.placeTy, bind, Except.bind] at typed
  cases tb : Check.placeWritable.placeTy ctx base with
  | error => simp [tb] at typed
  | ok t₁ =>
  simp only [tb] at typed
  obtain ⟨tyB, ⟨fst₁, fb⟩, -⟩ := ih ⟨baseOk, tb, hb⟩
  have at₁ := fb.at_
  have inv₁ := fb.fresh.inv inv
  rcases r₁ with ⟨code₁, loc₁, ty₁⟩
  simp only at rest at₁ tyB
  subst tyB
  cases ty₁ <;> cases loc₁ <;> simp only [M.refuse_ok] at rest
  case ref.slot ex target n =>
    -- the reference lives in a slot
    simp only [pure, Except.pure, Except.ok.injEq] at typed
    subst typed
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
    obtain ⟨sel, c, hc, cplace, cty⟩ := at₁
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    have holds := inv.rootHolds hc (by rw [← hv]; cases bp; simp_all)
    simp only [Holds, ← cplace, cty, wordOf] at holds
    obtain ⟨-, w, hw, slot⟩ := holds
    obtain ⟨home, hh, rfl, wr, rfl⟩ := refTarget hw
    have inN : n ∈ c.slots := by simp [Cell.slots, ← cplace]
    refine ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, inv₁.derefAt hh ?_ (inv.refSlot hc inN
      (by simp [Cell.isRef, cty])), by simpa [locSlots] using fb.below⟩,
      fun w => wr (by simpa [Check.placeWritable, Check.placeTy, tb, bind, Except.bind, pure,
        Except.pure] using w)⟩
    rw [fb.fresh.slots n (inv.allocated.slots n (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc).2, inN⟩)).1, slot]
  case ref.mem ex target a o =>
    -- the reference lives in memory, and its word is loaded into a fresh slot
    simp only [pure, Except.pure, Except.ok.injEq] at typed
    subst typed
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨t', a₂, ⟨rfl, rfl⟩, rfl, rfl⟩ := rest
    obtain ⟨home₁, hh₁, homeTy, addr, -, -⟩ := at₁
    obtain ⟨fits, v₁, get, bytes, enc, read⟩ := inv₁.pathValue hh₁
    rw [hv, Option.some.injEq] at get
    subst get
    simp only [homeTy] at enc fits
    simp only [Ty.encodeIn, Option.map_eq_some_iff] at enc
    obtain ⟨w, hw, rfl⟩ := enc
    obtain ⟨home, hh, rfl, wr, rfl⟩ := refTarget hw
    have size8 : Ty.size width (.ref ex home.ty) = 8 := by
      simp [Ty.size, Ty.shape, Width.bytes, bits]
    rw [size8] at fits addr
    have at_ : effectiveAddr (fst₁.frame.slots a) o = home₁.addr := by
      rw [effectiveAddr_of_fits (size := 8) (by omega) (by rw [addr (by omega)]; omega),
        addr (by omega)]
    have readable := inv₁.homeReadable hh₁
    rw [homeTy, size8] at readable
    have grows := (grows_resolvePlace _ _ _ _ _ baseOk).slots
    have temp := inv.allocated.temp grows
    refine ⟨rfl, ⟨_, fb.reach.seq (Reaches.load (dst := a₁.nextSlot) (width := .w8) at_
      readable), fb.fresh.trans (OnlyFresh.set grows _),
      ((OnlyFresh.set (alloc := alloc) grows _).inv inv₁).derefAt hh ?_
        (fun c hc ht => absurd ht (temp.1 c hc)), fun m hm => ?_⟩,
      fun w => wr (by simpa [Check.placeWritable, Check.placeTy, tb, bind, Except.bind, pure,
        Except.pure] using w)⟩
    · simp only [Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat]
      rw [Memory.natBytes_length] at read
      rw [show Flat.Width.w8.bytes = width.bytes by simp [Flat.Width.bytes, Width.bytes, bits],
        read, Layout.bytesToNat_natBytes]
      apply BitVec.eq_of_toNat_eq
      simp [bits, Width.bytes]
    · simp only [locSlots, List.mem_singleton] at hm; subst hm
      exact ⟨by simp, temp.2⟩

/-- An index resolves to the element's address, computed from the address of the array, or the
address of a slice's first element, by `indexAddr`. -/
theorem found_index (inv : Inv run scope alloc st fst) {base : Core.Place} {i : Atom}
    {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.index base i) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.index base i) r t path := by
  obtain ⟨lowered, typed, resolved⟩ := h
  have bits := inv.runOk.bits
  have sw := inv.scopeWidth
  simp only [resolvePlace, M.bind_ok] at lowered
  obtain ⟨r₁, a₁, baseOk, ⟨icode, iop⟩, a₂, idxOk, rest⟩ := lowered
  simp only [Core.Place.resolve] at resolved
  cases hb : base.resolve scope.width st with
  | none => simp [hb] at resolved
  | some bp =>
  cases hi : i.evalScalar scope.width st.cells .usize with
  | none => simp [hb, hi] at resolved
  | some iv =>
  simp only [hb, hi] at resolved
  simp only [Check.placeTy, Check.placeWritable.placeTy, bind, Except.bind] at typed
  cases e : Check.expectAtom ctx i .usize "an index" with
  | error => simp [e] at typed
  | ok =>
  simp only [e] at typed
  cases tb : Check.placeWritable.placeTy ctx base with
  | error => simp [tb] at typed
  | ok t₁ =>
  simp only [tb] at typed
  obtain ⟨tyB, ⟨fst₁, fb⟩, wb⟩ := ih ⟨baseOk, tb, hb⟩
  have g₁ := grows_resolvePlace _ _ _ _ _ baseOk
  have g₂ := grows_atomOperand _ _ _ _ _ idxOk
  rw [sw] at hi
  have inv₁ := (fb.fresh.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fuel, fst₂, exec₂, fresh₂, iopv⟩ := atomOperand_word inv₁ idxOk (Atom.evalScalar_eval hi)
  have iopBelow : ∀ k, iop = .slot k → k < a₂.nextSlot := fun k hk => by
    subst hk; exact atomOperand_below inv₁ idxOk
  have fresh := fb.fresh.trans (fresh₂.mono g₁.slots)
  have at₁ := fb.at_
  rcases r₁ with ⟨code₁, loc₁, ty₁⟩
  simp only at rest at₁ tyB
  subst tyB
  -- the element's address: the base's plus the index times the element's size
  have index : ∀ (a : Nat) (base : Nat) {acode tSlot a₃}, a < a₁.nextSlot →
      indexAddr (.slot a) iop (Ty.size width t) a₂ = .ok ((acode, tSlot), a₃) →
      (0 < Ty.size width t → (fst₁.frame.slots a).toNat = base) →
      (0 < Ty.size width t → base + iv * Ty.size width t + Ty.size width t ≤ 2 ^ width.bits) →
      ∃ fst₃, Reaches run.flat (seqs [code₁, icode, acode]) fst fst₃ ∧ OnlyFresh alloc fst fst₃ ∧
        tSlot < a₃.nextSlot ∧ tSlot ∉ hiddenSlots scope ∧
        (∀ c ∈ cellsOf run scope, tSlot ∉ c.slots) ∧
        (0 < Ty.size width t → (fst₃.frame.slots tSlot).toNat = base + iv * Ty.size width t) ∧
        fst₃.frame.slots tSlot = fst₁.frame.slots a +
          BitVec.ofNat width.bits iv * BitVec.ofNat width.bits (Ty.size width t) :=
    fun a base _ _ _ aBelow addrOk aEq fits => by
      obtain ⟨ge, lt, fst₃, reach₃, fresh₃, value⟩ := indexAddr_reaches (ctx := run.flat) fst₂
        addrOk fun k hk => hk.elim (fun h => by cases h; exact Nat.lt_of_lt_of_le aBelow g₂.slots)
          (iopBelow k)
      have tmp := inv.allocated.temp (Nat.le_trans (g₁.trans g₂).slots ge)
      refine ⟨fst₃, Reaches.seqs_cons fb.reach (Reaches.seqs_cons ⟨fuel, exec₂⟩ reach₃),
        fresh.trans (fresh₃.mono (g₁.trans g₂).slots), lt, tmp.2, tmp.1, fun pos => ?_, ?_⟩
      · rw [value, Operand.eval_slot, fresh₂.slots a aBelow, iopv, toNat_index, aEq pos]
        exact Nat.mod_eq_of_lt (by have := fits pos; omega)
      · rw [value, Operand.eval_slot, fresh₂.slots a aBelow, iopv]
  cases ty₁ <;> cases loc₁ <;> simp only [M.refuse_ok] at rest
  case arr.mem elem n a o =>
    simp only [pure, Except.pure, Except.ok.injEq] at typed
    subst typed
    simp only [M.bind_ok, M.pure_ok] at rest
    obtain ⟨⟨acode, tSlot⟩, a₃, addrOk, rfl, rfl⟩ := rest
    rw [sw] at addrOk
    obtain ⟨home, hh, homeTy, addr, word, -⟩ := at₁
    obtain ⟨-, v, get, bytes, enc, -⟩ := inv.pathValue hh
    simp only [homeTy] at enc
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
    rename_i elems
    have len : elems.length = n := by split at enc <;> simp_all
    simp only [get] at resolved
    split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved
    rename_i lt
    subst resolved
    have sel : selAddr width home.ty home.addr [iv] =
        some (home.addr + iv * Ty.size width elem, elem) := by
      simp [homeTy, selAddr, show iv < n by omega]
    have within := selAddr_within width _ _ _ _ _ sel
    have newHome : homeIn run scope { bp with sel := bp.sel ++ [iv] } =
        some ⟨home.addr + iv * Ty.size width elem, elem, home.writable⟩ := by
      simp [homeIn_snoc hh, sel]
    have fits := (inv.pathValue newHome).1
    simp only at within fits
    obtain ⟨fst₃, reach, fresh₃, lt₃, hid, notCell, value, bv⟩ :=
      index a (home.addr - o) (fb.below a (by simp [locSlots])).1 addrOk
        (fun pos => by rw [← homeTy] at addr; have := addr (by omega); omega) fun _ => by omega
    refine ⟨rfl, ⟨fst₃, reach, fresh₃, ⟨_, newHome, rfl, fun pos => ?_, ?_,
      fun c hc ht => absurd ht (notCell c hc)⟩, fun m hm => ?_⟩, fun w => wb ?_⟩
    · simp only at pos ⊢
      rw [value pos]; rw [← homeTy] at addr; have := addr (by omega); omega
    · rw [bv, BitVec.ofNat_add, ← word, BitVec.ofNat_mul]; ac_rfl
    · simp only [locSlots, List.mem_singleton] at hm; subst hm; exact ⟨lt₃, hid⟩
    · simpa [Check.placeWritable, Check.placeTy, tb, bind, Except.bind] using w
  case slice.pair ex elem f =>
    simp only [pure, Except.pure, Except.ok.injEq] at typed
    subst typed
    simp only [M.bind_ok, M.pure_ok] at rest
    obtain ⟨⟨acode, tSlot⟩, a₃, addrOk, rfl, rfl⟩ := rest
    rw [sw] at addrOk
    obtain ⟨sel, c, hc, cplace, cty⟩ := at₁
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    cases hv : st.get bp with
    | none => simp [hv] at resolved
    | some v =>
    have holds := inv.rootHolds hc (by rw [← hv]; cases bp; simp_all)
    simp only [Holds, ← cplace, cty] at holds
    cases v <;> simp only at holds
    rename_i array start len
    obtain ⟨home, count, hh, homeTy, inside, hw, -, slotF, -⟩ := holds
    simp only [hv] at resolved
    split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved
    rename_i lt
    subst resolved
    have sel : selAddr width home.ty home.addr [start + iv] =
        some (home.addr + (start + iv) * Ty.size width elem, elem) := by
      simp [homeTy, selAddr, show start + iv < count by omega]
    have newHome : homeIn run scope { array with sel := array.sel ++ [start + iv] } =
        some ⟨home.addr + (start + iv) * Ty.size width elem, elem, home.writable⟩ := by
      simp [homeIn_snoc hh, sel]
    have fits := (inv.pathValue newHome).1
    simp only at fits
    have fBelow : f < alloc.nextSlot := (inv.allocated.slots f (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc).2, by simp [Cell.slots, ← cplace]⟩)).1
    obtain ⟨fst₃, reach, fresh₃, lt₃, hid, notCell, value, bv⟩ :=
      index f (home.addr + start * Ty.size width elem) (Nat.lt_of_lt_of_le fBelow g₁.slots) addrOk
        (fun pos => by
          rw [fb.fresh.slots f fBelow, slotF, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by rw [Nat.add_mul] at fits; omega))
        fun _ => by rw [Nat.add_mul] at fits; omega
    refine ⟨rfl, ⟨fst₃, reach, fresh₃, ⟨_, newHome, rfl, fun pos => ?_, ?_,
      fun c hc ht => absurd ht (notCell c hc)⟩, fun m hm => ?_⟩, fun w => ?_⟩
    · simp only at pos
      rw [value pos, Nat.add_zero, Nat.add_mul, Nat.add_assoc]
    · rw [bv, fb.fresh.slots f fBelow, slotF]
      simp only [Nat.add_mul, BitVec.ofNat_add, BitVec.ofNat_mul]; simp; ac_rfl
    · simp only [locSlots, List.mem_singleton] at hm; subst hm; exact ⟨lt₃, hid⟩
    · simp only [Check.placeWritable, tb, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at w
      subst w
      obtain ⟨c', hc', cw⟩ := homeIn_root hh
      exact ⟨c', hc', by simp_all⟩

/-- The code of a resolved place leaves the place where its location says, from related states
and a checker's context that describes the scope, by induction over the place. -/
theorem resolvePlace_found (inv : Inv run scope alloc st fst) (agrees : Agrees scope ctx) :
    ∀ p : Core.Place, BaseFound run scope ctx st alloc fst p
  | .var _, _, _, _, _, h => found_var inv agrees h
  | .field base _, _, _, _, _, h => found_field inv h (resolvePlace_found inv agrees base)
  | .index base _, _, _, _, _, h => found_index inv h (resolvePlace_found inv agrees base)
  | .deref base, _, _, _, _, h => found_deref inv h (resolvePlace_found inv agrees base)

end found

/-! ## Reading a place -/

/-- The value at a resolved place is where its location says, as a source to copy from. -/
theorem LocAt.srcOk {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Path} {loc : Loc} {v : Val} (at_ : LocAt run scope fst ty path loc)
    (below : ∀ n ∈ locSlots loc, n < mid.nextSlot ∧ n ∉ hiddenSlots scope)
    (get : st.get path = some v) : SrcOk run scope mid fst ty v loc.src := by
  cases loc with
  | mem a o =>
    obtain ⟨home, hh, rfl, addr, -, -⟩ := at_
    obtain ⟨-, v', get', bytes, enc, read⟩ := inv.pathValue hh
    rw [get, Option.some.injEq] at get'
    subst get'
    have len := Ty.encodeIn_length width _ _ _ _ enc
    simp only at len
    refine ⟨⟨bytes, enc, fun pos => ?_, ?_, ?_⟩, fun n hn => ?_, by simp [Loc.src],
      fun t o' h => ?_⟩
    · have := (inv.pathValue hh).1; rw [addr (by omega)]; omega
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · simp [zero, Memory.readable]
      · rw [addr (by omega), len]; exact inv.homeReadable hh
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
      · rw [addr (by omega)]; exact read
    · simp only [Loc.src, srcSlots, List.mem_singleton] at hn; subst hn
      exact (below n (by simp [locSlots])).1
    · cases h; exact ⟨path, home, hh, rfl, addr⟩
  | _ =>
    obtain ⟨sel, c, hc, place, rfl⟩ := at_
    have holds := inv.rootHolds hc (by rw [← get]; cases path; simp_all)
    simp only [cellPlaceOf, Option.some.injEq] at place
    refine ⟨?_, fun n hn => (below n (by simp_all [Loc.src, srcSlots, locSlots])).1,
      fun f hf => ?_, fun _ _ h => by simp [Loc.src] at h⟩
    · simp only [Holds, ← place] at holds
      simpa [Loc.src, SrcAt, Holds] using holds
    · revert hf
      simp only [Loc.src, Src.pair.injEq, reduceCtorEq, false_implies]
      try (intro hf; subst hf; exact ⟨c, List.mem_of_getElem? (cellAt_index hc).2,
        by simp [Cell.slots, ← place], by simp [Cell.slots, ← place]⟩)

/-- Reading a place copies the value at its path, which the resolved place's code leaves where
its location says, to the destination. -/
theorem read_sim (width : Width) (p : Core.Place) : ExpSim width (.read p) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok, M.pure_ok] at lowered
  obtain ⟨r, mid, rOk, copyCode, after, copyOk, lowCode, rfl⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] at typed
  obtain ⟨t, typedP, chkTy⟩ := typed
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  simp only [Exp.eval] at eval
  cases hres : p.resolve run.core.width st with
  | none => simp [hres] at eval
  | some path =>
  cases hget : st.get path with
  | none => simp [hres, hget] at eval
  | some v =>
  simp only [hres, hget, Option.map_some, Option.some.injEq] at eval
  subst eval
  have start := before.start chkTy.symm
  obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := resolvePlace_found start.inv before.agrees p
    ⟨rOk, typedP, by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 p).trans hres⟩
  obtain ⟨ready, pre⟩ := start.prefixed found.fresh (grows_resolvePlace _ _ _ _ _ rOk)
    (grows_copy _ _ _ _ _ _ _ copyOk)
  have src := found.at_.srcOk (found.fresh.inv start.inv) found.below hget
  rw [before.inv.scopeWidth] at copyOk
  obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (src.copyReady ready) copyOk
  have finish := (stored_finish ready stored fun unit => (unit ▸ src.holds).unit).after pre
  rw [← lowCode, ← chkTy]
  exact finish_after_tick (found.reach.seq reach) finish

/-! ## The length of a place -/

/-- The value at a resolved place is held by a cell of the place's type: its whole cell, or its
home's bytes. -/
theorem LocAt.holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst fst' : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Path} {loc : Loc} {v : Val} (at_ : LocAt run scope fst' ty path loc)
    (get : st.get path = some v) :
    ∃ c : Cell, c.ty = ty ∧ Holds width (homeIn run scope) fst c v ∧
      ∀ n, c.place = .pair n → loc = .pair n := by
  cases loc with
  | mem a o =>
    obtain ⟨home, hh, rfl, -⟩ := at_
    obtain ⟨-, v', get', holds⟩ := inv.pathValue hh
    rw [get, Option.some.injEq] at get'
    subst get'
    exact ⟨_, rfl, holds, fun _ h => nomatch h⟩
  | _ =>
    obtain ⟨sel, c, hc, place, rfl⟩ := at_
    refine ⟨c, rfl, inv.rootHolds hc (by rw [← get]; cases path; simp_all), fun n h => ?_⟩
    simp_all [cellPlaceOf]

/-- The length of an array or slice place is a number put at the destination: the array's
length as an immediate, or a slice's length from its second slot. -/
theorem len_sim (width : Width) (p : Core.Place) : ExpSim width (.len p) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok] at lowered
  obtain ⟨r, mid, rOk, rest⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨t, typedP, chkTy⟩ := typed
  have bits := before.inv.runOk.bits
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  simp only [Exp.eval] at eval
  cases hres : p.resolve run.core.width st with
  | none => simp [hres] at eval
  | some path =>
  cases hget : st.get path with
  | none => simp [hres, hget] at eval
  | some v =>
  obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := resolvePlace_found (before.inv.tick 1) before.agrees p
    ⟨rOk, typedP, by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 p).trans hres⟩
  obtain ⟨c, cty, holds, pairLoc⟩ := found.at_.holds before.inv hget
  -- the length's code copies a word that holds it
  have copied : ∀ {code : Flat.Stmt} (op : Flat.Operand) (n : Nat),
      copy low.scope.width .usize (.word op) low.dest mid = .ok (code, low.after) →
      seqs [.tick 1, code] = low.code → chk.ty = some .usize → n < 2 ^ width.bits →
      (∀ k, op = .slot k → k < mid.nextSlot) →
      op.eval { fst with cost := fst.cost + 1 }.frame = BitVec.ofNat width.bits n →
      out = .value (.usize n) st.tick →
      ∃ fuel, Finish run low.scope low.before chk.ty low.dest target fst out
        (Flat.exec run.flat fuel low.code fst) := by
    intro code op n copyOk lowCode tyU lt below opEval outEq
    subst outEq
    have start := before.start tyU
    obtain ⟨ready, pre⟩ := start.prefixed (OnlyFresh.refl _ _) (grows_resolvePlace _ _ _ _ _ rOk)
      (grows_copy _ _ _ _ _ _ _ copyOk)
    rw [before.inv.scopeWidth] at copyOk
    have src : SrcOk run low.scope mid { fst with cost := fst.cost + 1 } .usize (.usize n)
        (.word op) :=
      ⟨show SrcAt _ _ _ _ (.word op) from ⟨by simp [Ty.admits, Scalar.size, lt], n, rfl, opEval⟩,
        fun k hk => by cases op <;> simp_all [srcSlots], by simp, by simp⟩
    obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (src.copyReady ready) copyOk
    have finish := (stored_finish ready stored (by simp)).after pre
    rw [← lowCode, tyU]
    exact finish_after_tick reach finish
  rcases r with ⟨code, loc, ty⟩
  rcases c with ⟨cty', place, writable⟩
  simp only at rest cty pairLoc holds
  subst cty
  cases cty' <;> (try simp only [M.refuse_ok] at rest)
  case arr elem n =>
    -- an array's value is its elements, as many as its type says
    split at rest
    · simp [M.bind_ok] at rest
    rename_i small
    simp only [M.bind_ok, M.pure_ok] at rest
    obtain ⟨code', after, copyOk, lowCode, rfl⟩ := rest
    simp only [pure, Except.pure, Except.ok.injEq] at chkTy
    obtain ⟨elems, rfl, len⟩ : ∃ elems, v = .agg elems ∧ elems.length = n := by
      cases place <;> simp only [Holds] at holds
      case none => exact absurd holds.1 (by simp)
      case slot => obtain ⟨-, w, hw, -⟩ := holds; simp [wordOf] at hw
      case mem =>
        obtain ⟨bytes, enc, -⟩ := holds
        cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
        split at enc
        · exact ⟨_, rfl, ‹_›⟩
        · simp at enc
    simp only [hres, hget, Option.some.injEq] at eval
    rw [before.inv.scopeWidth] at small
    exact copied (.imm n) n copyOk lowCode chkTy.symm (by omega) (by simp) (by simp) (by rw [← len, eval])
  case slice ex elem =>
    -- a slice's length is in the second of its slots
    cases loc <;> simp only [M.refuse_ok] at rest
    rename_i f
    simp only [M.bind_ok, M.pure_ok] at rest
    obtain ⟨code', after, copyOk, lowCode, rfl⟩ := rest
    simp only [pure, Except.pure, Except.ok.injEq] at chkTy
    cases place <;> simp only [Holds] at holds
    · exact absurd holds.1 (by simp)
    · obtain ⟨-, w, hw, -⟩ := holds; simp [wordOf] at hw
    rename_i g
    cases v <;> simp only at holds
    rename_i array start len
    obtain ⟨home, count, -, -, -, -, lt, -, slotLen⟩ := holds
    obtain rfl := (Loc.pair.inj (pairLoc g rfl)).symm
    simp only [hres, hget, Option.some.injEq] at eval
    exact copied (.slot (g + 1)) len copyOk lowCode chkTy.symm lt
      (fun k hk => by
        cases hk
        exact Nat.lt_of_lt_of_le (found.below (g + 1) (by simp [locSlots])).1 (Nat.le_refl _))
      (by simpa using slotLen) eval.symm
    · obtain ⟨bytes, enc, -⟩ := holds; cases v <;> simp [Ty.encodeIn] at enc

/-! ## Borrows -/

/-- A place whose root cell may be written has a home that may be written. -/
theorem RootWritable.home {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : RootWritable run scope path) (hh : homeIn run scope path = some home) :
    home.writable = true := by
  obtain ⟨c, hc, w⟩ := h
  obtain ⟨c', hc', w'⟩ := homeIn_root hh
  rw [hc, Option.some.injEq] at hc'
  rw [← w', ← hc', w]

/-- A place the checker accepts as written may be written. -/
theorem expectWritable_ok {ctx : Check.Ctx} {p : Core.Place} {what : String} {u : Unit}
    (h : Check.expectWritable ctx p what = .ok u) : Check.placeWritable ctx p = .ok true := by
  unfold Check.expectWritable at h
  cases hw : Check.placeWritable ctx p with
  | error => simp [hw, bind, Except.bind] at h
  | ok b => cases b <;> simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-- A reference's code does not depend on whether it is exclusive. -/
theorem toDest_ref {width : Width} (e e' : Bool) (t : Ty) (dest : Dest)
    (make : Nat → Flat.Stmt) : toDest width (.ref e t) dest make = toDest width (.ref e' t) dest make := by
  cases dest <;> rfl

/-- A borrow puts the address of its place's home at the destination: the address slot of the
resolved place plus its offset. -/
theorem borrow_sim (width : Width) (exclusive : Bool) (p : Core.Place) :
    ExpSim width (.borrow exclusive p) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok] at lowered
  obtain ⟨r, mid, rOk, rest⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨t, typedP, rest'⟩ := typed
  have wr : exclusive = true → Check.placeWritable chk.ctx p = .ok true := fun ex => by
    subst ex
    simp only [↓reduceIte, except_bind_ok] at rest'
    obtain ⟨u, ok, -⟩ := rest'
    exact expectWritable_ok ok
  have chkTy : chk.ty = some (.ref exclusive t) := by
    cases exclusive <;> simp only [Bool.false_eq_true, ↓reduceIte, except_bind_ok] at rest' <;>
      (try obtain ⟨_, -, rest'⟩ := rest') <;> split at rest' <;>
      simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨path, hres, rfl⟩ := eval
  have start := before.start chkTy
  obtain ⟨rfl, ⟨fst₁, found⟩, writable⟩ := resolvePlace_found start.inv before.agrees p
    ⟨rOk, typedP, by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 p).trans hres⟩
  rcases r with ⟨code, loc, ty⟩
  cases loc <;> simp only [M.refuse_ok] at rest
  rename_i a o
  simp only [M.bind_ok, M.pure_ok] at rest
  obtain ⟨c, after, cOk, lowCode, rfl⟩ := rest
  obtain ⟨home, hh, homeTy, -, word, -⟩ := found.at_
  obtain ⟨ready, pre⟩ := start.prefixed found.fresh (grows_resolvePlace _ _ _ _ _ rOk)
    (grows_toDest _ _ _ _ _ _ _ cOk)
  rw [before.inv.scopeWidth, toDest_ref false exclusive] at cOk
  obtain ⟨fst₂, reach, stored⟩ := toDest_stored (word := home.addr) (v := .ref path) ready rfl
    (by cases exclusive
        · simp [wordOf, refAddr, hh, homeTy]
        · simp [wordOf, refAddr, hh, homeTy, (writable (wr rfl)).home hh])
    (fun t => by
      have := Reaches.bin (ctx := run.flat) fst₁ t .add (.slot a) (.imm o)
      simpa [Flat.BinOp.eval, word] using this) cOk
  have finish := (stored_finish ready stored (by simp)).after pre
  rw [← lowCode, chkTy]
  exact finish_after_tick (found.reach.seq reach) finish

/-- The two references of a double borrow are encoded as their two words. -/
theorem encodeIn_refPair {width : Width} (bits : width.bits = 64)
    {homeOf : Path → Option PathHome} {tp tq : Ty} {pp qp : Path} {hp hq : PathHome}
    (hP : homeOf pp = some hp) (hQ : homeOf qp = some hq) (tyP : hp.ty = tp) (tyQ : hq.ty = tq)
    (wP : hp.writable = true) (wQ : hq.writable = true) :
    Ty.encodeIn width homeOf (.pair (.ref true tp) (.ref true tq)) (.agg [.ref pp, .ref qp]) =
      some (Memory.natBytes hp.addr 8 ++ Memory.natBytes hq.addr 8) := by
  have b8 : width.bytes = 8 := by simp [Width.bytes, bits]
  simp [Ty.encodeIn, TyList.encodeFieldsIn, refAddr, hP, hQ, tyP, tyQ, wP, wQ, b8, Ty.align,
    Ty.size, Ty.shape, Layout.roundUp, Layout.structShape, Layout.fieldsEnd, Layout.maxAlign,
    TyList.shapes, Layout.zeros]

/-- A double borrow puts the addresses of its two places' homes at the destination, as the two
words of a pair, each the address slot of its resolved place plus its offset. -/
theorem borrow2_sim (width : Width) (p q : Core.Place) : ExpSim width (.borrow2 p q) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok] at lowered
  obtain ⟨rp, m₁, pOk, rq, m₂, qOk, rest⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨tp, typedP, tq, typedQ, u₁, wp, u₂, wq, rest'⟩ := typed
  have chkTy : chk.ty = some (.pair (.ref true tp) (.ref true tq)) := by
    split at rest' <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  have bits := before.inv.runOk.bits
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  simp only [Exp.eval] at eval
  cases hp : p.resolve run.core.width st with
  | none => simp [hp] at eval
  | some pp =>
  cases hq : q.resolve run.core.width st with
  | none => simp [hp, hq] at eval
  | some qp =>
  simp only [hp, hq] at eval
  split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
  subst eval
  have start := before.start chkTy
  have g₁ := grows_resolvePlace _ _ _ _ _ pOk
  have g₂ := grows_resolvePlace _ _ _ _ _ qOk
  obtain ⟨rfl, ⟨fst₁, fP⟩, writP⟩ := resolvePlace_found start.inv before.agrees p
    ⟨pOk, typedP, by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 p).trans hp⟩
  have inv₁ := (fP.fresh.inv start.inv).realloc (start.inv.allocated.grow g₁)
  obtain ⟨rfl, ⟨fst₂, fQ⟩, writQ⟩ := resolvePlace_found inv₁ before.agrees q
    ⟨qOk, typedQ, by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 q).trans hq⟩
  rcases rp with ⟨cp, lp, tp'⟩
  rcases rq with ⟨cq, lq, tq'⟩
  cases lp <;> cases lq <;> simp only [M.refuse_ok] at rest
  rename_i a o b o'
  obtain ⟨hP, hhP, homeP, -, wordP, -⟩ := fP.at_
  obtain ⟨hQ, hhQ, homeQ, -, wordQ, -⟩ := fQ.at_
  have aBelow : a < m₁.nextSlot := (fP.below a (by simp [locSlots])).1
  have bBelow : b < m₂.nextSlot := (fQ.below b (by simp [locSlots])).1
  rw [← fQ.fresh.slots a aBelow] at wordP
  have fresh := fP.fresh.trans (fQ.fresh.mono g₁.slots)
  have encoded := encodeIn_refPair bits hhP hhQ homeP homeQ
    ((writP (expectWritable_ok wp)).home hhP) ((writQ (expectWritable_ok wq)).home hhQ)
  have size16 : Ty.size width (.pair (.ref true tp') (.ref true tq')) = 16 := by
    have := Ty.encodeIn_length width _ _ _ _ encoded; simpa using this.symm
  cases hd : low.dest with
  | none =>
    simp only [hd, M.pure_ok] at rest
    obtain ⟨lowCode, rfl⟩ := rest
    obtain ⟨ready, pre⟩ := start.prefixed fresh (g₁.trans g₂) (Alloc.Grows.refl _)
    simp only [hd] at ready pre
    have finish := (stored_finish (v := .agg [.ref pp, .ref qp]) ready (OnlyFresh.refl _ _)
      (by simp)).after pre
    rw [← lowCode, chkTy]
    exact finish_after_tick (Reaches.seqs_cons fP.reach fQ.reach) finish
  | mem d e =>
    simp only [hd, memDest, M.bind_ok, M.pure_ok, freshSlot_ok] at rest
    obtain ⟨_, _, ⟨rfl, rfl⟩, t, a₁, ⟨rfl, rfl⟩, u, a₂, ⟨rfl, rfl⟩, lowCode, lowAfter⟩ := rest
    obtain ⟨ready, pre⟩ := start.prefixed fresh (g₁.trans g₂)
      (by rw [← lowAfter]; constructor <;> simp <;> omega)
    simp only [hd] at ready pre
    have dBelow : d < m₂.nextSlot := ready.dest.reads d (by simp [destReads])
    obtain ⟨room, writable⟩ := DestOk.room ready (by omega)
    rw [size16] at room writable
    -- the two words, then their stores
    have dt : d ≠ m₂.nextSlot := by omega
    have du : d ≠ m₂.nextSlot + 1 := by omega
    have at₁ : effectiveAddr (fst₂.frame.slots d) e = (fst₂.frame.slots d).toNat + e :=
      effectiveAddr_of_fits (size := 16) (by omega) room
    have at₂ : effectiveAddr (fst₂.frame.slots d) (e + 8) = (fst₂.frame.slots d).toNat + e + 8 := by
      rw [effectiveAddr_of_fits (size := 8) (by omega) (by omega)]; omega
    have w₁ := writable_within writable (start := 0) (len := 8) (by omega)
    have w₂ := writable_within writable (start := 8) (len := 8) (by omega)
    simp only [Nat.add_zero] at w₁
    have reach := Reaches.seqs_cons fP.reach (Reaches.seqs_cons fQ.reach
      (Reaches.seqs_cons (Reaches.bin fst₂ m₂.nextSlot .add (.slot a) (.imm o))
      (Reaches.seqs_cons (Reaches.bin _ (m₂.nextSlot + 1) .add (.slot b) (.imm o'))
      (Reaches.seqs_cons (ss := [_]) (Reaches.store (width := .w8) (base := .slot d) (offset := e)
        (src := .slot m₂.nextSlot) (by simpa [Frame.set_slots, dt, du] using at₁)
        (by simpa [Frame.set_slots, Flat.Width.bytes] using w₁))
      (Reaches.store (width := .w8) (base := .slot d) (offset := e + 8)
        (src := .slot (m₂.nextSlot + 1)) (by simpa [Frame.set_slots, dt, du] using at₂)
        (by simpa [Frame.set_slots, Memory.writeNat, writable_writeBytes, Flat.Width.bytes]
          using w₂))))))
    rw [← lowCode, chkTy]
    refine finish_after_tick reach ((stored_finish ready (v := .agg [.ref pp, .ref qp]) (by
      refine ⟨_, encoded, fun n lt => ?_, rfl, ?_, rfl, rfl⟩
      · simp [Frame.set_slots, show n ≠ m₂.nextSlot by omega,
          show n ≠ m₂.nextSlot + 1 by omega]
      · simp only [Frame.set_slots, Operand.eval_slot, ↓reduceIte, Memory.writeNat, at₁,
          show m₂.nextSlot ≠ m₂.nextSlot + 1 by omega,
          show b ≠ m₂.nextSlot by omega, Flat.Width.bytes, Flat.BinOp.eval, Operand.eval_imm,
          wordP, wordQ]
        rw [← writeBytes_append, Memory.natBytes_length]
        have cut : ∀ x, Memory.natBytes (x % 2 ^ width.bits) 8 = Memory.natBytes x 8 := fun x => by
          rw [bits]; exact natBytes_mod x 8 (by omega)
        simp only [BitVec.toNat_ofNat, cut]) (by simp)).after pre)
  | slot _ | pair _ => simp [hd, memDest, M.bind_ok] at rest

/-! ## Slices -/

/-- A move reaches the state with the moved word in its slot. -/
theorem Reaches.mov_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} {dst : Nat}
    {src : Flat.Operand} {v : Word w} (h : src.eval st.frame = v) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst v } :=
  h ▸ Reaches.mov st dst src

/-- A slice's code does not depend on whether the slice is exclusive. -/
theorem copy_slice {width : Width} (e e' : Bool) (elem : Ty) (n : Nat) (dest : Dest) :
    copy width (.slice e elem) (.pair n) dest = copy width (.slice e' elem) (.pair n) dest := by
  cases dest <;> rfl

/-- The pieces of a slice's code after its base address, and the slice it makes: the base slot,
the bounds' operands and numbers, and the array, its home, its length and where the slice of
the base starts in it. This is data. -/
structure SliceArgs where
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

/-- What the code of a slice needs after its base address: the base slot holds the address of
the element the base starts from, the bounds' operands hold the bounds, and the new slice lies
in its array. Proof-only evidence. -/
structure SliceTail {width : Width} (run : Run width) (scope : Scope) (m : Alloc) (st : State)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (dest : Dest) (target : Target)
    (a : SliceArgs) : Prop where
  /-- the destination may receive the slice -/
  ready : StoreReady run scope m st fst (.slice ex elem) dest target
  /-- the base slot, and the bounds' slots, if any, were allocated before -/
  below : ∀ k, (a.base = k ∨ a.lop = .slot k ∨ a.hop = .slot k) → k < m.nextSlot
  /-- the array has a home of an array type, which may be written when the slice is exclusive -/
  home : homeIn run scope a.array = some a.home ∧ a.home.ty = .arr elem a.count ∧
    (!ex || a.home.writable) = true
  /-- the base slot holds the address of the element the base starts from -/
  baseVal : fst.frame.slots a.base =
    BitVec.ofNat width.bits (a.home.addr + a.start * elem.size width)
  /-- the bounds' operands hold the bounds -/
  bounds : a.lop.eval fst.frame = BitVec.ofNat width.bits a.lo ∧
    a.hop.eval fst.frame = BitVec.ofNat width.bits a.hi
  /-- the bounds are in order and inside the array -/
  inside : a.lo ≤ a.hi ∧ a.hi < 2 ^ width.bits ∧ a.start + a.hi ≤ a.count

/-- The code after a slice's base address stores the slice from the lower bound to the upper
one at the destination: the address of its first element by `indexAddr`, its length, the two in
fresh slots, and their copy. -/
theorem SliceTail.stored {width : Width} {run : Run width} {scope : Scope} {m m₅ after : Alloc}
    {st : State} {fst : Flat.State width.bits} {ex : Bool} {elem : Ty} {dest : Dest}
    {target : Target} {a : SliceArgs} {ac c3 : Flat.Stmt} {ptr : Nat}
    (tail : SliceTail run scope m st fst ex elem dest target a)
    (acOk : indexAddr (.slot a.base) a.lop (elem.size width) m = .ok ((ac, ptr), m₅))
    (c3Ok : copy width (.slice false elem) (.pair (m₅.nextSlot + 1)) dest
      { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 } = .ok (c3, after)) :
    ∃ fst', Reaches run.flat (seqs [ac, .bin m₅.nextSlot .sub a.hop a.lop,
      .mov (m₅.nextSlot + 1) (.slot ptr), .mov (m₅.nextSlot + 1 + 1) (.slot m₅.nextSlot), c3])
      fst fst' ∧ Stored (homeIn run scope) m (.slice ex elem)
        (.slice a.array (a.start + a.lo) (a.hi - a.lo)) fst fst' dest := by
  obtain ⟨ready, below, ⟨hh, hty, hw⟩, baseVal, ⟨lv, hv⟩, ⟨le, lt, inside⟩⟩ := tail
  have bits := ready.inv.runOk.bits
  obtain ⟨ge, ptrLt, fst₅, reach₅, fresh₅, ptrVal⟩ := indexAddr_reaches (ctx := run.flat) fst acOk
    (fun k hk => below k (hk.elim (fun h => by cases h; exact .inl rfl) fun h => .inr (.inl h)))
  have keep : ∀ op : Flat.Operand, (∀ k, op = .slot k → k < m.nextSlot) →
      op.eval fst₅.frame = op.eval fst.frame := fun op h => by
    cases op <;> simp_all [Flat.Operand.eval, fresh₅.slots]
  have lv₅ := (keep _ fun k h => below k (.inr (.inl h))).trans lv
  have hv₅ := (keep _ fun k h => below k (.inr (.inr h))).trans hv
  have mBelow : m.nextSlot ≤ m₅.nextSlot := Nat.le_trans ge (Nat.le_of_lt ptrLt)
  let L := m₅.nextSlot
  -- the length, then the address and the length in the two slots of the pair
  have lenVal : Flat.BinOp.eval .sub (a.hop.eval fst₅.frame) (a.lop.eval fst₅.frame) =
      BitVec.ofNat width.bits (a.hi - a.lo) := by
    rw [lv₅, hv₅]; exact (BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) le)
  have ptrEq : fst₅.frame.slots ptr = BitVec.ofNat width.bits
      (a.home.addr + (a.start + a.lo) * elem.size width) := by
    rw [ptrVal, Operand.eval_slot, baseVal, lv, Nat.add_mul]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  let f₆ : Flat.State width.bits := { fst₅ with frame :=
    (fst₅.frame.set L (BitVec.ofNat width.bits (a.hi - a.lo))) }
  let f₇ : Flat.State width.bits := { f₆ with frame := (f₆.frame.set (L + 1)
    (BitVec.ofNat width.bits (a.home.addr + (a.start + a.lo) * elem.size width))) }
  let f₈ : Flat.State width.bits := { f₇ with frame := (f₇.frame.set (L + 1 + 1)
    (BitVec.ofNat width.bits (a.hi - a.lo))) }
  have r₆ : Reaches run.flat (.bin L .sub a.hop a.lop) fst₅ f₆ := Reaches.bin_to lenVal
  have r₇ : Reaches run.flat (.mov (L + 1) (.slot ptr)) f₆ f₇ :=
    Reaches.mov_to (by simp [f₆, Frame.set_slots, show ptr ≠ L by omega, ptrEq])
  have r₈ : Reaches run.flat (.mov (L + 1 + 1) (.slot L)) f₇ f₈ :=
    Reaches.mov_to (by simp [f₇, f₆, Frame.set_slots])
  have dBelow : ∀ g, dest = .pair g → g + 1 < m.nextSlot := fun g h => by
    subst h; exact (ready.dest.below (g + 1) (by simp [destSlots])).1
  obtain ⟨fst', reach, stored⟩ := copy_stored (ctx := run.flat) (alloc := m) (fst := f₈) (ty := .slice ex elem)
    (mid := { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 }) (v := .slice a.array (a.start + a.lo) (a.hi - a.lo)) (src := .pair (L + 1))
    { bits, grows := by simp only; omega
      holds := ⟨a.home, a.count, hh, hty, by omega, hw, by omega, by simp [f₈, f₇, Frame.set_slots],
        by simp [f₈, Frame.set_slots]⟩
      srcBelow := by simp [srcSlots, L]
      destBelow := fun n hn => by have := ready.dest.reads n hn; simp only; omega
      fits := ready.dest.fits
      room := fun _ _ h _ => by have := ready.dest.fits; subst h; simp [destFits] at this
      pairApart := fun f g hf hg => by cases hf; have := dBelow g hg; omega
      memApart := fun _ _ _ _ h => nomatch h } (by rw [copy_slice ex false]; exact c3Ok)
  refine ⟨fst', Reaches.seqs_cons reach₅ (Reaches.seqs_cons r₆ (Reaches.seqs_cons r₇
    (Reaches.seqs_cons r₈ reach))), Stored.prefix ?_ ready.dest.reads stored⟩
  exact fresh₅.trans ((OnlyFresh.set (by omega) _).trans ((OnlyFresh.set (by omega) _).trans
    (OnlyFresh.set (by omega) _)))

/-- A slice of an array or slice place puts the address of its first element and its length in
the destination: the address of the array's or the slice's first element, then
`SliceTail.stored`. -/
theorem slice_sim (width : Width) (exclusive : Bool) (p : Core.Place) (lo hi : Atom) :
    ExpSim width (.slice exclusive p lo hi) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok] at lowered
  obtain ⟨r, m₁, rOk, ⟨c1, lop⟩, m₂, loOk, ⟨c2, hop⟩, m₃, hiOk, rest⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨_, -, _, -, t, typedP, rest'⟩ := typed
  have bits := before.inv.runOk.bits
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  simp only [Exp.eval] at eval
  cases hres : p.resolve run.core.width st with
  | none => simp [hres] at eval
  | some path =>
  cases hl : lo.evalScalar run.core.width st.cells .usize with
  | none => simp [hres, hl] at eval
  | some l =>
  cases hh : hi.evalScalar run.core.width st.cells .usize with
  | none => simp [hres, hl, hh] at eval
  | some h =>
  cases hv : st.get path with
  | none => simp [hres, hl, hh, hv] at eval
  | some v =>
  simp only [hres, hl, hh, hv] at eval
  rw [before.inv.runOk.coreWidth] at hl hh
  have g₁ := grows_resolvePlace _ _ _ _ _ rOk
  have g₂ := grows_atomOperand _ _ _ _ _ loOk
  have g₃ := grows_atomOperand _ _ _ _ _ hiOk
  have inv₀ := before.inv.tick 1
  obtain ⟨rfl, ⟨fst₁, found⟩, writable⟩ := resolvePlace_found inv₀ before.agrees p
    ⟨rOk, typedP, by rw [sw]; exact (Core.Place.resolve_addSteps _ st 1 p).trans hres⟩
  have inv₁ := (found.fresh.inv inv₀).realloc (inv₀.allocated.grow g₁)
  obtain ⟨fuelL, fst₂, execL, freshL, lv⟩ := atomOperand_word inv₁ loOk (Atom.evalScalar_eval hl)
  have inv₂ := (freshL.inv inv₁).realloc (inv₀.allocated.grow (g₁.trans g₂))
  obtain ⟨fuelH, fst₃, execH, freshH, hv'⟩ := atomOperand_word inv₂ hiOk (Atom.evalScalar_eval hh)
  have hLt : h < 2 ^ width.bits := by simpa [Scalar.size] using inv₀.atom_lt (Atom.evalScalar_eval hh)
  have below₃ : ∀ k, (lop = .slot k ∨ hop = .slot k) → k < m₃.nextSlot := fun k hk => by
    rcases hk with hk | hk <;> subst hk
    · exact Nat.lt_of_lt_of_le (atomOperand_below inv₁ loOk) g₃.slots
    · exact atomOperand_below inv₂ hiOk
  have lv₃ : lop.eval fst₃.frame = BitVec.ofNat width.bits l := by
    rw [← lv]
    cases lop with
    | imm _ => rfl
    | slot k => exact freshH.slots k (atomOperand_below inv₁ loOk)
  have fresh₃ := found.fresh.trans ((freshL.mono g₁.slots).trans (freshH.mono (g₁.trans g₂).slots))
  obtain ⟨c, cty, holds, pairLoc⟩ := found.at_.holds before.inv hv
  have at₁ := found.at_
  rcases r with ⟨code, loc, ty⟩
  rcases c with ⟨cty', place, cw⟩
  simp only at rest rest' cty pairLoc holds at₁ fresh₃ writable
  subst cty
  cases cty' <;> cases loc
  case arr.mem elem n a o =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨ac, ptr⟩, m₅, acOk, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, c3, after, c3Ok, lowCode, rfl⟩ := rest
    have chkTy : chk.ty = some (.slice exclusive elem) := by
      cases exclusive <;> simp only [Bool.false_eq_true, ↓reduceIte, except_bind_ok] at rest' <;>
        (try obtain ⟨_, -, rest'⟩ := rest') <;>
        simp_all [pure, Except.pure]
    have wr : exclusive = true → Check.placeWritable chk.ctx p = .ok true := fun ex => by
      subst ex
      simp only [↓reduceIte, except_bind_ok] at rest'
      obtain ⟨u, ok, -⟩ := rest'
      exact expectWritable_ok ok
    simp only at acOk c3Ok lowCode
    rw [before.inv.scopeWidth] at acOk c3Ok
    -- the array's value is its elements, as many as its type says
    obtain ⟨elems, rfl, len⟩ : ∃ elems, v = .agg elems ∧ elems.length = n := by
      cases place <;> simp only [Holds] at holds
      case none => exact absurd holds.1 (by simp)
      case slot => obtain ⟨-, w, hw, -⟩ := holds; simp [wordOf] at hw
      case mem =>
        obtain ⟨bytes, enc, -⟩ := holds
        cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at enc
        split at enc
        · exact ⟨_, rfl, ‹_›⟩
        · simp at enc
    simp only at eval
    split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
    rename_i bounds
    subst eval
    obtain ⟨home, hh, homeTy, -, word, -⟩ := at₁
    have aBelow : a < m₁.nextSlot := (found.below a (by simp [locSlots])).1
    have aSame : fst₃.frame.slots a = fst₁.frame.slots a :=
      (freshH.slots a (by have := g₂.slots; omega)).trans (freshL.slots a aBelow)
    have start := before.start chkTy
    have bump : ∀ (x : Alloc) k, Alloc.Grows x { x with nextSlot := x.nextSlot + k } :=
      fun x k => ⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _⟩
    have gI := (by grows : Grows (indexAddr (.slot m₃.nextSlot) lop
      (Ty.size width elem))) _ _ _ acOk
    have gC := grows_copy _ _ _ _ _ _ _ c3Ok
    let fst₄ : Flat.State width.bits :=
      { fst₃ with frame := fst₃.frame.set m₃.nextSlot (BitVec.ofNat width.bits home.addr) }
    have r₄ : Reaches run.flat (.bin m₃.nextSlot .add (.slot a) (.imm o)) fst₃ fst₄ :=
      Reaches.bin_to (by simp [Flat.BinOp.eval, aSame, word])
    obtain ⟨ready, pre⟩ := start.prefixed
      (fresh₃.trans (OnlyFresh.set ((g₁.trans g₂).trans g₃).slots _))
      ((g₁.trans g₂).trans (g₃.trans (bump _ 1))) (gI.trans ((bump m₅ (1 + 1 + 1)).trans gC))
    have keep : ∀ op : Flat.Operand, (∀ k, op = .slot k → k < m₃.nextSlot) →
        op.eval fst₄.frame = op.eval fst₃.frame := fun op h => by
      cases op <;> simp [fst₄, Flat.Operand.eval, Frame.set_slots]
      rename_i k; have := h k rfl; omega
    obtain ⟨fst', reachT, stored⟩ := SliceTail.stored (a := ⟨m₃.nextSlot, lop, hop, l, h, path,
      home, n, 0⟩)
      { ready
        below := fun k hk => by
          rcases hk with hk | hk | hk
          · subst hk; simp
          all_goals have := below₃ k (by simp_all); simp only; omega
        home := ⟨hh, homeTy, by
          cases exclusive
          · rfl
          · simp [(writable (wr rfl)).home hh]⟩
        baseVal := by simp
        bounds := ⟨(keep _ fun k hk => below₃ k (.inl hk)).trans lv₃,
          (keep _ fun k hk => below₃ k (.inr hk)).trans hv'⟩
        inside := by simp only; omega } acOk c3Ok
    simp only [Nat.zero_add] at stored reachT
    have finish := (stored_finish ready stored (by simp)).after pre
    rw [← lowCode, chkTy]
    exact finish_after_tick (Reaches.seqs_cons found.reach (Reaches.seqs_cons ⟨fuelL, execL⟩
      (Reaches.seqs_cons ⟨fuelH, execH⟩ (Reaches.seqs_cons r₄ reachT)))) finish
  case slice.pair ex elem f =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨ac, ptr⟩, m₅, acOk, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, c3, after, c3Ok, lowCode, rfl⟩ := rest
    simp only at rest'
    have chkTy : chk.ty = some (.slice exclusive elem) := by
      split at rest' <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind]
    have exOk : exclusive = true → ex = true := fun e => by
      subst e; cases ex <;> simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    simp only at acOk c3Ok lowCode
    rw [before.inv.scopeWidth] at acOk c3Ok
    -- the slice's value: its array, start and length, in its two slots
    obtain ⟨-, c, hc, cplace, -⟩ := at₁
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    obtain rfl : place = .pair f := by
      cases place <;> simp only [Holds] at holds
      case none => exact absurd holds.1 (by simp)
      case slot => obtain ⟨-, w, hw, -⟩ := holds; simp [wordOf] at hw
      case pair => cases pairLoc _ rfl; rfl
      case mem => obtain ⟨bytes, enc, -⟩ := holds; simp [Ty.encodeIn] at enc
    cases v <;> simp only [Holds] at holds
    rename_i array start len
    obtain ⟨home, count, hh, homeTy, inside, hw, -, slotF, -⟩ := holds
    simp only at eval
    split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
    rename_i bounds
    subst eval
    have fBelow : f < low.before.nextSlot := (before.inv.allocated.slots f (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc).2, by simp [Cell.slots, ← cplace]⟩)).1
    have bump : ∀ (x : Alloc) k, Alloc.Grows x { x with nextSlot := x.nextSlot + k } :=
      fun x k => ⟨by simp, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _⟩
    have gI := (by grows : Grows (indexAddr (.slot f) lop (Ty.size width elem))) _ _ _ acOk
    have gC := grows_copy _ _ _ _ _ _ _ c3Ok
    obtain ⟨ready, pre⟩ := (before.start chkTy).prefixed fresh₃ ((g₁.trans g₂).trans g₃)
      (gI.trans ((bump m₅ (1 + 1 + 1)).trans gC))
    have gs := ((g₁.trans g₂).trans g₃).slots
    obtain ⟨fst', reachT, stored⟩ := SliceTail.stored (a := ⟨f, lop, hop, l, h, array, home, count,
      start⟩)
      { ready
        below := fun k hk => by
          rcases hk with hk | hk | hk
          · simp only at hk; subst hk; omega
          all_goals exact below₃ k (by simp_all)
        home := ⟨hh, homeTy, by cases exclusive <;> simp_all⟩
        baseVal := by simp only; rw [fresh₃.slots f fBelow]; exact slotF
        bounds := ⟨lv₃, hv'⟩
        inside := by simp only; omega } acOk c3Ok
    have finish := (stored_finish ready stored (by simp)).after pre
    rw [← lowCode, chkTy]
    exact finish_after_tick (Reaches.seqs_cons found.reach (Reaches.seqs_cons ⟨fuelL, execL⟩
      (Reaches.seqs_cons ⟨fuelH, execH⟩ (Reaches.seqs_cons (Reaches.skip fst₃) reachT)))) finish
  all_goals simp [M.bind_ok] at rest

end Millipede.Lower.Sim
