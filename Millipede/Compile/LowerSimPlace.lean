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

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Whole cells -/

/-- A whole cell holds the value at its path. -/
theorem Inv.rootHolds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {root : Nat}
    {c : Cell} (h : cellAt (cellsOf run scope) root = some c) {v : Val}
    (get : st.get ⟨root, []⟩ = some v) : Holds width (homeIn run scope) fst c v := by
  obtain ⟨lt, idx⟩ := cellAt_index h
  rw [← inv.cells.1] at idx lt
  refine inv.cells.2 _ _ _ idx ?_
  simp only [State.get, State.cellAt_index lt] at get
  cases e : st.cells[st.cells.length - 1 - root]? <;> simp only [e, Val.get, reduceCtorEq] at get
  exact get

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
  ⟨fun c hc ht => by have := (h.slots t (List.mem_flatMap.2 ⟨c, hc, ht⟩)).1; omega,
    fun ht => by have := h.hidden t ht; omega⟩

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
  obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within h
  obtain ⟨-, readable, -⟩ := inv.spans _ (List.mem_of_getElem? cell) _ rfl
  simpa [Nat.add_sub_cancel' lo] using readable_within readable
    (start := home.addr - base) (len := home.ty.size width) (by simp only; omega)

/-- A slot of a cell that holds a reference is no other cell's, so no code writes it. -/
theorem Inv.refSlot {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {root n : Nat}
    {c : Cell} (h : cellAt (cellsOf run scope) root = some c) (inC : n ∈ c.slots)
    (isRef : c.isRef = true) : ∀ d ∈ cellsOf run scope, n ∈ d.slots → d.isRef = true := by
  intro d hd inD; obtain ⟨j, hj⟩ := List.getElem?_of_mem hd; have hi := (cellAt_index h).2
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
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest; subst es
    exact ⟨Nat.le_refl _, by simp, _, Reaches.bin fst _ _ _ _, OnlyFresh.set (Nat.le_refl _) _,
      by simp [Flat.BinOp.eval]⟩
  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨u, a₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := rest
    exact ⟨Nat.le_refl _, by simp only; omega, _, Reaches.seqs_cons (Reaches.bin fst _ _ _ _)
      (Reaches.bin _ _ _ _ _), (OnlyFresh.set (by simp) _).trans (OnlyFresh.set (Nat.le_refl _) _),
      by simp [Flat.BinOp.eval,
        (OnlyFresh.set (alloc := alloc) (fst := fst) (Nat.le_succ _) _).operand
          fun k h => reads k (.inl h)]⟩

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

/-- The type `resolvePlace` gives a place is the checker's. -/
theorem resolvePlace_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope p a = .ok (r, a') → Check.placeTy ctx p = .ok t → r.ty = t
  | .var idx, a, a', r, t, low, typed => by
    cases hv : scope.vars[idx]? with
    | none => simp [resolvePlace, hv] at low
    | some var =>
    obtain ⟨cv, hc, rfl⟩ : ∃ cv, ctx.vars[idx]? = some cv ∧ cv.ty = t := by
      simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
      split at typed
      · exact ⟨_, ‹_›, Except.ok.inj typed⟩
      · cases typed
    have tyEq : cv.ty = var.ty := by
      simpa only [hc, hv, List.getElem?_map, Option.map_some, Option.some.injEq] using
        congrArg (·[idx]?) agrees.vars
    simp only [resolvePlace, hv] at low; rw [tyEq]
    rcases var with ⟨vty, home, w⟩
    cases home with
    | none => obtain ⟨rfl, -⟩ := M.pure_ok.1 low; rfl
    | frame _ => obtain ⟨_, _, -, h⟩ := M.bind_ok.1 low; obtain ⟨rfl, -⟩ := M.pure_ok.1 h; rfl
    | slot _ => cases vty <;> obtain ⟨rfl, -⟩ := M.pure_ok.1 low <;> rfl
  | .field base k, a, a', r, t, low, typed => by
    obtain ⟨⟨_, loc, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain rfl := resolvePlace_ty agrees base baseOk tb
    cases ty₁ <;> cases loc <;> simp only [M.refuse_ok] at rest; rename_i fields _ _ _
    cases hg : fields.get? k <;> cases ho : (fields.fieldOffsets scope.width)[k]? <;>
      simp only [hg, ho, M.refuse_ok, StateT.pure, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at rest hty
    obtain ⟨rfl, -⟩ := rest; exact hty
  | .index base _, a, a', r, t, low, typed => by
    obtain ⟨⟨_, loc, ty₁⟩, a₁, baseOk, _, _, _, rest⟩ := by
      simpa only [resolvePlace, M.bind_ok] using low
    obtain ⟨_, -, t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain rfl := resolvePlace_ty agrees base baseOk tb
    cases ty₁ <;> cases loc <;> simp only [M.refuse_ok] at rest
    all_goals
      (try dsimp only at rest)
      (try split at rest) <;>
        (simp only [M.bind_ok, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at rest hty
         first
          | (obtain ⟨h, -⟩ := rest; cases h; exact hty)
          | (obtain ⟨_, _, -, h, -⟩ := rest; cases h; exact hty))
  | .deref base, a, a', r, t, low, typed => by
    obtain ⟨⟨_, loc, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
    obtain ⟨t₁, tb, hty⟩ := by
      simpa only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] using typed
    obtain rfl := resolvePlace_ty agrees base baseOk tb
    cases ty₁ <;> cases loc <;> simp only [M.refuse_ok] at rest
    all_goals
      simp only [M.bind_ok, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at rest hty
      first
        | (obtain ⟨h, -⟩ := rest; cases h; exact hty)
        | (obtain ⟨_, _, -, h, -⟩ := rest; cases h; exact hty)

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
  -- the variable's cell is at its level
  have := (List.getElem?_eq_some_iff.1 (cellsOf_var (run := run) hv)).1
  have lt : idx < st.cells.length := by rw [inv.cells.1]; exact this
  have cell : cellAt (cellsOf run scope) (st.cells.length - 1 - idx) =
      some (varCell run.dataAddr var) := by
    rw [cellAt, ← inv.cells.1]
    simp only [show st.cells.length - 1 - idx < st.cells.length by omega, ↓reduceIte,
      show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega, cellsOf_var hv]
  simp only [Core.Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved; subst resolved
  refine ⟨resolvePlace_ty agrees _ lowered typed, ?_, fun w => ⟨_, cell, ?_⟩⟩
  rotate_right
  · have hw := congrArg (·[idx]?) agrees.writable
    cases hc : ctx.vars[idx]? <;> simp only [Check.placeWritable, Check.Ctx.var, hc, bind,
      Except.bind, pure, Except.pure] at w hw
    · cases w
    · simp only [List.getElem?_map, hc, hv, Option.map_some, Option.some.injEq] at hw
      unfold varCell; split <;> (try split) <;> dsimp only <;> rw [← hw] <;> exact Except.ok.inj w
  simp only [resolvePlace, hv] at lowered
  cases home : var.home
  case none | slot =>
    cases hty : var.ty <;> simp only [home, hty] at lowered <;>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    all_goals exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
      ⟨rfl, _, cell, by simp [varCell, home, hty, cellPlaceOf], by simp [varCell, home, hty]⟩,
      fun m hm => inv.allocated.slots m (List.mem_flatMap.2
        ⟨_, List.mem_of_getElem? (cellsOf_var hv),
          by simp only [varCell, home, hty, Cell.slots, locSlots, List.mem_cons,
            List.not_mem_nil] at hm ⊢ <;> exact hm⟩)⟩
  case frame off =>
    obtain ⟨t', a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
      simpa only [home, M.bind_ok, M.pure_ok, freshSlot_ok] using lowered
    have vc : varCell run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ := by
      simp [varCell, home]
    obtain ⟨fits, -⟩ := inv.spans _ (List.mem_of_getElem? (cellsOf_var hv)) _ (by rw [vc]; rfl)
    have temp := inv.allocated.temp (Nat.le_refl alloc.nextSlot)
    refine ⟨_, Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
      ⟨⟨run.dataAddr + off, var.ty, var.writable⟩, by simp [homeIn, pathHome, cell, vc, selAddr],
        rfl, fun pos => by
          simp only at fits pos; simp [inv.dataAddr]; exact Nat.mod_eq_of_lt (by omega),
        by simp [inv.dataAddr], fun c hc ht => absurd ht (temp.1 c hc)⟩,
      fun m hm => by simp only [locSlots, List.mem_singleton] at hm; subst hm
                     exact ⟨Nat.lt_succ_self _, temp.2⟩⟩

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
  obtain ⟨low, typed, resolved⟩ := h
  obtain ⟨⟨code₁, loc₁, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb; subst resolved
  obtain ⟨t₁, tb, typed⟩ := by simpa only [Check.placeTy, Check.placeWritable.placeTy,
    except_bind_ok] using typed
  obtain ⟨rfl, ⟨fst₁, fb⟩, wb⟩ := ih ⟨baseOk, tb, hb⟩
  cases ty₁ <;> cases loc₁ <;> simp only [M.refuse_ok] at rest; rename_i fields _ _ _
  cases hget : fields.get? k <;> cases hoff : (fields.fieldOffsets scope.width)[k]? <;>
    simp only [hget, hoff, M.refuse_ok] at rest
  rename_i fty off
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
  obtain rfl : fty = t := by
    simp only [hget, pure, Except.pure, Except.ok.injEq] at typed; exact typed
  obtain ⟨home, hh, homeTy, addr, word, refs⟩ := fb.at_
  rw [inv.scopeWidth] at hoff
  have sel : selAddr width home.ty home.addr [k] = some (home.addr + off, fty) := by
    simp only [homeTy, selAddr, hget, hoff]
  have within := selAddr_within width _ _ _ _ _ sel
  refine ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, ⟨⟨home.addr + off, fty, home.writable⟩,
    by simp [homeIn_snoc hh, sel], rfl, fun pos => ?_, ?_, refs⟩,
    by simp only [locSlots] at *; exact fb.below⟩, fun w => wb w⟩
  · simp only at within pos; rw [← Nat.add_assoc, addr (by rw [← homeTy]; omega)]
  · rw [BitVec.ofNat_add home.addr off, ← word, BitVec.ofNat_add]; ac_rfl

/-- The target of a reference's word is a home of the reference's target type, in a cell that
may be written when the reference is exclusive. -/
theorem refTarget {width : Width} {run : Run width} {scope : Scope} {ex : Bool} {target : Ty}
    {p : Path} {w : Nat} (h : refAddr (homeIn run scope) ex target p = some w) :
    ∃ home, homeIn run scope p = some home ∧ home.ty = target ∧
      (ex = true → RootWritable run scope p) ∧ w = home.addr := by
  unfold refAddr at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  next home hh cond =>
  obtain ⟨_, _, hc, -⟩ := homeIn_cell hh
  exact ⟨home, hh, cond.1, fun e => ⟨_, hc, by simp [e] at cond; exact cond.2⟩, h.symm⟩

/-- A dereference resolves to the address its reference holds: the reference's slot, or a
fresh slot loaded from the reference's bytes. -/
theorem found_deref (inv : Inv run scope alloc st fst) {base : Core.Place}
    {r : Resolved} {mid : Alloc} {t : Ty} {path : Path}
    (h : Resolves scope ctx st alloc (.deref base) r mid t path)
    (ih : BaseFound run scope ctx st alloc fst base) :
    Found run scope ctx alloc mid fst (.deref base) r t path := by
  obtain ⟨low, typed, resolved⟩ := h
  have bits := inv.runOk.bits
  obtain ⟨⟨code₁, loc₁, ty₁⟩, a₁, baseOk, rest⟩ := by simpa only [resolvePlace, M.bind_ok] using low
  simp only [Core.Place.resolve] at resolved
  split at resolved <;> (try split at resolved) <;>
    simp only [Option.some.injEq, reduceCtorEq] at resolved
  rename_i bp hb _ target' hv; subst resolved
  simp only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] at typed
  obtain ⟨t₁, tb, typed⟩ := typed
  obtain ⟨rfl, ⟨fst₁, fb⟩, -⟩ := ih ⟨baseOk, tb, hb⟩
  have inv₁ := fb.fresh.inv inv
  cases ty₁ <;> (try simp only [M.refuse_ok] at rest)
  rename_i ex target
  obtain rfl : target = t := by simp only [pure, Except.pure, Except.ok.injEq] at typed; exact typed
  have wderef : ∀ {p : Path}, (ex = true → RootWritable run scope p) →
      Check.placeWritable ctx (.deref base) = .ok true → RootWritable run scope p := fun wr w =>
    wr (by simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure] at w
           obtain ⟨_, ⟨⟩, w⟩ := w; exact Except.ok.inj w)
  cases loc₁ <;> (try simp only [M.refuse_ok] at rest)
  case slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
    obtain ⟨sel, c, hc, cplace, cty⟩ := fb.at_; simp only [cellPlaceOf, Option.some.injEq] at cplace
    obtain ⟨-, w, hw, slot⟩ := by
      simpa only [Holds, ← cplace, cty, wordOf] using
        inv.rootHolds hc (by rw [← hv]; rcases bp with ⟨r₀, s₀⟩; dsimp at sel; subst sel; rfl)
    obtain ⟨home, hh, rfl, wr, rfl⟩ := refTarget hw
    have inN : n ∈ c.slots := by simp only [Cell.slots, ← cplace, List.mem_singleton]
    refine ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, inv₁.derefAt hh ?_ (inv.refSlot hc inN
      (by simp only [Cell.isRef, cty])), by simpa only [locSlots] using fb.below⟩, wderef wr⟩
    rw [fb.fresh.slots n (inv.allocated.slots n
      (List.mem_flatMap.2 ⟨c, List.mem_of_getElem? (cellAt_index hc).2, inN⟩)).1, slot]
  case mem a o =>
    obtain ⟨t', a₂, ⟨rfl, rfl⟩, rfl, rfl⟩ := by simpa only [M.bind_ok, freshSlot_ok] using rest
    obtain ⟨home₁, hh₁, homeTy, addr, -, -⟩ := fb.at_
    obtain ⟨fits, v₁, get, bytes, enc, read⟩ := inv₁.pathValue hh₁
    obtain rfl := Option.some.inj (hv.symm.trans get); simp only [homeTy] at enc fits
    obtain ⟨w, hw, rfl⟩ := by simpa only [Ty.encodeIn, Option.map_eq_some_iff] using enc
    obtain ⟨home, hh, rfl, wr, rfl⟩ := refTarget hw
    have size8 : Ty.size width (.ref ex home.ty) = 8 := by
      simp only [Ty.size, Ty.shape, Width.bytes, bits]
    rw [size8] at fits addr
    have at_ : effectiveAddr (fst₁.frame.slots a) o = home₁.addr := by
      rw [effectiveAddr_of_fits (size := 8) (by omega) (by rw [addr (by omega)]; omega),
        addr (by omega)]
    have readable := inv₁.homeReadable hh₁; rw [homeTy, size8] at readable
    have grows := (grows_resolvePlace _ _ _ _ _ baseOk).slots; have temp := inv.allocated.temp grows
    refine ⟨rfl, ⟨_, fb.reach.seq (Reaches.load (dst := a₁.nextSlot) (width := .w8) at_ readable),
      fb.fresh.trans (OnlyFresh.set grows _),
      ((OnlyFresh.set (alloc := alloc) grows _).inv inv₁).derefAt hh ?_
        (fun c hc ht => absurd ht (temp.1 c hc)),
      fun m hm => by simp only [locSlots, List.mem_singleton] at hm; subst hm
                     exact ⟨Nat.lt_succ_self _, temp.2⟩⟩, wderef wr⟩
    · rw [Memory.natBytes_length, show width.bytes = Flat.Width.w8.bytes by
        simp only [Flat.Width.bytes, Width.bytes, bits]] at read
      simp [readNat_eq_bytesToNat, read, Layout.bytesToNat_natBytes]
      apply BitVec.eq_of_toNat_eq; simp [bits, Flat.Width.bytes]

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
  obtain ⟨⟨code₁, loc₁, ty₁⟩, a₁, baseOk, ⟨icode, iop⟩, a₂, idxOk, rest⟩ := lowered
  simp only [Core.Place.resolve] at resolved; split at resolved
  case h_2 => simp at resolved
  rename_i bp iv hb hi
  simp only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] at typed
  obtain ⟨_, -, t₁, tb, typed⟩ := typed
  obtain ⟨rfl, ⟨fst₁, fb⟩, wb⟩ := ih ⟨baseOk, tb, hb⟩
  have g₁ := grows_resolvePlace _ _ _ _ _ baseOk
  have g₂ := grows_atomOperand _ _ _ _ _ idxOk
  rw [sw] at hi
  have inv₁ := (fb.fresh.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fuel, fst₂, exec₂, fresh₂, iopv⟩ := atomOperand_word inv₁ idxOk (Atom.evalScalar_eval hi)
  rw [Scalar.word_of_ne (by decide)] at iopv
  have iopBelow : ∀ k, iop = .slot k → k < a₂.nextSlot := fun k hk => by
    subst hk; exact atomOperand_below inv₁ idxOk
  have fresh := fb.fresh.trans (fresh₂.mono g₁.slots)
  -- the element's address is the base's in slot `a`, at `B` past the offset, plus the index
  -- times the element's size
  have index : ∀ {elem : Ty} {path' : Path} {w : Bool} (a o B : Nat) {acode tSlot a₃},
      a < a₁.nextSlot →
      indexAddr (.slot a) iop (Ty.size width elem) a₂ = .ok ((acode, tSlot), a₃) →
      (0 < Ty.size width elem → (fst₁.frame.slots a).toNat + o = B) →
      fst₁.frame.slots a + BitVec.ofNat width.bits o = BitVec.ofNat width.bits B →
      homeIn run scope path' = some ⟨B + iv * Ty.size width elem, elem, w⟩ →
      ∃ fst₃, PlaceFound run scope alloc a₃
        ⟨seqs [code₁, icode, acode], .mem tSlot o, elem⟩ fst fst₃ path' := by
    intro elem path' w a o B acode tSlot a₃ aBelow addrOk hB word newHome
    have fits := (inv.pathValue newHome).1; simp only at fits
    obtain ⟨ge, lt, fst₃, reach₃, fresh₃, value⟩ := indexAddr_reaches (ctx := run.flat) fst₂ addrOk
      fun k hk => hk.elim (fun h => by cases h; exact Nat.lt_of_lt_of_le aBelow g₂.slots)
        (iopBelow k)
    rw [Operand.eval_slot, fresh₂.slots a aBelow, iopv] at value
    have tmp := inv.allocated.temp (Nat.le_trans (g₁.trans g₂).slots ge)
    refine ⟨fst₃, Reaches.seqs_cons fb.reach (Reaches.seqs_cons ⟨fuel, exec₂⟩ reach₃),
      fresh.trans (fresh₃.mono (g₁.trans g₂).slots), ⟨_, newHome, rfl, fun pos => ?_, ?_,
      fun c hc ht => absurd ht (tmp.1 c hc)⟩, fun m hm => by
        simp only [locSlots, List.mem_singleton] at hm; subst hm; exact ⟨lt, tmp.2⟩⟩
    · simp only at pos ⊢; have := hB pos
      simp only [value, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod,
        Nat.add_mod_mod]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [value, BitVec.ofNat_add, ← word, BitVec.ofNat_mul]; ac_rfl
  cases ty₁ <;> cases loc₁ <;> simp only [M.refuse_ok] at rest
  case arr.mem elem n a o =>
    simp only [pure, Except.pure, Except.ok.injEq] at rest typed; subst typed
    obtain ⟨home, hh, homeTy, addr, word, refs⟩ := fb.at_
    obtain ⟨-, v, get, bytes, enc, -⟩ := inv.pathValue hh
    cases v <;> simp only [homeTy, Ty.encodeIn, reduceCtorEq] at enc; rename_i elems
    have len : elems.length = n := by split at enc; exact ‹elems.length = n›; cases enc
    simp only [get] at resolved
    split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved; subst resolved
    have sel : selAddr width home.ty home.addr [iv] =
        some (home.addr + iv * Ty.size width elem, elem) := by
      simp [homeTy, selAddr, show iv < n by omega]
    have within := selAddr_within width _ _ _ _ _ sel
    have wb' : Check.placeWritable ctx (.index base i) = .ok true → RootWritable run scope bp :=
      fun w => by simp only [Check.placeWritable, tb, except_bind_ok] at w
                  obtain ⟨_, ⟨⟩, w⟩ := w; exact wb w
    rw [sw] at rest; split at rest
    · next ty v =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
      obtain rfl : v = iv := by
        have hev := Atom.evalScalar_eval hi; simp only [Atom.eval] at hev
        split at hev <;> cases hev; rfl
      refine ⟨rfl, ⟨fst₁, fb.reach, fb.fresh, ⟨⟨home.addr + v * Ty.size width elem, elem,
        home.writable⟩, by simp [homeIn_snoc hh, sel], rfl,
        fun pos => by simp only at within pos; rw [← Nat.add_assoc, addr (by rw [← homeTy]; omega)],
        by rw [BitVec.ofNat_add home.addr, ← word, BitVec.ofNat_add]; ac_rfl, refs⟩,
        fun m hm => ⟨Nat.lt_of_lt_of_le (fb.below m (by simpa [locSlots] using hm)).1 g₂.slots,
          (fb.below m (by simpa [locSlots] using hm)).2⟩⟩, wb'⟩
    · obtain ⟨⟨acode, tSlot⟩, a₃, addrOk, rest⟩ := by simpa only [M.bind_ok] using rest
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
      exact ⟨rfl, index (w := home.writable) a o home.addr (fb.below a (by simp [locSlots])).1
        addrOk (fun _ => addr (by rw [← homeTy]; omega)) word (by simp [homeIn_snoc hh, sel]), wb'⟩
  case slice.pair ex elem f =>
    simp only [pure, Except.pure, Except.ok.injEq, M.bind_ok] at rest typed; subst typed
    obtain ⟨⟨acode, tSlot⟩, a₃, addrOk, rest⟩ := rest; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 rest
    rw [sw] at addrOk; obtain ⟨sel, c, hc, cplace, cty⟩ := fb.at_
    simp only [cellPlaceOf, Option.some.injEq] at cplace
    cases hv : st.get bp with | none => simp [hv] at resolved | some v =>
    have holds := inv.rootHolds hc
      (by rw [← hv]; rcases bp with ⟨r₀, s₀⟩; dsimp at sel; subst sel; rfl)
    cases v <;> simp only [Holds, ← cplace, cty] at holds
    obtain ⟨home, count, hh, homeTy, inside, hw, -, slotF, -⟩ := holds; rename_i array start len
    simp only [hv] at resolved
    split at resolved <;> simp only [reduceCtorEq, Option.some.injEq] at resolved; subst resolved
    have sel : selAddr width home.ty home.addr [start + iv] =
        some (home.addr + (start + iv) * Ty.size width elem, elem) := by
      simp [homeTy, selAddr, show start + iv < count by omega]
    have newHome : homeIn run scope { array with sel := array.sel ++ [start + iv] } =
        some ⟨home.addr + start * Ty.size width elem + iv * Ty.size width elem, elem,
          home.writable⟩ := by simp [homeIn_snoc hh, sel, Nat.add_mul, Nat.add_assoc]
    have fits := (inv.pathValue newHome).1
    have fBelow : f < alloc.nextSlot := (inv.allocated.slots f (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc).2, by simp [Cell.slots, ← cplace]⟩)).1
    refine ⟨rfl, index f 0 _ (Nat.lt_of_lt_of_le fBelow g₁.slots) addrOk (fun _ => by
      simp only at fits; rw [fb.fresh.slots f fBelow, slotF, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; rfl)
      (by simp [fb.fresh.slots f fBelow, slotF]) newHome, fun w => by
      obtain ⟨_, _, hc', -⟩ := homeIn_cell hh
      simp only [Check.placeWritable, tb, except_bind_ok, pure, Except.pure, Except.ok.injEq] at w
      obtain ⟨_, ⟨⟩, w⟩ := w; dsimp only at w; cases w
      simp only [Bool.not_true, Bool.false_or] at hw; exact ⟨_, hc', hw⟩⟩

/-- The code of a resolved place leaves the place where its location says, from related states
and a checker's context that describes the scope, by induction over the place. -/
theorem resolvePlace_found (inv : Inv run scope alloc st fst) (agrees : Agrees scope ctx) :
    ∀ p : Core.Place, BaseFound run scope ctx st alloc fst p
  | .var _, _, _, _, _, h => found_var inv agrees h
  | .field base _, _, _, _, _, h => found_field inv h (resolvePlace_found inv agrees base)
  | .index base _, _, _, _, _, h => found_index inv h (resolvePlace_found inv agrees base)
  | .deref base, _, _, _, _, h => found_deref inv h (resolvePlace_found inv agrees base)

end found

/-- A term on a place resolves the place after its tick as `resolvePlace_found` says, when Core
resolves it before the tick. -/
theorem Before.placeFound {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {e : Exp} {st : State} {fst : Flat.State width.bits}
    (before : Before run low chk e st fst) {p : Core.Place} {r : Resolved} {mid : Alloc}
    {t : Ty} {path : Path} (lowered : resolvePlace low.scope p low.before = .ok (r, mid))
    (typed : Check.placeTy chk.ctx p = .ok t) (resolved : p.resolve run.core.width st = some path) :
    Found run low.scope chk.ctx low.before mid { fst with cost := fst.cost + 1 } p r t path :=
  resolvePlace_found (before.inv.tick) before.agrees p ⟨lowered, typed, by
    rw [before.inv.runOk.coreWidth] at resolved; rw [before.inv.scopeWidth]
    exact (Core.Place.resolve_addSteps _ st 1 p).trans resolved⟩

/-- A cell of an array type holds the array's elements, as many as its type says. -/
theorem Holds.arr {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {elem : Ty} {n : Nat} {place : Place} {writable : Bool} {v : Val}
    (holds : Holds width homeOf fst ⟨.arr elem n, place, writable⟩ v) :
    ∃ elems, v = .agg elems ∧ elems.length = n := by
  cases place with
  | none => cases holds.1
  | pair _ => simp only [Holds] at holds
  | slot _ => obtain ⟨-, w, hw, -⟩ := holds; cases v <;> simp only [wordOf, reduceCtorEq] at hw
  | mem _ =>
    obtain ⟨bytes, enc, -⟩ := holds
    cases v with
    | agg elems =>
      simp only [Ty.encodeIn] at enc
      split at enc
      · exact ⟨elems, rfl, ‹_›⟩
      · cases enc
    | _ => simp only [Ty.encodeIn, reduceCtorEq] at enc

/-- A cell of a slice type holds a slice in its pair of slots. -/
theorem Holds.slice {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {ex : Bool} {elem : Ty} {place : Place} {writable : Bool}
    {v : Val} (holds : Holds width homeOf fst ⟨.slice ex elem, place, writable⟩ v) :
    ∃ f array start len, place = .pair f ∧ v = .slice array start len ∧
      SliceHolds width homeOf fst f ex elem array start len := by
  cases place with
  | none => cases holds.1
  | slot _ => obtain ⟨-, w, hw, -⟩ := holds; cases v <;> simp only [wordOf, reduceCtorEq] at hw
  | pair f =>
    cases v with
    | slice array start len => exact ⟨f, array, start, len, rfl, rfl, holds⟩
    | _ => simp only [Holds] at holds
  | mem _ =>
    obtain ⟨bytes, enc, -⟩ := holds
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at enc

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
    obtain rfl := Option.some.inj (get.symm.trans get')
    have len := Ty.encodeIn_length width _ _ _ _ enc; simp only at len
    refine ⟨⟨bytes, enc, fun pos => ?_, ?_, ?_⟩, fun n hn => ?_, by simp [Loc.src],
      fun t o' h => ?_⟩
    · have := (inv.pathValue hh).1; rw [addr (by omega)]; omega
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · simp [zero, Memory.readable]
      · rw [addr (by omega), len]; exact inv.homeReadable hh
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
      · rw [addr (by omega)]; exact read
    · exact (below n (by simp only [Loc.src, srcSlots] at hn; simp [locSlots, hn])).1
    · cases h; exact ⟨path, home, hh, rfl, addr⟩
  | _ =>
    obtain ⟨sel, c, hc, place, rfl⟩ := at_
    have holds := inv.rootHolds hc (by cases path; dsimp at sel; subst sel; exact get)
    simp only [cellPlaceOf, Option.some.injEq] at place
    refine ⟨?_,
      fun n hn => (below n (by simp only [Loc.src, srcSlots] at hn; simp [locSlots, hn])).1,
      fun f hf => ?_, fun _ _ h => by simp only [Loc.src, reduceCtorEq] at h⟩
    · simpa [Loc.src, SrcAt, Holds, ← place] using holds
    · revert hf; simp only [Loc.src, Src.pair.injEq, reduceCtorEq, false_implies]
      try (intro hf; subst hf; exact ⟨c, List.mem_of_getElem? (cellAt_index hc).2,
        by simp [Cell.slots, ← place], by simp [Cell.slots, ← place]⟩)

/-- Reading a place copies the value at its path, which the resolved place's code leaves where
its location says, to the destination. -/
theorem read_sim (width : Width) (p : Core.Place) : ExpSim width (.read p) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered; simp only [lowerExp_read, M.bind_ok, M.pure_ok] at lowered
  obtain ⟨r, mid, rOk, copyCode, after, copyOk, lowCode, rfl⟩ := lowered
  have typed := before.typed
  simp only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] at typed
  obtain ⟨t, typedP, chkTy⟩ := typed
  simp only [Exp.eval] at eval
  split at eval <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at eval
  obtain ⟨v, hget, rfl⟩ := eval
  obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := before.placeFound rOk typedP ‹_›
  have src := found.at_.srcOk (found.fresh.inv (before.inv.tick)) found.below hget
  rw [← lowCode]
  refine before.storesCharged chkTy.symm found.fresh ⟨grows_resolvePlace _ _ _ _ _ rOk,
    grows_copy _ _ _ _ _ _ _ copyOk⟩ (fun unit => (unit ▸ src.holds).unit) fun ready => ?_
  rw [before.inv.scopeWidth] at copyOk
  obtain ⟨fst₂, charged, le, reach, stored⟩ :=
    copy_stored (ctx := run.flat) (src.copyReady ready) copyOk
  exact ⟨fst₂, charged, by omega, found.reach.seq reach, stored⟩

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
    obtain rfl := Option.some.inj (get.symm.trans get')
    exact ⟨_, rfl, holds, fun _ h => nomatch h⟩
  | none | slot _ | pair _ =>
    obtain ⟨sel, c, hc, place, rfl⟩ := at_
    refine ⟨c, rfl, inv.rootHolds hc (by rw [← get]; cases path; dsimp at sel; subst sel; rfl),
      fun n h => by rw [h] at place; cases place <;> rfl⟩

/-- The length of an array or slice place is a number put at the destination: the array's
length as an immediate, or a slice's length from its second slot. -/
theorem len_sim (width : Width) (p : Core.Place) : ExpSim width (.len p) := by
  intro run low chk st fst out before eval
  obtain ⟨r, mid, rOk, rest⟩ := by
    simpa only [lowerExp_len, lowerLen, M.bind_ok] using before.lowered
  obtain ⟨t, typedP, chkTy⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  have bits := before.inv.runOk.bits
  simp only [Exp.eval] at eval; split at eval
  case h_2 => simp at eval
  rename_i path hres
  cases hget : st.get path with
  | none => simp [hget] at eval
  | some v =>
  obtain ⟨rfl, ⟨fst₁, found⟩, -⟩ := before.placeFound rOk typedP hres
  obtain ⟨c, cty, holds, pairLoc⟩ := found.at_.holds before.inv hget
  -- the length's code copies a word that holds it
  have copied : ∀ {code : Flat.Stmt} (op : Flat.Operand) (n : Nat),
      copy low.scope.width .usize (.word op) low.dest mid = .ok (code, low.after) →
      seqs [.tick 1, code] = low.code → chk.ty = some .usize → n < 2 ^ width.bits →
      (∀ k, op = .slot k → k < mid.nextSlot) →
      op.eval { fst with cost := fst.cost + 1 }.frame = BitVec.ofNat width.bits n →
      out = .value (.usize n) st.tick →
      ∃ fuel, Finish run low.scope low.before chk.ty low.dest fst out
        (Flat.exec run.flat fuel low.code fst) := by
    rintro code op n copyOk lowCode tyU lt below opEval rfl
    rw [← lowCode]
    refine before.stores tyU (OnlyFresh.refl _ _) ⟨grows_resolvePlace _ _ _ _ _ rOk,
      grows_copy _ _ _ _ _ _ _ copyOk⟩ (by simp) fun ready => ?_
    rw [before.inv.scopeWidth] at copyOk
    exact copy_stored_flat (ctx := run.flat) ((⟨show SrcAt _ _ _ _ (.word op) from
      ⟨by simp [Ty.admits, Scalar.size, lt], n, rfl, opEval⟩, fun k hk => by
        cases op <;> simp only [srcSlots, List.not_mem_nil, List.mem_singleton] at hk
        subst hk; exact below k rfl, by simp, by simp⟩ :
      SrcOk run low.scope mid { fst with cost := fst.cost + 1 } .usize (.usize n)
        (.word op)).copyReady ready) copyOk (by simp)
  rcases r with ⟨code, loc, ty⟩; rcases c with ⟨cty', place, writable⟩
  simp only at rest cty pairLoc holds; subst cty
  cases cty' <;> (try simp only [M.refuse_ok] at rest)
  case arr elem n =>
    split at rest
    · simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
    rename_i small
    obtain ⟨code', after, copyOk, lowCode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
    replace chkTy : some Ty.usize = chk.ty := by
      simp only at chkTy; split at chkTy
      · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at chkTy
      · simpa only [pure, Except.pure, Except.ok.injEq] using chkTy
    obtain ⟨elems, rfl, len⟩ := holds.arr
    simp only [hget, Option.some.injEq] at eval; rw [before.inv.scopeWidth] at small
    exact copied (.imm n) n copyOk lowCode chkTy.symm (by omega) (by simp) (by simp)
      (by rw [← len, eval])
  case slice ex elem =>
    cases loc <;> simp only [M.refuse_ok] at rest; rename_i f
    obtain ⟨code', after, copyOk, lowCode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
    simp only [pure, Except.pure, Except.ok.injEq] at chkTy
    obtain ⟨g, _, _, len, place, rfl, _, _, -, -, -, -, lt, -, slotLen⟩ := holds.slice
    obtain rfl := (Loc.pair.inj (pairLoc g place)).symm
    simp only [hget, Option.some.injEq] at eval
    exact copied (.slot (g + 1)) len copyOk lowCode chkTy.symm lt
      (fun k hk => by cases hk; exact (found.below (g + 1) (by simp [locSlots])).1)
      (by simpa using slotLen) eval.symm

/-! ## Borrows -/

/-- A place whose root cell may be written has a home that may be written. -/
theorem RootWritable.home {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : RootWritable run scope path) (hh : homeIn run scope path = some home) :
    home.writable = true := by
  obtain ⟨_, _, hc', -⟩ := homeIn_cell hh; obtain ⟨c, hc, w⟩ := h
  rw [hc] at hc'; cases Option.some.inj hc'; exact w

/-- A place the checker accepts as written may be written. -/
theorem expectWritable_ok {ctx : Check.Ctx} {p : Core.Place} {what : String} {u : Unit}
    (h : Check.expectWritable ctx p what = .ok u) : Check.placeWritable ctx p = .ok true := by
  unfold Check.expectWritable at h
  cases hw : Check.placeWritable ctx p <;> (try rename_i b; cases b) <;>
    simp only [hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  rfl

/-- The checker's test that a place may be written when `ex` holds passes, and so does what
follows it. -/
theorem expectWritableIf_ok {ctx : Check.Ctx} {p : Core.Place} {what : String} {ex : Bool}
    {α : Type} {k : Except String α} {r : α}
    (h : (if ex = true then Check.expectWritable ctx p what >>= fun _ => k else k) = .ok r) :
    (ex = true → Check.placeWritable ctx p = .ok true) ∧ k = .ok r := by
  cases ex <;> simp only [Bool.false_eq_true, ↓reduceIte, except_bind_ok] at h
  · exact ⟨nofun, h⟩
  · obtain ⟨u, ok, rest⟩ := h; exact ⟨fun _ => expectWritable_ok ok, rest⟩

/-- A reference's code does not depend on whether it is exclusive. -/
theorem toDest_ref {width : Width} (e e' : Bool) (t : Ty) (dest : Dest)
    (make : Nat → Flat.Stmt) :
    toDest width (.ref e t) dest make = toDest width (.ref e' t) dest make := by
  cases dest <;> rfl

/-- A borrow puts the address of its place's home at the destination: the address slot of the
resolved place plus its offset. -/
theorem borrow_sim (width : Width) (exclusive : Bool) (p : Core.Place) :
    ExpSim width (.borrow exclusive p) := by
  intro run low chk st fst out before eval
  obtain ⟨r, mid, rOk, rest⟩ := by
    simpa only [lowerExp_borrow, lowerBorrow, M.bind_ok] using before.lowered
  obtain ⟨t, typedP, checks⟩ := by simpa only [Check.typeOf, except_bind_ok] using before.typed
  obtain ⟨wr, rest'⟩ := expectWritableIf_ok checks
  have chkTy : chk.ty = some (.ref exclusive t) := by
    split at rest' <;> simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind, reduceCtorEq, Except.ok.injEq] at rest'; exact rest'.symm
  obtain ⟨path, hres, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  obtain ⟨rfl, ⟨fst₁, found⟩, writable⟩ := before.placeFound rOk typedP hres
  rcases r with ⟨code, loc, ty⟩
  cases loc <;> simp only [M.refuse_ok] at rest; rename_i a o
  obtain ⟨c, after, cOk, lowCode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using rest
  obtain ⟨home, hh, homeTy, -, word, -⟩ := found.at_
  rw [← lowCode]
  refine before.stores chkTy found.fresh ⟨grows_resolvePlace _ _ _ _ _ rOk,
    grows_toDest _ _ _ _ _ _ _ cOk⟩ (by simp) fun ready => ?_
  rw [before.inv.scopeWidth, toDest_ref false exclusive] at cOk
  obtain ⟨fst₂, reach, stored⟩ := toDest_stored (word := home.addr) (v := .ref path) ready rfl
    (by cases exclusive <;> simp [wordOf, refAddr, hh, homeTy]; exact (writable (wr rfl)).home hh)
    (fun t => by simpa [Flat.BinOp.eval, word] using Reaches.bin fst₁ t .add (.slot a) (.imm o)) cOk
  exact ⟨fst₂, found.reach.seq reach, stored⟩

/-- A double borrow puts the addresses of its two places' homes at the destination, as the two
words of a pair, each the address slot of its resolved place plus its offset. -/
theorem borrow2_sim (width : Width) (p q : Core.Place) : ExpSim width (.borrow2 p q) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered; simp only [lowerExp_borrow2, lowerBorrow2, M.bind_ok] at lowered
  obtain ⟨rp, m₁, pOk, rq, m₂, qOk, rest⟩ := lowered
  obtain ⟨tp, typedP, tq, typedQ, u₁, wp, u₂, wq, rest'⟩ := by
    simpa only [Check.typeOf, except_bind_ok] using before.typed
  have chkTy : chk.ty = some (.pair (.ref true tp) (.ref true tq)) := by
    split at rest' <;> simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind, reduceCtorEq, Except.ok.injEq] at rest'; exact rest'.symm
  have bits := before.inv.runOk.bits
  simp only [Exp.eval] at eval; split at eval; case h_2 => simp at eval
  rename_i pp qp hp hq
  split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval; subst eval
  have g₁ := grows_resolvePlace _ _ _ _ _ pOk; have g₂ := grows_resolvePlace _ _ _ _ _ qOk
  obtain ⟨rfl, ⟨fst₁, fP⟩, writP⟩ := before.placeFound pOk typedP hp
  have inv₁ := (fP.fresh.inv (before.inv.tick)).realloc (before.inv.allocated.grow g₁)
  obtain ⟨rfl, ⟨fst₂, fQ⟩, writQ⟩ := resolvePlace_found inv₁ before.agrees q ⟨qOk, typedQ, by
    rw [before.inv.runOk.coreWidth] at hq; rw [before.inv.scopeWidth]
    exact (Core.Place.resolve_addSteps _ st 1 q).trans hq⟩
  rcases rp with ⟨cp, lp, tp'⟩; rcases rq with ⟨cq, lq, tq'⟩
  cases lp <;> cases lq <;> simp only [M.refuse_ok] at rest; rename_i a o b o'
  obtain ⟨hP, hhP, homeP, -, wordP, -⟩ := fP.at_; obtain ⟨hQ, hhQ, homeQ, -, wordQ, -⟩ := fQ.at_
  have bBelow : b < m₂.nextSlot := (fQ.below b (by simp [locSlots])).1
  rw [← fQ.fresh.slots a (fP.below a (by simp [locSlots])).1] at wordP
  have fresh := fP.fresh.trans (fQ.fresh.mono g₁.slots)
  have encoded : Ty.encodeIn width (homeIn run low.scope) (.pair (.ref true tp') (.ref true tq'))
      (.agg [.ref pp, .ref qp]) =
      some (Memory.natBytes hP.addr 8 ++ Memory.natBytes hQ.addr 8) := by
    have b8 : width.bytes = 8 := by simp only [Width.bytes, bits]
    simp only [Ty.encodeIn, TyList.encodeFieldsIn, refAddr, hhP, hhQ, homeP, homeQ, b8, Ty.align,
      Ty.size, Ty.shape, Layout.roundUp, Layout.structShape, Layout.fieldsEnd, Layout.maxAlign,
      TyList.shapes, Layout.zeros, (writP (expectWritable_ok wp)).home hhP,
      (writQ (expectWritable_ok wq)).home hhQ, Bool.or_true]; rfl
  have size16 : Ty.size width (.pair (.ref true tp') (.ref true tq')) = 16 := by
    have := Ty.encodeIn_length width _ _ _ _ encoded; simpa using this.symm
  cases hd : low.dest with
  | none =>
    obtain ⟨lowCode, rfl⟩ := by simpa only [hd, M.pure_ok] using rest
    rw [← lowCode, ← hd]
    exact before.stores (v := .agg [.ref pp, .ref qp]) chkTy fresh ⟨g₁.trans g₂, .refl _⟩ (by simp)
      fun _ => ⟨_, Reaches.seqs_cons fP.reach fQ.reach, hd ▸ OnlyFresh.refl _ _⟩
  | mem d e =>
    simp only [hd, memDest, M.bind_ok, M.pure_ok, freshSlot_ok] at rest
    obtain ⟨_, _, ⟨rfl, rfl⟩, t, a₁, ⟨rfl, rfl⟩, u, a₂, ⟨rfl, rfl⟩, lowCode, lowAfter⟩ := rest
    rw [← lowCode, ← hd]
    refine before.stores (v := .agg [.ref pp, .ref qp]) chkTy fresh ⟨g₁.trans g₂,
      by rw [← lowAfter]; constructor <;> simp; omega⟩ (by simp) fun ready => ?_
    rw [hd] at ready ⊢
    obtain ⟨room, writable⟩ := DestOk.room ready (by rw [size16]; omega)
    rw [size16] at room writable
    have dt : d ≠ m₂.nextSlot ∧ d ≠ m₂.nextSlot + 1 := by
      have := ready.dest.reads d (by simp [destReads]); omega
    have at₁ : effectiveAddr (fst₂.frame.slots d) e = (fst₂.frame.slots d).toNat + e :=
      effectiveAddr_of_fits (size := 16) (by omega) room
    have at₂ : effectiveAddr (fst₂.frame.slots d) (e + 8) = (fst₂.frame.slots d).toNat + e + 8 := by
      rw [effectiveAddr_of_fits (size := 8) (by omega) (by omega)]; omega
    have reach := Reaches.seqs_cons fP.reach (Reaches.seqs_cons fQ.reach
      (Reaches.seqs_cons (Reaches.bin fst₂ m₂.nextSlot .add (.slot a) (.imm o))
      (Reaches.seqs_cons (Reaches.bin _ (m₂.nextSlot + 1) .add (.slot b) (.imm o'))
      (Reaches.seqs_cons (ss := [_]) (Reaches.store (width := .w8) (base := .slot d) (offset := e)
        (src := .slot m₂.nextSlot) (by simpa [Frame.set_slots, dt] using at₁)
        (by simpa only [Frame.set_slots, Flat.Width.bytes, Nat.add_zero] using
          writable_within writable (start := 0) (len := 8) (by omega)))
      (Reaches.store (width := .w8) (base := .slot d) (offset := e + 8)
        (src := .slot (m₂.nextSlot + 1)) (by simpa [Frame.set_slots, dt] using at₂)
        (by simpa only [Frame.set_slots, Memory.writeNat, writable_writeBytes, Flat.Width.bytes]
          using writable_within writable (start := 8) (len := 8) (by omega)))))))
    refine ⟨_, reach, _, encoded,
      fun n lt => by simp [Frame.set_slots, show n ≠ m₂.nextSlot ∧ n ≠ m₂.nextSlot + 1 by omega],
      rfl, ?_, rfl, rfl⟩
    simp only [Frame.set_slots, Operand.eval_slot, ↓reduceIte, Memory.writeNat, at₁,
      show m₂.nextSlot ≠ m₂.nextSlot + 1 by omega, show b ≠ m₂.nextSlot by omega, Flat.Width.bytes,
      Flat.BinOp.eval, Operand.eval_imm, wordP, wordQ, ← writeBytes_append, Memory.natBytes_length]
    have cut : ∀ x, Memory.natBytes (x % 2 ^ width.bits) 8 = Memory.natBytes x 8 := fun x => by
      rw [bits]; exact natBytes_mod x 8 (by omega)
    simp only [BitVec.toNat_ofNat, cut]
  | slot _ | pair _ => simp [hd, memDest, M.bind_ok] at rest

/-! ## Slices -/

/-- A move reaches the state with the moved word in its slot. -/
theorem Reaches.mov_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} {dst : Nat}
    {src : Flat.Operand} {v : Word w} (h : src.eval st.frame = v) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst v } :=
  h ▸ Reaches.mov st dst src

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

/-- What the code of a slice's base address leaves: the base slot, allocated before `m`, holds
the address of the element the base starts from, in an array that has a home, and the bounds lie
inside the array. Proof-only evidence. -/
structure SliceBase {width : Width} (run : Run width) (scope : Scope) (m : Alloc)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (a : SliceArgs) : Prop where
  /-- the base slot was allocated before -/
  below : a.base < m.nextSlot
  /-- the array has a home of an array type, which may be written when the slice is exclusive -/
  home : homeIn run scope a.array = some a.home ∧ a.home.ty = .arr elem a.count ∧
    (!ex || a.home.writable) = true
  /-- the base slot holds the address of the element the base starts from -/
  baseVal : fst.frame.slots a.base =
    BitVec.ofNat width.bits (a.home.addr + a.start * elem.size width)
  /-- the bounds are in order and inside the array -/
  inside : a.lo ≤ a.hi ∧ a.hi < 2 ^ width.bits ∧ a.start + a.hi ≤ a.count

/-- What the code of a slice needs after its base address: the destination may receive the
slice, the base is as `SliceBase` says, and the bounds' operands, whose slots were allocated
before, hold the bounds. Proof-only evidence. -/
structure SliceTail {width : Width} (run : Run width) (scope : Scope) (m : Alloc) (st : State)
    (fst : Flat.State width.bits) (ex : Bool) (elem : Ty) (dest : Dest) (a : SliceArgs) : Prop where
  /-- the destination may receive the slice -/
  ready : StoreReady run scope m st fst (.slice ex elem) dest
  /-- the base slot holds the base address -/
  base : SliceBase run scope m fst ex elem a
  /-- the bounds' slots, if any, were allocated before -/
  below : ∀ k, (a.lop = .slot k ∨ a.hop = .slot k) → k < m.nextSlot
  /-- the bounds' operands hold the bounds -/
  bounds : a.lop.eval fst.frame = BitVec.ofNat width.bits a.lo ∧
    a.hop.eval fst.frame = BitVec.ofNat width.bits a.hi

/-- The code after a slice's base address stores the slice from the lower bound to the upper
one at the destination: the address of its first element by `indexAddr`, its length, the two in
fresh slots, and their copy. -/
theorem SliceTail.stored {width : Width} {run : Run width} {scope : Scope} {m m₅ after : Alloc}
    {st : State} {fst : Flat.State width.bits} {ex : Bool} {elem : Ty} {dest : Dest}
    {a : SliceArgs} {ac c3 : Flat.Stmt} {ptr : Nat}
    (tail : SliceTail run scope m st fst ex elem dest a)
    (acOk : indexAddr (.slot a.base) a.lop (elem.size width) m = .ok ((ac, ptr), m₅))
    (c3Ok : copy width (.slice false elem) (.pair (m₅.nextSlot + 1)) dest
      { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 } = .ok (c3, after)) :
    ∃ fst', Reaches run.flat (seqs [ac, .bin m₅.nextSlot .sub a.hop a.lop,
      .mov (m₅.nextSlot + 1) (.slot ptr), .mov (m₅.nextSlot + 1 + 1) (.slot m₅.nextSlot), c3])
      fst fst' ∧ Stored (homeIn run scope) m (.slice ex elem)
        (.slice a.array (a.start + a.lo) (a.hi - a.lo)) fst fst' dest := by
  obtain ⟨ready, ⟨baseBelow, ⟨hh, hty, hw⟩, baseVal, ⟨le, lt, inside⟩⟩, below, ⟨lv, hv⟩⟩ := tail
  have bits := ready.inv.runOk.bits
  obtain ⟨ge, ptrLt, fst₅, reach₅, fresh₅, ptrVal⟩ := indexAddr_reaches (ctx := run.flat) fst acOk
    (fun k hk => hk.elim (fun h => by cases h; exact baseBelow) fun h => below k (.inl h))
  have lv₅ := (fresh₅.operand fun k h => below k (.inl h)).trans lv
  have hv₅ := (fresh₅.operand fun k h => below k (.inr h)).trans hv
  have mBelow : m.nextSlot ≤ m₅.nextSlot := Nat.le_trans ge (Nat.le_of_lt ptrLt)
  let L := m₅.nextSlot
  have lenVal : Flat.BinOp.eval .sub (a.hop.eval fst₅.frame) (a.lop.eval fst₅.frame) =
      BitVec.ofNat width.bits (a.hi - a.lo) := by
    rw [lv₅, hv₅]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) le
  have ptrEq : fst₅.frame.slots ptr = BitVec.ofNat width.bits
      (a.home.addr + (a.start + a.lo) * elem.size width) := by
    rw [ptrVal, Operand.eval_slot, baseVal, lv, Nat.add_mul]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  let f₆ : Flat.State width.bits :=
    { fst₅ with frame := fst₅.frame.set L (BitVec.ofNat width.bits (a.hi - a.lo)) }
  let f₇ : Flat.State width.bits :=
    { f₆ with frame := f₆.frame.set (L + 1) (BitVec.ofNat width.bits
      (a.home.addr + (a.start + a.lo) * elem.size width)) }
  let f₈ : Flat.State width.bits :=
    { f₇ with frame := f₇.frame.set (L + 1 + 1) (BitVec.ofNat width.bits (a.hi - a.lo)) }
  obtain ⟨fst', reach, stored⟩ := copy_stored_flat (ctx := run.flat) (alloc := m) (fst := f₈)
    (ty := .slice ex elem) (mid := { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 })
    (v := .slice a.array (a.start + a.lo) (a.hi - a.lo)) (src := .pair (L + 1))
    { bits, grows := by simp only; omega
      holds := ⟨a.home, a.count, hh, hty, by omega, hw, by omega, by simp [f₈, f₇, Frame.set_slots],
        by simp [f₈, Frame.set_slots]⟩
      srcBelow := by simp [srcSlots, L]
      destBelow := fun n hn => by have := ready.dest.reads n hn; simp only; omega
      fits := ready.dest.fits
      room := fun _ _ h _ => by have := ready.dest.fits; subst h; simp [destFits] at this
      pairApart := fun f g hf hg => by
        cases hf; subst hg; have := (ready.dest.below (g + 1) (by simp [destSlots])).1; omega
      memApart := fun _ _ _ _ h => nomatch h } (by cases dest <;> exact c3Ok) (by simp)
  exact ⟨fst', Reaches.seqs_cons reach₅ (Reaches.seqs_cons (Reaches.bin_to lenVal)
    (Reaches.seqs_cons (Reaches.mov_to (by simp [Frame.set_slots, show ptr ≠ L by omega, L, ptrEq]))
    (Reaches.seqs_cons (Reaches.mov_to (by simp [Frame.set_slots])) reach))),
    Stored.prefix (fresh₅.trans ((OnlyFresh.set (by omega) _).trans
      ((OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _)))) ready.dest.reads stored⟩

/-- A slice of an array or slice place puts the address of its first element and its length in
the destination: the address of the array's or the slice's first element, then
`SliceTail.stored`. -/
theorem slice_sim (width : Width) (exclusive : Bool) (p : Core.Place) (lo hi : Atom) :
    ExpSim width (.slice exclusive p lo hi) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered; simp only [lowerExp_slice, lowerSlice, M.bind_ok] at lowered
  obtain ⟨r, m₁, rOk, ⟨c1, lop⟩, m₂, loOk, ⟨c2, hop⟩, m₃, hiOk, rest⟩ := lowered
  have typed := before.typed; simp only [Check.typeOf, except_bind_ok] at typed
  obtain ⟨_, -, _, -, t, typedP, checks⟩ := typed
  have bits := before.inv.runOk.bits
  simp only [Exp.eval] at eval; split at eval
  case h_2 => simp at eval
  rename_i path l h hres hl hh
  rw [before.inv.runOk.coreWidth] at hl hh
  -- the place, then the bounds
  have g₁ := grows_resolvePlace _ _ _ _ _ rOk
  have g₂ := grows_atomOperand _ _ _ _ _ loOk
  have g₃ := grows_atomOperand _ _ _ _ _ hiOk
  have inv₀ := before.inv.tick
  obtain ⟨rfl, ⟨fst₁, found⟩, writable⟩ := before.placeFound rOk typedP hres
  have inv₁ := (found.fresh.inv inv₀).realloc (inv₀.allocated.grow g₁)
  obtain ⟨fuelL, fst₂, execL, freshL, lv⟩ := atomOperand_word inv₁ loOk (Atom.evalScalar_eval hl)
  rw [Scalar.word_of_ne (by decide)] at lv
  have inv₂ := (freshL.inv inv₁).realloc (inv₀.allocated.grow (g₁.trans g₂))
  obtain ⟨fuelH, fst₃, execH, freshH, hv⟩ := atomOperand_word inv₂ hiOk (Atom.evalScalar_eval hh)
  rw [Scalar.word_of_ne (by decide)] at hv
  have hLt : h < 2 ^ width.bits := by
    simpa [Scalar.size] using inv₀.atom_lt (Atom.evalScalar_eval hh)
  have lBelow : ∀ k, lop = .slot k → k < m₂.nextSlot := by
    rintro k rfl; exact atomOperand_below inv₁ loOk
  have below₃ : ∀ k, (lop = .slot k ∨ hop = .slot k) → k < m₃.nextSlot := by
    rintro k (hk | rfl) <;> first
      | exact Nat.lt_of_lt_of_le (lBelow k hk) g₃.slots | exact atomOperand_below inv₂ hiOk
  have g₁₃ := (g₁.trans g₂).trans g₃
  have fresh₃ := found.fresh.trans ((freshL.mono g₁.slots).trans (freshH.mono (g₁.trans g₂).slots))
  -- the rest of the slice's code, from its base address
  have tail : ∀ {elem : Ty} {baseCode ac c3 : Flat.Stmt} {baseSlot ptr : Nat} {m₄ m₅ : Alloc}
      {fst₄ : Flat.State width.bits} {array : Path} {home : PathHome} {count start : Nat},
      indexAddr (.slot baseSlot) lop (elem.size low.scope.width) m₄ = .ok ((ac, ptr), m₅) →
      copy low.scope.width (.slice false elem) (.pair (m₅.nextSlot + 1)) low.dest
        { m₅ with nextSlot := m₅.nextSlot + 1 + 1 + 1 } = .ok (c3, low.after) →
      seqs [.tick 1, r.code, c1, c2, baseCode, ac, .bin m₅.nextSlot .sub hop lop,
        .mov (m₅.nextSlot + 1) (.slot ptr), .mov (m₅.nextSlot + 1 + 1) (.slot m₅.nextSlot), c3] =
        low.code →
      Reaches run.flat baseCode fst₃ fst₄ → OnlyFresh m₃ fst₃ fst₄ → Alloc.Grows m₃ m₄ →
      chk.ty = some (.slice exclusive elem) →
      out = .value (.slice array (start + l) (h - l)) st.tick →
      SliceBase run low.scope m₄ fst₄ exclusive elem
        ⟨baseSlot, lop, hop, l, h, array, home, count, start⟩ →
      ∃ fuel, Finish run low.scope low.before chk.ty low.dest fst out
        (Flat.exec run.flat fuel low.code fst) := by
    intro elem baseCode ac c3 baseSlot ptr m₄ m₅ fst₄ array home count start acOk c3Ok lowCode
      reach₄ fresh₄ g₄ chkTy outEq base
    subst outEq; rw [before.inv.scopeWidth] at acOk c3Ok
    have gI := grows_indexAddr (.slot baseSlot) lop (Ty.size width elem) _ _ _ acOk
    rw [← lowCode]
    refine before.stores chkTy (fresh₃.trans (fresh₄.mono g₁₃.slots)) ⟨g₁₃.trans g₄,
      gI.trans ((Alloc.Grows.bump m₅ (1 + 1 + 1)).trans (grows_copy _ _ _ _ _ _ _ c3Ok))⟩ (by simp)
      fun ready => ?_
    obtain ⟨fst', reachT, stored⟩ := SliceTail.stored
      (a := ⟨baseSlot, lop, hop, l, h, array, home, count, start⟩)
      { ready, base, below := fun k hk => Nat.lt_of_lt_of_le (below₃ k hk) g₄.slots
        bounds := ⟨(fresh₄.operand fun k hk => below₃ k (.inl hk)).trans
            ((freshH.operand lBelow).trans lv),
          (fresh₄.operand fun k hk => below₃ k (.inr hk)).trans hv⟩ } acOk c3Ok
    exact ⟨fst', Reaches.seqs_cons found.reach (Reaches.seqs_cons ⟨fuelL, execL⟩
      (Reaches.seqs_cons ⟨fuelH, execH⟩ (Reaches.seqs_cons reach₄ reachT))), stored⟩
  cases hv' : st.get path with | none => simp [hv'] at eval | some v =>
  obtain ⟨c, cty, holds, pairLoc⟩ := found.at_.holds before.inv hv'
  rcases r with ⟨code, loc, ty⟩
  rcases c with ⟨cty', place, cw⟩
  simp only at rest checks cty pairLoc holds; subst cty
  cases cty' <;> cases loc <;> simp only [M.bind_ok, M.refuse_ok, false_and, exists_false] at rest
  case arr.mem elem n a o =>
    simp only [freshSlot_ok, M.pure_ok, and_assoc, exists_and_left, exists_eq_left,
      exists_eq_left'] at rest
    obtain ⟨⟨ac, ptr⟩, m₅, acOk, c3, _, c3Ok, lowCode, rfl⟩ := rest
    obtain ⟨wr, checks⟩ := expectWritableIf_ok checks; obtain ⟨elems, rfl, len⟩ := holds.arr
    simp only [hv'] at eval; split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
    obtain ⟨home, hh, homeTy, -, word, -⟩ := found.at_
    have aBelow : a < m₁.nextSlot := (found.below a (by simp only [locSlots, List.mem_singleton])).1
    refine tail (start := 0) acOk c3Ok lowCode
      (Reaches.bin_to (v := BitVec.ofNat width.bits home.addr)
        (by simp only [Flat.BinOp.eval, Operand.eval_slot, Operand.eval_imm,
          freshH.slots a (by have := g₂.slots; omega), freshL.slots a aBelow, word]))
      (OnlyFresh.set (Nat.le_refl _) _) (Alloc.Grows.bump _ 1)
      (by simpa only [pure, Except.pure, Except.ok.injEq] using checks.symm) (by simp [← eval])
      ⟨by simp only; omega, ⟨hh, homeTy, ?_⟩,
        by simp only [Frame.set_slots, ↓reduceIte, Nat.zero_mul, Nat.add_zero], by simp only; omega⟩
    cases exclusive <;> simp only [Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or]
    exact (writable (wr rfl)).home hh
  case slice.pair ex elem f =>
    simp only [freshSlot_ok, M.pure_ok, and_assoc, exists_and_left, exists_eq_left,
      exists_eq_left'] at rest
    obtain ⟨⟨ac, ptr⟩, m₅, acOk, c3, _, c3Ok, lowCode, rfl⟩ := rest
    obtain ⟨g, array, start, len, rfl, rfl, home, count, hh, homeTy, inside, hw, -, slotF, -⟩ :=
      holds.slice
    obtain rfl : f = g := Loc.pair.inj (pairLoc g rfl)
    simp only [hv'] at eval; split at eval <;> simp only [Option.some.injEq, reduceCtorEq] at eval
    obtain ⟨-, c, hc, cplace, -⟩ := found.at_; simp only [cellPlaceOf, Option.some.injEq] at cplace
    have fBelow : f < low.before.nextSlot := (before.inv.allocated.slots f (List.mem_flatMap.2
      ⟨c, List.mem_of_getElem? (cellAt_index hc).2,
        by simp only [Cell.slots, ← cplace, List.mem_cons, true_or]⟩)).1
    refine tail acOk c3Ok lowCode (Reaches.skip fst₃) (OnlyFresh.refl _ _) (Alloc.Grows.refl _) ?_
      eval.symm ⟨Nat.lt_of_lt_of_le fBelow g₁₃.slots, ⟨hh, homeTy, ?_⟩,
        by rw [fresh₃.slots f fBelow]; exact slotF, by simp only; omega⟩
    · dsimp only at checks; split at checks
      · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at checks
      · simp only [pure, Except.pure, Except.ok.injEq] at checks; exact checks.symm
    · cases exclusive <;> cases ex <;> first | rfl | exact hw | (simp only [throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind, Bool.not_false, Bool.true_and, ↓reduceIte,
        reduceCtorEq] at checks)

end Millipede.Lower.Sim
