module

public import Millipede.Compile.BorrowSoundCall
public import Millipede.Compile.BorrowSoundSteps2

/-!
# Borrows keep the invariant

A borrow, a double borrow and a slice push a new reference whose loans are the place's root
variable at the place's steps and that variable's loans. `resolve_made` proves where it lies,
`Made`: in the root's own cell, which holds no reference, or through a reference or slice that a
slot of the root's cell holds, `Slot`, which `ref_slot` finds. `NewRefPush.covered` and
`NewRefPush.pairs` prove that it is covered and linked to every live reference it touches, and
`NewValue.push` that pushing it keeps the invariant. `borrow_keeps`, `borrow2_keeps`,
`slice_keeps` and `read_keeps` put this together; a read of a field of a pair is a new reference.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Where a new reference lies -/

/-- A new reference the checker records as borrowing a place: the level of the place's root
variable, the steps from it, the span the reference passes, and whether it is exclusive. This
is data. -/
public structure NewRef where
  /-- the level of the place's root variable -/
  root : Nat
  /-- the steps from the root variable to the place -/
  steps : List Step
  /-- the span the reference passes -/
  span : Span
  /-- whether the reference is exclusive -/
  exclusive : Bool

/-- How a new reference lies in the store: in the root variable's cell, which then holds no
reference, at the path the steps give exactly, or through a reference or slice the root variable
holds, inside it, and exclusive only through an exclusive one. This is proof-only evidence. -/
public inductive Made (g : Ghost) (st : State) (n : NewRef) : Prop
  /-- in the root variable's own cell -/
  |
  own (hroot : n.span.path.root = g.base + n.root) (hexact : Exact n.steps n.span.path.sel)
    (hcell : (st.cellAt (g.base + n.root)).all refFree = true)
  /-- through a reference or slice the root variable holds -/
  |
  via (cell : Val) (x : Held) (hcell : st.cellAt (g.base + n.root) = some cell) (hx : x ∈ held cell)
    (hexact : ExactVia x n.steps n.span.path)
    (hwithin : ∀ a : Span, a.touches n.span = true → a.touches x.span = true)
    (hex : n.exclusive = true → g.exclusiveAt n.root x = true)

/-- Steps longer than a slot's selectors that select the slot go on after it, and go on by more
when more steps follow. -/
private theorem afterSlot_long :
    ∀ {sel : List Nat} {steps t : List Step},
      afterSlot sel steps = some t →
        sel.length < steps.length →
        t ≠ [] ∧ ∀ more, afterSlot sel (steps ++ more) = some (t ++ more)
  | [], _, _, h, hl => by
    cases h
    exact ⟨List.ne_nil_of_length_pos hl, fun _ => rfl⟩
  | _ :: _, [], _, _, hl => by simp at hl
  | _ :: _, s :: _, _, h, hl => by
    cases s <;> simp only [afterSlot, List.cons_append] at h ⊢ <;> try contradiction
    split at h <;> simp_all
    exact afterSlot_long h (by simpa using hl)

/-- The steps that select a slot field by field, and then go on, go on after the slot. -/
private theorem afterSlot_map (t : List Step) :
    ∀ sel : List Nat, afterSlot sel (sel.map .field ++ t) = some t
  | [] => rfl
  | k :: sel => by simp [afterSlot, afterSlot_map t sel]

/-- A path reached through a reference by a dereference or an index lies inside the
reference. -/
private theorem within_of_exactVia {x : Held} {steps : List Step} {p : Path}
    (h : ExactVia x steps p) (hnc : x.sel.length < steps.length) (run : Option (Nat × Nat)) :
    ∀ a : Span, a.touches ⟨p, run⟩ = true → a.touches x.span = true := fun _ =>
  touches_within
    (by
      obtain ⟨t, ht, hte⟩ := h.tail
      obtain ⟨u, hu⟩ := h.below
      cases hte with
      | copy => exact absurd rfl (afterSlot_long ht hnc).1
      | deref hrun _ =>
        cases u with
        | nil => exact .whole h.root (by simpa using hu.symm) (.inl hrun)
        | cons j u => exact .below j u h.root hu.symm (by simp [Span.hasElem, hrun])
      | index hrun _ hd _ _ =>
        rw [← hu, List.drop_left] at hd
        subst hd
        exact
          .below _ _ h.root hu.symm
            (by
              simp [Span.hasElem, hrun]
              omega))

/-- Where a new reference lies, with the references of the root variable's cell above its
steps, so that more steps go past them. This is proof-only evidence. -/
public def MadeAbove (g : Ghost) (st : State) (n : NewRef) : Prop :=
  Made g st n ∧
    ∀ cell x,
      st.cellAt (g.base + n.root) = some cell → x ∈ held cell → x.sel.length < n.steps.length

/-- Data describing one additional projection step appended to a resolved place. This is data. -/
private structure StepSnoc where
  /-- the checker step appended to the path -/
  step : Step
  /-- the runtime selector appended to the store path -/
  sel : Nat
  /-- the resulting span run, if the result is a slice -/
  run : Option (Nat × Nat)

/-- One more step below where a new reference lies lies there too, when the references of the
root variable's cell lie above the steps. -/
private theorem MadeAbove.snoc {g : Ghost} {st : State} {n : NewRef} (h : MadeAbove g st n)
    (snoc : StepSnoc) (hs : stepMay snoc.step snoc.sel = true) :
    MadeAbove g st
      ⟨n.root, n.steps ++ [snoc.step],
        ⟨⟨n.span.path.root, n.span.path.sel ++ [snoc.sel]⟩, snoc.run⟩, n.exclusive⟩ := by
  obtain ⟨hm, hlen⟩ := h
  refine ⟨?_, fun c x hc hx => by simpa using Nat.lt_succ_of_lt (hlen c x hc hx)⟩
  cases hm with
  | own hroot hexact hcell => exact .own hroot (hexact.snoc hs) hcell
  | via cell x hc hx hexact _ hex =>
    obtain ⟨t, ht, hte⟩ := hexact.tail
    have hnc := hlen cell x hc hx
    have hdrop := List.drop_append_of_le_length (l₂ := [snoc.sel]) hexact.below.length_le
    have hsnoc :
      ExactVia x (n.steps ++ [snoc.step]) ⟨n.span.path.root, n.span.path.sel ++ [snoc.sel]⟩ :=
      ⟨hexact.root, hexact.below.trans (List.prefix_append _ _), _, (afterSlot_long ht hnc).2 _, by
        cases hte with
        | copy => exact absurd rfl (afterSlot_long ht hnc).1
        | deref hrun h =>
          refine .deref hrun ?_
          rw [hdrop]
          exact h.snoc hs
        | index hrun hlt hd hmay h =>
          exact
            .index hrun hlt
              (by
                rw [hdrop, hd]
                rfl)
              hmay (h.snoc hs)⟩
    exact
      .via cell x hc hx hsnoc
        (within_of_exactVia hsnoc
          (by
            simp
            omega)
          snoc.run)
        hex

/-- A place the checks accept, of a type without references, and the path it resolves to. This
is proof-only evidence. -/
private structure PlaceOk (g : Ghost) (st : State) (width : Width) (p : Place) (R : Path) :
    Prop where
  /-- the place has a type without references -/
  ty : ∃ t, Check.placeTy g.ctx p = .ok t ∧ Lower.Ty.holdsRef t = false
  /-- the place resolves to the path -/
  resolved : p.resolve width st = some R

/-- Inputs identifying a slot of a root variable's cell. This is data. -/
public structure SlotCtx where
  /-- the checker state -/
  ghost : Ghost
  /-- the store -/
  state : State
  /-- the root variable level and steps from it -/
  rootPath : Nat × List Step
  /-- the value stored in the root variable's cell -/
  cell : Val
  /-- the reference or slice held in that slot -/
  held : Held

/-- A slot of the cell of the root variable `s.rootPath.1` that holds the reference or slice
`s.held` and no reference below it, and that the steps `s.rootPath.2` select. This is
proof-only evidence. -/
public structure Slot (s : SlotCtx) : Prop where
  /-- the root variable's cell -/
  cellAt : s.state.cellAt (s.ghost.base + s.rootPath.1) = some s.cell
  /-- the cell holds `s.held` -/
  mem : s.held ∈ held s.cell
  /-- the cell holds no reference below `s.held`'s slot -/
  above : ∀ y ∈ held s.cell, y.sel.length ≤ s.held.sel.length
  /-- the steps select the slot -/
  steps : s.rootPath.2 = s.held.sel.map .field

/-- Resolving a field projection yields the base path extended with the field index. -/
private theorem resolve_field {width : Width} {st : State} {base : Place} {k : Nat} {R : Path}
    (h : (Place.field base k).resolve width st = some R) :
    ∃ bp, base.resolve width st = some bp ∧ R = ⟨bp.root, bp.sel ++ [k]⟩ := by
  simp only [Place.resolve] at h
  split at h <;> cases h
  exact ⟨_, by assumption, rfl⟩

/-- Data identifying a place whose runtime value is a single reference or slice. This is data. -/
private structure RefPlace where
  /-- target word width -/
  width : Width
  /-- the place holding the reference or slice -/
  place : Place
  /-- the type of the place -/
  ty : Ty
  /-- the path the place resolves to -/
  path : Path
  /-- the span of the reference or slice value at `path` -/
  span : Span

/-- Proof-only evidence that `rp` resolves to a reference or slice value under invariant `g.Inv`. -/
private structure RefPlaceOk (g : Ghost) (live : List Nat) (st : State) (rp : RefPlace) : Prop where
  /-- the borrow invariant holds at `st` -/
  inv : g.Inv live st
  /-- the place has type `rp.ty` -/
  placeTy : Check.placeTy g.ctx rp.place = .ok rp.ty
  /-- the place resolves to `rp.path` -/
  resolved : rp.place.resolve rp.width st = some rp.path
  /-- the value at `rp.path` holds exactly the reference or slice `rp.span` -/
  heldVal : ∃ v, st.get rp.path = some v ∧ held v = [⟨[], rp.span⟩]

/-- Proof-only evidence returned by `ref_slot`, showing that `cell` and `sel` form a `Slot`
matching the place's exclusiveness. -/
private structure RefSlotOk (g : Ghost) (st : State) (rp : RefPlace) (cell : Val) (sel : List Nat) :
    Prop where
  /-- the root variable's cell holds the reference at selector `sel` -/
  slot : Slot ⟨g, st, rootPath g.ctx rp.place, cell, ⟨sel, rp.span⟩⟩
  /-- the slot's exclusiveness matches `rp.ty` -/
  excl : g.exclusiveAt (rootPath g.ctx rp.place).1 ⟨sel, rp.span⟩ = slotExclusive rp.ty []

/-- A place whose value is a reference or slice is a slot of its root variable's cell, as only
a variable or a field of a pair of references holds one, exclusive as the place's type is. -/
private theorem ref_slot {g : Ghost} {live : List Nat} {st : State} {rp : RefPlace}
    (ok : RefPlaceOk g live st rp) : ∃ cell sel, RefSlotOk g st rp cell sel := by
  obtain ⟨v, hget, hv⟩ := ok.heldVal
  cases hr : Lower.Ty.holdsRef rp.ty
  · exact
      absurd
        (held_of_refFree _
          (refFree_of_shapeOk hr ((resolve_placeAt ok.inv ok.placeTy ok.resolved).shape v hget)))
        (by simp [hv])
  rcases (place_ref_cases ok.inv ok.placeTy).2 hr with ⟨idx, hpEq⟩ | ⟨pf, hpf⟩
  · have ht := ok.placeTy
    have hres := ok.resolved
    rw [hpEq] at ht hres
    obtain ⟨var, hvar, hty⟩ := placeTy_var.mp ht
    obtain ⟨cell, hcell, -⟩ := ok.inv.varCell (entry := ⟨idx, var⟩) hvar
    have hrv : rp.path = ⟨g.base + level g.ctx idx, []⟩ :=
      resolve_var (r := ⟨rp.width, idx, rp.path⟩) ok.inv.len (List.getElem?_eq_some_iff.mp hvar).1
        hres
    rw [hrv, State.get_eq] at hget
    simp only [hcell, Option.bind_some, Val.get, Option.some.injEq] at hget
    subst hget
    refine ⟨cell, [], ⟨?_, ?_⟩⟩
    · rw [hpEq]
      exact ⟨hcell, by simp [hv], by simp [hv], rfl⟩
    · rw [hpEq, ← hty]
      simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar]
  · have hres := ok.resolved
    rw [hpf.isField] at hres
    obtain ⟨cell, hcell, hshape⟩ := ok.inv.varCell (entry := ⟨pf.idx, pf.var⟩) hpf.varAt
    rw [hpf.pairTy] at hshape
    have hpair := shapeOk_pair hshape
    obtain ⟨p0, q0, hcellEq⟩ := hpair.2.2
    subst hcellEq
    obtain ⟨bp', hbp', hpathEq⟩ := resolve_field hres
    have hrv : bp' = ⟨g.base + level g.ctx pf.idx, []⟩ :=
      resolve_var (r := ⟨rp.width, pf.idx, bp'⟩) ok.inv.len
        (List.getElem?_eq_some_iff.mp hpf.varAt).1 hbp'
    rw [hpathEq, hrv, State.get_eq, hcell] at hget
    refine ⟨.agg [.ref p0, .ref q0], [pf.field], ⟨?_, ?_⟩⟩
    · rw [hpf.isField]
      rcases hpf.selected with ⟨hf0, _⟩ | ⟨hf1, _⟩
      · rw [hf0] at hget ⊢
        simp [Val.get] at hget
        subst hget
        simp [held] at hv
        rw [← hv]
        exact ⟨hcell, by simp [held, heldElems], by simp [held, heldElems], rfl⟩
      · rw [hf1] at hget ⊢
        simp [Val.get] at hget
        subst hget
        simp [held] at hv
        rw [← hv]
        exact ⟨hcell, by simp [held, heldElems], by simp [held, heldElems], rfl⟩
    · rw [hpf.isField]
      rcases hpf.selected with ⟨hf0, ht0⟩ | ⟨hf1, ht1⟩
      · rw [hf0, ht0]
        simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hpf.varAt, hpf.pairTy, slotExclusive,
          fieldExclusive]
      · rw [hf1, ht1]
        simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hpf.varAt, hpf.pairTy, slotExclusive,
          fieldExclusive]

/-- One step extending past a slot holding a reference or slice. This is data. -/
public structure StepExt where
  /-- the checker step taken past the slot -/
  step : Step
  /-- the resulting path in the store -/
  path : Path
  /-- whether the new reference is exclusive -/
  exclusive : Bool
  /-- the slice run, if any -/
  run : Option (Nat × Nat)

/-- Proof-only evidence that extending slot `s` by `ext` produces an exact path through `s.held`. -/
public structure StepExtOk (s : SlotCtx) (ext : StepExt) : Prop where
  /-- the single step matches `TailExact` for `s.held` and `ext.path` -/
  tail : TailExact s.held ext.path [ext.step]
  /-- `ext.path` lies in the cell `s.held` points into -/
  rootEq : ext.path.root = s.held.span.path.root
  /-- `ext.path.sel` extends `s.held`'s selectors -/
  below : s.held.span.path.sel <+: ext.path.sel
  /-- an exclusive new reference comes from an exclusive slot -/
  excl : ext.exclusive = true → s.ghost.exclusiveAt s.rootPath.1 s.held = true

/-- A new reference one step past a slot that holds a reference or slice lies through it, and
the references of the slot's cell lie above its steps. -/
public theorem Slot.made {s : SlotCtx} (h : Slot s) {ext : StepExt} (ok : StepExtOk s ext) :
    MadeAbove s.ghost s.state
      ⟨s.rootPath.1, s.rootPath.2 ++ [ext.step], ⟨ext.path, ext.run⟩, ext.exclusive⟩ := by
  have ha : afterSlot s.held.sel (s.rootPath.2 ++ [ext.step]) = some [ext.step] := by
    rw [h.steps]
    exact afterSlot_map [ext.step] s.held.sel
  have hexact : ExactVia s.held (s.rootPath.2 ++ [ext.step]) ext.path :=
    ⟨ok.rootEq, ok.below, ⟨[ext.step], ha, ok.tail⟩⟩
  refine
    ⟨.via s.cell s.held h.cellAt h.mem hexact
        (within_of_exactVia hexact (by simp [h.steps]) ext.run) ok.excl,
      fun c y hc hy => ?_⟩
  rw [h.cellAt] at hc
  cases hc
  have hle := h.above y hy
  simp [h.steps]
  omega

/-- Proof-only evidence that copying or sub-slicing the reference at slot `s` produces span `span`
with exclusiveness `ex`. -/
public structure SlotCopyOk (s : SlotCtx) (span : Span) (ex : Bool) : Prop where
  /-- the new span has the same path as the slot's reference -/
  samePath : span.path = s.held.span.path
  /-- any span touching `span` also touches the slot's reference -/
  within : ∀ a : Span, a.touches span = true → a.touches s.held.span = true
  /-- an exclusive copy comes from an exclusive slot -/
  excl : ex = true → s.ghost.exclusiveAt s.rootPath.1 s.held = true

/-- A new reference that copies the reference or slice of a slot, or lies inside it, lies
through it. -/
public theorem Slot.copy {s : SlotCtx} (h : Slot s) {span : Span} {ex : Bool}
    (ok : SlotCopyOk s span ex) : Made s.ghost s.state ⟨s.rootPath.1, s.rootPath.2, span, ex⟩ :=
  .via s.cell s.held h.cellAt h.mem
    ⟨by rw [ok.samePath], by
      rw [ok.samePath]
      exact List.prefix_refl _, ⟨[], by simpa [h.steps] using afterSlot_map [] s.held.sel, .copy⟩⟩
    ok.within ok.excl

/-- Ambient parameters shared across recursive calls of `resolve_made`. This is data. -/
private structure ResolveCtx where
  /-- the checker state -/
  ghost : Ghost
  /-- the live variable levels -/
  live : List Nat
  /-- the store -/
  state : State
  /-- the target word width -/
  width : Width
  /-- whether the borrow is exclusive -/
  exclusive : Bool
  /-- the slice run, if the result is a slice -/
  run : Option (Nat × Nat)

/-- A variable place of reference-free type resolves directly into its own cell for
`resolve_made`. -/
private theorem resolve_made_var {r : ResolveCtx} (hinv : r.ghost.Inv r.live r.state) {idx : Nat}
    {R : Path} (hplace : PlaceOk r.ghost r.state r.width (.var idx) R) :
    MadeAbove r.ghost r.state
      ⟨(rootPath r.ghost.ctx (.var idx)).1, (rootPath r.ghost.ctx (.var idx)).2, ⟨R, r.run⟩,
        r.exclusive⟩ := by
  obtain ⟨t, ht, hfree⟩ := hplace.1
  have hres := hplace.2
  obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht
  obtain ⟨cell, hcell, hshape⟩ := hinv.varCell (entry := ⟨idx, var⟩) hvar
  have hrv : R = ⟨r.ghost.base + level r.ghost.ctx idx, []⟩ :=
    resolve_var (r := ⟨r.width, idx, R⟩) hinv.len (List.getElem?_eq_some_iff.mp hvar).1 hres
  rw [hrv]
  have hc := refFree_of_shapeOk hfree hshape
  exact
    ⟨.own rfl ⟨rfl, rfl⟩ (by simp [rootPath, hcell, hc]), fun _ _ h hx => by
      simp [rootPath, hcell] at h
      cases h
      simp [held_of_refFree _ hc] at hx⟩

/-- A dereferenced reference lies one step past its slot for `resolve_made`. -/
private theorem resolve_made_deref {r : ResolveCtx} (hinv : r.ghost.Inv r.live r.state)
    {base : Place} {R : Path} (hplace : PlaceOk r.ghost r.state r.width (.deref base) R)
    (hw : r.exclusive = true → Check.placeWritable r.ghost.ctx (.deref base) = .ok true) :
    MadeAbove r.ghost r.state
      ⟨(rootPath r.ghost.ctx (.deref base)).1, (rootPath r.ghost.ctx (.deref base)).2, ⟨R, r.run⟩,
        r.exclusive⟩ := by
  obtain ⟨t, ht, -⟩ := hplace.1
  have hres := hplace.2
  obtain ⟨exb, htb⟩ := placeTy_deref ht
  simp only [Place.resolve] at hres
  split at hres <;>
    first
    | cases hres
    | rename_i bp hbp
  split at hres <;> cases hres
  obtain ⟨cell, sel, rs⟩ :=
    ref_slot (rp := ⟨r.width, base, .ref exb t, bp, ⟨R, none⟩⟩) ⟨hinv, htb, hbp, ⟨_, ‹_›, rfl⟩⟩
  exact
    rs.slot.made (ext := ⟨.deref, R, r.exclusive, r.run⟩)
      ⟨.deref rfl ⟨by simp [stepsMatch], by simp⟩, rfl, List.prefix_refl _, fun he => by
        simpa [rs.excl, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
          Except.pure] using hw he⟩

/-- Where the path a place resolves to lies: `Made`, for every run, and the references of the
place's root variable lie above the place's steps. -/
private theorem resolve_made {r : ResolveCtx} (hinv : r.ghost.Inv r.live r.state) :
    ∀ {p : Place} {R : Path},
      PlaceOk r.ghost r.state r.width p R →
        (r.exclusive = true → Check.placeWritable r.ghost.ctx p = .ok true) →
        MadeAbove r.ghost r.state
          ⟨(rootPath r.ghost.ctx p).1, (rootPath r.ghost.ctx p).2, ⟨R, r.run⟩, r.exclusive⟩
  | .var _, _, hplace, _ => resolve_made_var hinv hplace
  | .field base k, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    obtain ⟨fs, l, hfld⟩ := placeTy_field ht
    obtain ⟨bp, hbp, rfl⟩ := resolve_field hres
    have hbfree : Lower.Ty.holdsRef (.struct fs l) = false :=
      (place_ref_cases hinv hfld.1).1.struct.resolve_left fun ⟨a, b, rpt⟩ => by
        obtain ⟨rfl, rfl⟩ := refPair_eq rpt.isPair
        rcases pair_get hfld.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Lower.Ty.holdsRef] at hfree
    exact
      (resolve_made hinv ⟨⟨_, hfld.1, hbfree⟩, hbp⟩ hw).snoc ⟨.field k, k, r.run⟩
        (by simp [stepMay])
  | .index base a, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    simp only [Place.resolve] at hres
    split at hres <;>
      first
      | cases hres
      | rename_i bp i hbp hi
    have hmay : ∀ s, indexMay a s (s + i) = true ∧ stepMay (.index a) i = true := fun s => by
      cases a <;> simp only [Atom.evalScalar, Atom.eval] at hi <;> (try split at hi) <;>
        simp_all [indexMay, stepMay]
    rcases placeTy_index ht with ⟨n, htb⟩ | ⟨exb, htb⟩
    · have hbfree := (place_ref_cases hinv htb).1.arr
      split at hres <;> try contradiction
      · split at hres <;> cases hres
        exact
          (resolve_made hinv ⟨⟨_, htb, hbfree⟩, hbp⟩ fun he => by
                simpa [Check.placeWritable, htb, bind, Except.bind] using hw he).snoc
            ⟨.index a, i, r.run⟩ (hmay 0).2
      · exact
          absurd (refFree_of_shapeOk hbfree ((resolve_placeAt hinv htb hbp).shape _ ‹_›))
            (by simp [pointsBelow])
    · split at hres <;> try contradiction
      · have hsh := (resolve_placeAt hinv htb hbp).shape _ ‹_›
        simp [shapeOk] at hsh
      · rename_i array start len hsl
        split at hres <;> cases hres
        obtain ⟨cell, sel, rs⟩ :=
          ref_slot (rp := ⟨r.width, base, .slice exb t, bp, ⟨array, some (start, len)⟩⟩)
            ⟨hinv, htb, hbp, ⟨_, hsl, rfl⟩⟩
        exact
          rs.slot.made (ext :=
            ⟨.index a, ⟨array.root, array.sel ++ [start + i]⟩, r.exclusive, r.run⟩)
            ⟨.index (sel := []) rfl ‹_› (by simp) (hmay start).1 ⟨rfl, rfl⟩, rfl,
              List.prefix_append _ _, fun he => by
              simpa [rs.excl, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
                Except.pure] using hw he⟩
  | .deref _, _, hplace, hw => resolve_made_deref hinv hplace hw

/-! ## A new reference is covered and linked -/

/-- What a new reference needs of the checker's state and the store at its borrow, given the
places the checker says it points at. This is proof-only evidence. -/
public structure NewRefOk (g : Ghost) (st : State) (n : NewRef) (targets : List Target) : Prop where
  /-- the invariant, with the root variable live -/
  inv : g.Inv (g.liveAfter ++ [n.root]) st
  /-- where the new reference lies -/
  made : Made g st n
  /-- the checker's access to the place refuses every live loan of another holder on it, unless
  both are shared -/
  access :
    ∀ l ∈ g.loans,
      l.holder ∈ g.liveAfter →
        l.holder ≠ n.root →
        l.target.root = n.root →
        overlap l.target.path n.steps = true → l.target.exclusive = false ∧ n.exclusive = false
  /-- the new reference borrows the place -/
  own : (⟨n.root, n.steps, n.exclusive⟩ : Target) ∈ targets
  /-- the new reference points where the root variable's loans point -/
  inherits : ∀ l ∈ g.loans, l.holder = n.root → l.target ∈ targets

/-- Any cell returned by `State.cellAt` is an element of `st.cells`. -/
public theorem State.mem_of_cellAt {st : State} {lvl : Nat} {c : Val} (h : st.cellAt lvl = some c) :
    c ∈ st.cells := by
  unfold State.cellAt at h
  split at h <;> try contradiction
  exact List.mem_of_getElem? h

/-- A variable level whose cell exists at `g.base + r` lies in scope. -/
private theorem lt_of_cellAt {g : Ghost} {st : State} {r : Nat} {c : Val}
    (hlen : st.cells.length = g.base + g.ctx.vars.length) (hc : st.cellAt (g.base + r) = some c) :
    r < g.ctx.vars.length := by
  unfold State.cellAt at hc
  split at hc <;> simp_all <;> omega

/-- Proof-only evidence that a new reference `n` pushed in `p` matches held slot `xn`. -/
public structure NewRefPush (g : Ghost) (st : State) (n : NewRef) (p : Pushed) (xn : Held) :
    Prop where
  /-- the new reference meets `NewRefOk` -/
  refOk : NewRefOk g st n p.targets
  /-- the held slot carries `n`'s span -/
  sameSpan : xn.span = n.span
  /-- the pushed variable's slot exclusiveness matches `n.exclusive` -/
  sameExcl : (g.pushed p).exclusiveAt g.ctx.vars.length xn = n.exclusive

/-- A new reference pushed as `xn` is covered by its own loan on the place, or by the loan
that covers the reference it is made through. -/
private theorem NewRefPush.covered {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {xn : Held}
    (h : NewRefPush g st n p xn) : (g.pushed p).covered g.ctx.vars.length xn = true := by
  have hb : (g.pushed p).base = g.base := rfl
  rw [Ghost.covered_iff]
  cases h.refOk.made with
  | own hroot hexact
    _ =>
    refine
      .inr
        ⟨⟨g.ctx.vars.length, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.refOk.own],
          ?_⟩
    refine ⟨rfl, by rw [hb, h.sameSpan, hroot], ?_, ?_⟩
    · rw [h.sameSpan]
      exact hexact.1
    · rw [h.sameExcl]
      cases n.exclusive <;> simp
  | via cell x hc hx hexact _ _ =>
    obtain ⟨t, ht⟩ := hexact.below
    have hcov :=
      Ghost.covered_iff.mp
        (h.refOk.inv.covered _ (mem_heldAt ⟨lt_of_cellAt h.refOk.inv.len hc, cell, hc, hx⟩))
    refine hcov.imp (fun h1 => ?_) fun ⟨l, hl, cover⟩ => ?_
    · rw [hb, h.sameSpan, hexact.root]
      exact h1
    · refine
        ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.refOk.inherits l hl cover.holder],
          ?_⟩
      refine ⟨rfl, by rw [hb, h.sameSpan, hexact.root, cover.root], ?_, ?_⟩
      · rw [h.sameSpan, ← ht]
        exact stepsMatch_append t cover.steps
      · rw [h.sameExcl]
        have hexcl := cover.exclusive
        cases hne : n.exclusive <;> simp_all

/-- Data identifying a live reference that conflicts with a new reference lying directly in its
root variable's cell. This is data. -/
private structure PairsOwnCtx where
  /-- checker state before the push -/
  ghost : Ghost
  /-- store before the push -/
  state : State
  /-- new reference being pushed -/
  newRef : NewRef
  /-- borrow targets recorded for the new reference -/
  targets : List Target
  /-- holder level of the conflicting live reference -/
  otherHolder : Nat
  /-- conflicting live reference -/
  otherHeld : Held

/-- Proof-only evidence that the new reference lies directly in its root variable's cell and
conflicts with the live reference in `c`. -/
private structure PairsOwnOk (c : PairsOwnCtx) : Prop where
  /-- the new reference satisfies `NewRefOk` -/
  refOk : NewRefOk c.ghost c.state c.newRef c.targets
  /-- the other reference belongs to `c.ghost.heldAt c.state` -/
  otherHeld : (c.otherHolder, c.otherHeld) ∈ c.ghost.heldAt c.state
  /-- the other holder is live after the term -/
  otherLive : c.otherHolder ∈ c.ghost.liveAfter
  /-- the two spans touch -/
  touches : c.newRef.span.touches c.otherHeld.span = true
  /-- at least one of the two references is exclusive -/
  someExcl : (c.newRef.exclusive || c.ghost.exclusiveAt c.otherHolder c.otherHeld) = true
  /-- the new reference is rooted at its root variable's cell -/
  rootEq : c.newRef.span.path.root = c.ghost.base + c.newRef.root
  /-- the new reference's steps match its selector path -/
  exact : Exact c.newRef.steps c.newRef.span.path.sel
  /-- the root variable's cell holds no references -/
  cellFree : (c.state.cellAt (c.ghost.base + c.newRef.root)).all refFree = true

/-- Conflict case of `NewRefPush.pairs` when the new reference lies directly in its root
variable's own cell. -/
private theorem pairs_own {c : PairsOwnCtx} (ok : PairsOwnOk c) : False := by
  obtain ⟨hroot, hcomp⟩ := touches_comparable ok.touches
  obtain ⟨l, hl, cover⟩ :=
    (Ghost.covered_iff.mp (ok.refOk.inv.covered _ ok.otherHeld)).resolve_left
      (by
        simp only
        have hr := ok.rootEq
        omega)
  have hne : c.otherHolder ≠ c.newRef.root := fun he => by
    have hb := ok.otherHeld
    rw [he] at hb
    simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at hb
    obtain ⟨_, -, hb⟩ := hb
    have hcell := ok.cellFree
    split at hb <;> simp_all [held_of_refFree]
  have hlive : l.holder ∈ c.ghost.liveAfter := by
    rw [cover.holder]
    exact ok.otherLive
  have hneL : l.holder ≠ c.newRef.root := by
    rw [cover.holder]
    exact hne
  have hrEq : l.target.root = c.newRef.root := by
    have hr := cover.root
    have hr' := ok.rootEq
    dsimp only at hr
    omega
  have hacc := ok.refOk.access l hl hlive hneL hrEq (overlap_exact cover.steps ok.exact hcomp.symm)
  have hexcl := cover.exclusive
  have hexc := ok.someExcl
  simp_all

/-- Data identifying a `via` witness and a conflicting live reference for `NewRefPush.pairs`.
This is data. -/
private structure PairsViaCtx where
  /-- checker state before the push -/
  ghost : Ghost
  /-- store before the push -/
  state : State
  /-- new reference being pushed -/
  newRef : NewRef
  /-- value being pushed -/
  pushed : Pushed
  /-- held reference entry inside `pushed` -/
  xn : Held
  /-- holder level of the conflicting live reference -/
  otherHolder : Nat
  /-- conflicting live reference -/
  otherHeld : Held
  /-- cell of the root variable -/
  cell : Val
  /-- existing reference in `cell` that `newRef` lies through -/
  viaHeld : Held

/-- Proof-only evidence describing a `via` witness and a conflicting live reference for
`NewRefPush.pairs`. -/
private structure PairsViaOk (c : PairsViaCtx) : Prop where
  /-- `c.xn` is pushed from `c.newRef` -/
  push : NewRefPush c.ghost c.state c.newRef c.pushed c.xn
  /-- the root variable's cell is `c.cell` -/
  cellAt : c.state.cellAt (c.ghost.base + c.newRef.root) = some c.cell
  /-- `c.cell` holds `c.viaHeld` -/
  heldMem : c.viaHeld ∈ held c.cell
  /-- `c.newRef`'s steps reach `c.newRef.span.path` through `c.viaHeld` -/
  exact : ExactVia c.viaHeld c.newRef.steps c.newRef.span.path
  /-- any span touching `c.newRef.span` also touches `c.viaHeld.span` -/
  within : ∀ a : Span, a.touches c.newRef.span = true → a.touches c.viaHeld.span = true
  /-- an exclusive new reference comes from an exclusive `c.viaHeld` -/
  excl : c.newRef.exclusive = true → c.ghost.exclusiveAt c.newRef.root c.viaHeld = true
  /-- the other reference belongs to `c.ghost.heldAt c.state` -/
  otherHeld : (c.otherHolder, c.otherHeld) ∈ c.ghost.heldAt c.state
  /-- the other holder is live after the term -/
  otherLive : c.otherHolder ∈ c.ghost.liveAfter
  /-- the two spans touch -/
  touches : c.newRef.span.touches c.otherHeld.span = true
  /-- at least one of the two references is exclusive -/
  someExcl : (c.newRef.exclusive || c.ghost.exclusiveAt c.otherHolder c.otherHeld) = true

/-- Same-holder branch of `pairs_via` when the conflicting live reference belongs to the root
variable itself. -/
private theorem pairs_via_same {c : PairsViaCtx} (ok : PairsViaOk c)
    (hsame : c.otherHolder = c.newRef.root) :
    (c.ghost.pushed c.pushed).pairOk (c.ghost.liveAfter ++ [c.ghost.ctx.vars.length])
        (c.ghost.ctx.vars.length, c.xn) (c.otherHolder, c.otherHeld) =
      true := by
  have hlt' : c.otherHolder < c.ghost.ctx.vars.length := mem_heldAt_lt ok.otherHeld
  have hexy := Ghost.exclusiveAt_pushed c.ghost c.pushed hlt' c.otherHeld
  have hyx : c.otherHeld.span.touches c.viaHeld.span = true :=
    ok.within _
      (by
        rw [Span.touches_comm]
        exact ok.touches)
  have hmemOther : c.otherHeld ∈ held c.cell := by
    have ho := ok.otherHeld
    rw [hsame] at ho
    exact held_of_mem_heldAt ho ok.cellAt
  have hyEq : c.otherHeld = c.viaHeld :=
    heldApart_eq (ok.push.refOk.inv.cells c.cell (State.mem_of_cellAt ok.cellAt)).1 hmemOther
      ok.heldMem hyx
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true]
  refine
    .inl
      (.inr
        ⟨⟨c.ghost.ctx.vars.length, ⟨c.newRef.root, c.newRef.steps, c.newRef.exclusive⟩⟩, by
          simp [Ghost.pushed, ok.push.refOk.own], ?_⟩)
  refine
    ⟨rfl, hsame.symm, by
      rw [ok.push.sameSpan, hyEq]
      exact reachesVia_of_exactVia ok.exact, ?_, ?_⟩
  · rw [ok.push.sameExcl]
    cases hne : c.newRef.exclusive <;> simp_all
  · rw [hexy, hsame, hyEq]
    have hexcl := ok.excl
    have hexc := ok.someExcl
    cases hne : c.newRef.exclusive <;> simp_all

/-- Conflict case of `NewRefPush.pairs` when the new reference lies through an existing reference
held by the root variable. -/
private theorem pairs_via {c : PairsViaCtx} (ok : PairsViaOk c) :
    (c.ghost.pushed c.pushed).pairOk (c.ghost.liveAfter ++ [c.ghost.ctx.vars.length])
        (c.ghost.ctx.vars.length, c.xn) (c.otherHolder, c.otherHeld) =
      true := by
  by_cases hsame : c.otherHolder = c.newRef.root
  · exact pairs_via_same ok hsame
  have hlt' : c.otherHolder < c.ghost.ctx.vars.length := mem_heldAt_lt ok.otherHeld
  have hexy := Ghost.exclusiveAt_pushed c.ghost c.pushed hlt' c.otherHeld
  obtain ⟨hroot, hcomp⟩ := touches_comparable ok.touches
  have hyx : c.otherHeld.span.touches c.viaHeld.span = true :=
    ok.within _
      (by
        rw [Span.touches_comm]
        exact ok.touches)
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true]
  have hpair :=
    ok.push.refOk.inv.pairs _
      (mem_heldAt ⟨lt_of_cellAt ok.push.refOk.inv.len ok.cellAt, c.cell, ok.cellAt, ok.heldMem⟩) _
      ok.otherHeld
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true] at hpair
  rcases hpair with (h0 | ⟨l, hl, link⟩) | ⟨l, hl, link⟩
  · have hm := ok.otherLive
    have hexc := ok.someExcl
    have hexcl := ok.excl
    cases hne : c.newRef.exclusive <;> simp_all [Ne.symm hsame, Span.touches_comm c.viaHeld.span]
  · refine
      .inl
        (.inr
          ⟨⟨c.ghost.ctx.vars.length, l.target⟩, by
            simp [Ghost.pushed, ok.push.refOk.inherits l hl link.holder], ?_⟩)
    refine
      ⟨rfl, link.targetRoot, by
        rw [ok.push.sameSpan]
        exact reachesVia_extend link.reaches ok.exact.root ok.exact.below, ?_, ?_⟩
    · rw [ok.push.sameExcl]
      have hhe := link.holderExcl
      have hexcl := ok.excl
      cases hne : c.newRef.exclusive <;> simp_all
    · rw [hexy]
      exact link.targetExcl
  · have hlive : l.holder ∈ c.ghost.liveAfter := by
      rw [link.holder]
      exact ok.otherLive
    have hneL : l.holder ≠ c.newRef.root := by
      rw [link.holder]
      exact hsame
    have hacc :=
      ok.push.refOk.access l hl hlive hneL link.targetRoot
        (overlap_via link.reaches ok.exact hcomp.symm)
    have hhe := link.holderExcl
    have hte := link.targetExcl
    have hexc := ok.someExcl
    have hexcl := ok.excl
    simp_all

/-- A new reference pushed as `xn` conflicts with no live reference without a link. -/
private theorem NewRefPush.pairs {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {xn : Held}
    (h : NewRefPush g st n p xn) :
    ∀ b ∈ g.heldAt st,
      (g.pushed p).pairOk (g.liveAfter ++ [g.ctx.vars.length]) (g.ctx.vars.length, xn) b := by
  rintro ⟨h', y⟩ hb
  have hlt' : h' < g.ctx.vars.length := mem_heldAt_lt hb
  have hexy := Ghost.exclusiveAt_pushed g p hlt' y
  by_cases hm : h' ∈ g.liveAfter
  rotate_left
  · simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
  by_cases hconf : n.span.touches y.span = true ∧ (n.exclusive || g.exclusiveAt h' y) = true
  rotate_left
  · simp only [Ghost.pairOk, h.sameExcl, hexy, h.sameSpan]
    cases ht : n.span.touches y.span <;> simp_all
  obtain ⟨htouch, hexc⟩ := hconf
  cases h.refOk.made with
  | own hroot' hexact hcell =>
    exact
      False.elim
        (pairs_own (c := ⟨g, st, n, p.targets, h', y⟩)
          ⟨h.refOk, hb, hm, htouch, hexc, hroot', hexact, hcell⟩)
  | via cell x hc hx hexact hw hexx =>
    exact
      pairs_via (c := ⟨g, st, n, p, xn, h', y, cell, x⟩)
        ⟨h, hc, hx, hexact, hw, hexx, hb, hm, htouch, hexc⟩

/-- A new reference pushed as `xn` is covered and conflicts with no live reference without a
link. -/
public theorem NewRefPush.pushed {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {xn : Held}
    (h : NewRefPush g st n p xn) :
    (g.pushed p).covered g.ctx.vars.length xn = true ∧
      ∀ b ∈ g.heldAt st,
        (g.pushed p).pairOk (g.liveAfter ++ [g.ctx.vars.length]) (g.ctx.vars.length, xn) b :=
  ⟨h.covered, h.pairs⟩

/-! ## Pushing new references -/

/-- Each reference a value pushed as a new variable holds is a new reference that `NewRefOk`
holds of, rooted at a variable in scope and exclusive as its slot. -/
public def NewRefs (g : Ghost) (st : State) (p : Pushed) : Prop :=
  ∀ x ∈ held p.v, ∃ n, NewRefPush g st n p x ∧ n.root < g.ctx.vars.length

/-- What pushing a value whose references are new references needs. This is proof-only
evidence. -/
public structure NewValue (g : Ghost) (st : State) (p : Pushed) : Prop where
  /-- the value's references are new references -/
  news : NewRefs g st p
  /-- the value's references are apart -/
  apart : heldApart (held p.v) = true
  /-- the value has the shape of its type -/
  shape : shapeOk p.ty p.v = true
  /-- the places the value points at are rooted at variables in scope -/
  scope : ∀ t ∈ p.targets, t.root ≤ g.ctx.vars.length

/-- Pushing a value whose references are new references keeps the invariant. -/
public theorem NewValue.push {g : Ghost} {st : State} {p : Pushed} (h : NewValue g st p)
    {L : List Nat} (hinv : g.Inv (g.liveAfter ++ L) st) :
    (g.pushed p).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push p.v) := by
  have lies :
    ∀ x ∈ held p.v,
      x.span.path.root < st.cells.length ∧ (st.cellAt x.span.path.root).all refFree = true := by
    intro x hx
    obtain ⟨n, hn, hrootLt⟩ := h.news x hx
    rw [hn.sameSpan]
    cases hn.refOk.made with
    | own hroot _
      hcell =>
      refine
        ⟨by
          rw [hroot, hinv.len]
          omega, ?_⟩
      rw [hroot]
      exact hcell
    | via _ _ hc hx hexact _ _ =>
      rw [hexact.root]
      exact
        ⟨root_lt_of_down hinv.down (State.mem_of_cellAt hc) hx,
          (hinv.cells _ (State.mem_of_cellAt hc)).2 _ hx⟩
  exact
    Ghost.Inv.push
      { old := hinv
        apart := h.apart
        shape := h.shape
        scope := h.scope
        liveSub := fun _ hx _ => by
          simp at hx
          exact List.mem_append_left _ (hx.resolve_right (by omega))
        down := pointsBelow_of_held fun x hx => (lies x hx).1
        pointsAt := fun x hx => (lies x hx).2
        covered := fun x hx => by
          obtain ⟨_, hn, _⟩ := h.news x hx
          exact hn.pushed.1
        pairs := fun x hx => by
          obtain ⟨_, hn, _⟩ := h.news x hx
          exact hn.pushed.2 }

/-- Proof-only evidence that a single-reference pushed value matches `n` in scope, held list, and
slot exclusiveness. -/
public structure SingleRefOk (g : Ghost) (n : NewRef) (p : Pushed) : Prop where
  /-- the root variable lies in scope -/
  rootInScope : n.root < g.ctx.vars.length
  /-- the pushed value holds exactly the single span `n.span` -/
  heldSingle : held p.v = [⟨[], n.span⟩]
  /-- the pushed type's root slot exclusiveness matches `n.exclusive` -/
  slotExcl : slotExclusive p.ty [] = n.exclusive

/-- A new reference or slice value that `NewRefOk` holds of, of a type exclusive as it is,
holds only new references. -/
public theorem NewRefOk.single {g : Ghost} {st : State} {n : NewRef} {p : Pushed}
    (h : NewRefOk g st n p.targets) (ok : SingleRefOk g n p) : NewRefs g st p := by
  intro x hx
  rw [ok.heldSingle, List.mem_singleton] at hx
  subst hx
  exact
    ⟨n, ⟨h, rfl, by simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, ok.slotExcl]⟩, ok.rootInScope⟩

/-! ## The borrows -/

/-- `rootPath` on `g.borrowCtx` matches `rootPath` on `g.ctx`. -/
private theorem rootPath_borrowCtx (g : Ghost) : ∀ p, rootPath g.borrowCtx p = rootPath g.ctx p
  | .var _ => rfl
  | .field base _ | .index base _ | .deref base => by simp [rootPath, rootPath_borrowCtx g base]

/-- Every well-typed place's root variable lies within `c.vars.length`. -/
private theorem rootPath_lt {c : Check.Ctx} :
    ∀ {p : Place} {t : Ty}, Check.placeTy c p = .ok t → (rootPath c p).1 < c.vars.length
  | .var _, _, h => by
    obtain ⟨_, hv, _⟩ := placeTy_var.mp h
    have hlt := (List.getElem?_eq_some_iff.mp hv).1
    simp only [rootPath, level]
    omega
  | .field base _, _, h => by
    obtain ⟨_, _, hfld⟩ := placeTy_field h
    exact rootPath_lt (p := base) hfld.1
  | .index base _, _, h => by
    rcases placeTy_index h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact rootPath_lt (p := base) hb
  | .deref base, _, h => by
    obtain ⟨_, hb⟩ := placeTy_deref h
    exact rootPath_lt (p := base) hb

/-- A place's root variable level appears in `placeLevels`. -/
private theorem rootPath_mem_placeLevels (c : Check.Ctx) :
    ∀ p : Place, (rootPath c p).1 ∈ placeLevels c p
  | .var _ => by simp [rootPath, placeLevels]
  | .field base _ | .deref base => rootPath_mem_placeLevels c base
  | .index base _ => List.mem_append_left _ (rootPath_mem_placeLevels c base)

/-- The places a borrow points at are rooted at variables in scope. -/
private theorem borrowTargets_scope {g : Ghost} {ex : Bool} {p : Place} {t : Ty}
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder)
    (hpt : Check.placeTy g.ctx p = .ok t) :
    ∀ x ∈ borrowTargets g.borrowCtx g.loans ex p, x.root ≤ g.ctx.vars.length := by
  intro x hx
  have hlt := rootPath_lt hpt
  simp only [borrowTargets, rootPath_borrowCtx g p, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Nat.le_of_lt hlt
  · exact Nat.le_trans (heldBy_le (fun l hl => (hscope l hl).2) hx) (Nat.le_of_lt hlt)

/-- What the checker gives at a borrow of a place, exclusive when `ex` is set, with the
variables `L` live at it besides those live after it. This is proof-only evidence. -/
private structure BorrowFacts (g : Ghost) (L : List Nat) (ex : Bool) (p : Place) : Prop where
  /-- the place's variables are live -/
  live : ∀ x ∈ placeLevels g.ctx p, x ∈ L
  /-- the checker's access to the place -/
  access : access g.borrowCtx g.loans (g.liveAfter ++ L) ex p = .ok ()

/-- Parameters describing one borrowed place being turned into a `NewRef`. This is data. -/
private structure BorrowCtx where
  /-- the checker state -/
  ghost : Ghost
  /-- variables live at the borrow beyond `ghost.liveAfter` -/
  live : List Nat
  /-- the store -/
  state : State
  /-- whether the borrow is exclusive -/
  exclusive : Bool
  /-- the borrowed place -/
  place : Place
  /-- the resulting span -/
  span : Span
  /-- the full target list recorded for the result -/
  targets : List Target

/-- Proof-only evidence bundling `BorrowFacts`, target inclusion, the invariant, and `Made`. -/
private structure BorrowSetup (b : BorrowCtx) : Prop where
  /-- the checker accepted accessing `b.place` -/
  facts : BorrowFacts b.ghost b.live b.exclusive b.place
  /-- `borrowTargets` for `b.place` is a subset of `b.targets` -/
  targetsSub :
    ∀ t ∈ borrowTargets b.ghost.borrowCtx b.ghost.loans b.exclusive b.place, t ∈ b.targets
  /-- the borrow invariant holds with `b.live` active -/
  inv : b.ghost.Inv (b.ghost.liveAfter ++ b.live) b.state
  /-- the new reference lies at `b.span` as `Made` describes -/
  made :
    Made b.ghost b.state
      ⟨(rootPath b.ghost.ctx b.place).1, (rootPath b.ghost.ctx b.place).2, b.span, b.exclusive⟩

/-- A borrow of a place the checker accepts, which points at the places `borrowTargets` gives,
makes a new reference that `NewRefOk` holds of, given where it lies. -/
private theorem BorrowSetup.newRefOk {b : BorrowCtx} (s : BorrowSetup b) :
    NewRefOk b.ghost b.state
      ⟨(rootPath b.ghost.ctx b.place).1, (rootPath b.ghost.ctx b.place).2, b.span, b.exclusive⟩
      b.targets := by
  have hrp : rootPath b.ghost.borrowCtx b.place = rootPath b.ghost.ctx b.place :=
    rootPath_borrowCtx b.ghost b.place
  refine
    ⟨s.inv.mono fun _ hx =>
        List.mem_append.mpr
          ((List.mem_append.mp hx).imp_right fun hx => by
            rw [List.mem_singleton.mp hx]
            exact s.facts.live _ (rootPath_mem_placeLevels _ b.place)),
      s.made, fun l hl hm hne hr hov => ?_, s.targetsSub _ (by simp [borrowTargets, hrp]),
      fun l hl hh =>
      s.targetsSub _
        (by
          simp only [borrowTargets, hrp, List.mem_cons]
          have hh' : l.holder = (rootPath b.ghost.ctx b.place).1 := hh
          rw [← hh']
          exact .inr (mem_heldBy hl))⟩
  exact
    access_refuses (chk :=
      ⟨b.ghost.borrowCtx, b.ghost.loans, b.ghost.liveAfter ++ b.live, b.exclusive, b.place⟩)
      s.facts.access
      ⟨hl, List.mem_append_left _ hm, by
        rw [hrp]
        exact hne, by
        rw [hrp]
        exact hr, by
        rw [hrp]
        exact hov⟩

/-- Passing `Check.expectWritable` proves `Check.placeWritable` returns `true`. -/
public theorem expectWritable_ok {c : Check.Ctx} {p : Place} {what : String}
    (h : Check.expectWritable c p what = .ok ()) : Check.placeWritable c p = .ok true := by
  unfold Check.expectWritable at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b <;> simp_all [throw_ne_ok]

/-- Inputs to a conditional writability check `if exclusive then expectWritable ...`. This is data. -/
private structure WriteGuard where
  /-- the type-checking context -/
  ctx : Check.Ctx
  /-- whether writability is required -/
  exclusive : Bool
  /-- the place being checked -/
  place : Place
  /-- error message context -/
  what : String

/-- Passing a conditional writability guard yields writability when exclusive and continuation
success. -/
private theorem expectWritableIf_ok {α : Type} {wg : WriteGuard} {k : Unit → Except String α}
    {r : α}
    (h :
      (if wg.exclusive then Check.expectWritable wg.ctx wg.place wg.what >>= k else k ()) = .ok r) :
    (wg.exclusive = true → Check.placeWritable wg.ctx wg.place = .ok true) ∧ k () = .ok r := by
  cases hEx : wg.exclusive
  · simp only [hEx, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun h => absurd h (by decide), h⟩
  · simp only [hEx, ↓reduceIte] at h
    obtain ⟨⟨⟩, hw, hk⟩ := bind_eq_ok h
    exact ⟨fun _ => expectWritable_ok hw, hk⟩

/-- A `throw` bound to any continuation is never equal to `.ok`. -/
private theorem throw_bind_ne {α : Type} {m : String} {k : Unit → Except String α} {r : α} :
    (throw m >>= k) ≠ .ok r := fun h => by
  obtain ⟨_, h, _⟩ := bind_eq_ok h
  exact throw_ne_ok h

/-- A term whose run visits only itself keeps the invariant when its outcomes do. -/
private theorem keeps_one {ctx : Ctx} {e : Exp} (hv : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (h : ∀ g st out, Good g e st → e.eval ctx st = some out → g.post e out = true) : Keeps ctx e :=
  fun g st _ hgood => ⟨by simp [hv, hgood], fun out hout => h g st out (good_iff.mp hgood) hout⟩

/-- Data describing a single-reference borrow, slice, or pair-field read outcome. This is data. -/
private structure SingleBorrow where
  /-- checker state at the term -/
  ghost : Ghost
  /-- the evaluated term -/
  exp : Exp
  /-- the store before evaluation -/
  state : State
  /-- inferred result type of the term -/
  ty : Ty
  /-- type of the borrowed place -/
  placeTy : Ty
  /-- whether the produced reference or slice is exclusive -/
  exclusive : Bool
  /-- the borrowed place -/
  place : Place
  /-- the span of the produced reference or slice -/
  span : Span
  /-- the produced reference or slice value -/
  val : Val

/-- Proof-only evidence that a `SingleBorrow` satisfies every condition needed for `Ghost.post`. -/
private structure SingleBorrowOk (s : SingleBorrow) : Prop where
  /-- the term starts at a good visit -/
  good : Good s.ghost s.exp s.state
  /-- the term has type `some s.ty` -/
  typed : Check.typeOf s.ghost.ctx s.exp = .ok (some s.ty)
  /-- the borrow checker returns `borrowTargets` for `s.place` -/
  borrowed :
    borrowExp s.ghost.borrowCtx s.ghost.loans s.ghost.liveAfter s.exp =
      .ok (borrowTargets s.ghost.borrowCtx s.ghost.loans s.exclusive s.place)
  /-- `s.place` has type `s.placeTy` -/
  placeTyped : Check.placeTy s.ghost.ctx s.place = .ok s.placeTy
  /-- every variable of `s.place` is in `usedLevels` of `s.exp` -/
  liveSub : ∀ x ∈ placeLevels s.ghost.ctx s.place, x ∈ usedLevels s.ghost.ctx s.exp
  /-- the checker accepted accessing `s.place` -/
  access :
    access s.ghost.borrowCtx s.ghost.loans (s.ghost.liveAfter ++ usedLevels s.ghost.ctx s.exp)
        s.exclusive s.place =
      .ok ()
  /-- the new reference lies at `s.span` as `Made` describes -/
  made :
    Made s.ghost s.state
      ⟨(rootPath s.ghost.ctx s.place).1, (rootPath s.ghost.ctx s.place).2, s.span, s.exclusive⟩
  /-- `s.val` holds exactly `s.span` -/
  heldSingle : held s.val = [⟨[], s.span⟩]
  /-- `s.val` has the shape of `s.ty` -/
  shape : shapeOk s.ty s.val = true
  /-- `slotExclusive s.ty []` equals `s.exclusive` -/
  slotExcl : slotExclusive s.ty [] = s.exclusive

/-- Any single-reference borrow satisfying `SingleBorrowOk` satisfies `Ghost.post`. -/
private theorem single_post {s : SingleBorrow} (ok : SingleBorrowOk s) :
    s.ghost.post s.exp ⟨.normal s.val, s.state.tick⟩ = true := by
  have hnr :
    NewRefOk s.ghost s.state
      ⟨(rootPath s.ghost.ctx s.place).1, (rootPath s.ghost.ctx s.place).2, s.span, s.exclusive⟩
      (borrowTargets s.ghost.borrowCtx s.ghost.loans s.exclusive s.place) :=
    BorrowSetup.newRefOk (b :=
      ⟨s.ghost, usedLevels s.ghost.ctx s.exp, s.state, s.exclusive, s.place, s.span,
        borrowTargets s.ghost.borrowCtx s.ghost.loans s.exclusive s.place⟩)
      ⟨⟨ok.liveSub, ok.access⟩, fun _ h => h, ok.good.inv, ok.made⟩
  refine post_normal.mpr ⟨_, _, ok.typed, ok.borrowed, ?_⟩
  exact
    Ghost.Inv.ofCells
      (NewValue.push (p := ⟨s.ty, .local, _, s.val⟩)
        ⟨hnr.single ⟨rootPath_lt ok.placeTyped, ok.heldSingle, ok.slotExcl⟩, by
          simp [ok.heldSingle, heldApart], ok.shape,
          borrowTargets_scope ok.good.inv.scope ok.placeTyped⟩
        ok.good.inv)
      rfl

/-- A borrow keeps the invariant. -/
public theorem borrow_keeps (ctx : Ctx) (ex : Bool) (p : Place) : Keeps ctx (.borrow ex p) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨hw, ht'⟩ := expectWritableIf_ok (wg := ⟨g.ctx, ex, p, "`&mut`"⟩) ht'
  obtain ⟨hfree, rfl⟩ : Lower.Ty.holdsRef tp = false ∧ t = some (.ref ex tp) := by
    split at ht'
    · exact absurd ht' throw_bind_ne
    · exact ⟨by simpa using ‹¬Lower.Ty.holdsRef tp = true›, pure_eq_ok ht'⟩
  have hb' := hb
  simp only [borrowExp, Ghost.usedLevels_borrowCtx] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  simp only [Exp.eval, Option.map_eq_some_iff] at hout
  obtain ⟨R, hres, rfl⟩ := hout
  exact
    single_post (s := ⟨g, .borrow ex p, st, .ref ex tp, tp, ex, p, ⟨R, none⟩, .ref R⟩)
      ⟨hgood, ht, hb, hpt, fun _ h => h, accessPlace_access hacc,
        (resolve_made (r :=
            ⟨g, g.liveAfter ++ usedLevels g.ctx (.borrow ex p), st, ctx.width, ex, none⟩) hgood.inv
            ⟨⟨tp, hpt, hfree⟩, hres⟩ hw).1,
        rfl, by simp [shapeOk, hfree], rfl⟩

/-- A slice accepted by `borrowExp` checks `accessPlace` on the base place and returns
`borrowTargets`. -/
private theorem borrowExp_slice_ok {g : Ghost} {ex : Bool} {p : Place} {lo hi : Atom}
    {targets : List Target}
    (hb : borrowExp g.borrowCtx g.loans g.liveAfter (.slice ex p lo hi) = .ok targets) :
    access g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx (.slice ex p lo hi)) ex p = .ok () ∧
      targets = borrowTargets g.borrowCtx g.loans ex p := by
  simp only [borrowExp, Ghost.usedLevels_borrowCtx] at hb
  obtain ⟨⟨⟩, hacc, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨⟩, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨⟩, _, hb⟩ := bind_eq_ok hb
  exact ⟨accessPlace_access hacc, pure_eq_ok hb⟩

/-- A slice keeps the invariant: a slice of an array is a new reference to the array's place,
and a slice of a slice lies inside the slice it is taken from. -/
public theorem slice_keeps (ctx : Ctx) (ex : Bool) (p : Place) (lo hi : Atom) :
    Keeps ctx (.slice ex p lo hi) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok (expectAtom_bind (expectAtom_bind ht'))
  obtain ⟨hacc, rfl⟩ := borrowExp_slice_ok hb
  have hshape := fun {path} (h : p.resolve ctx.width st = some path) =>
    (resolve_placeAt hgood.inv hpt h).shape
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i path l h hres _ _
  split at ht'
  · rename_i elem n
    have hfree := (place_ref_cases hgood.inv hpt).1.arr
    obtain ⟨hw, ht'⟩ := expectWritableIf_ok (wg := ⟨g.ctx, ex, p, "`&mut` slice"⟩) ht'
    obtain rfl := pure_eq_ok ht'
    split at hout <;> try contradiction
    · split at hout <;> cases hout
      exact
        single_post (s :=
          ⟨g, .slice ex p lo hi, st, .slice ex elem, .arr elem n, ex, p, ⟨path, some (l, h - l)⟩,
            .slice path l (h - l)⟩)
          ⟨hgood, ht, hb, hpt, fun x hx => by simp [usedLevels, hx], hacc,
            (resolve_made (r :=
                ⟨g, g.liveAfter ++ usedLevels g.ctx (.slice ex p lo hi), st, ctx.width, ex,
                  some (l, h - l)⟩)
                hgood.inv ⟨⟨_, hpt, hfree⟩, hres⟩ hw).1,
            rfl, by simpa [shapeOk, Lower.Ty.holdsRef] using hfree, rfl⟩
    · have hrf := refFree_of_shapeOk hfree (hshape hres _ ‹_›)
      simp [refFree, pointsBelow] at hrf
  · rename_i ex' elem
    obtain ⟨hex', rfl⟩ : (ex = true → ex' = true) ∧ t = some (.slice ex elem) := by
      split at ht'
      · exact absurd ht' throw_bind_ne
      · rename_i hn
        exact ⟨fun h => by simpa [h] using hn, pure_eq_ok ht'⟩
    split at hout <;> try contradiction
    · have hsh := hshape hres _ ‹_›
      simp [shapeOk] at hsh
    · rename_i array start len hsl
      split at hout <;> cases hout
      obtain ⟨cell, sel, rs⟩ :=
        ref_slot (rp := ⟨ctx.width, p, .slice ex' elem, path, ⟨array, some (start, len)⟩⟩)
          ⟨hgood.inv, hpt, hres, ⟨_, hsl, rfl⟩⟩
      exact
        single_post (s :=
          ⟨g, .slice ex p lo hi, st, .slice ex elem, .slice ex' elem, ex, p,
            ⟨array, some (start + l, h - l)⟩, .slice array (start + l) (h - l)⟩)
          ⟨hgood, ht, hb, hpt, fun x hx => by simp [usedLevels, hx], hacc,
            rs.slot.copy (span := ⟨array, some (start + l, h - l)⟩) (ex := ex)
              ⟨rfl, fun _ =>
                touches_within
                  (.whole rfl rfl (.inr ⟨start, len, _, _, rfl, rfl, by omega, by omega⟩)),
                fun hexx => by simp [rs.excl, slotExclusive, hex' hexx]⟩,
            rfl, by simp [shapeOk, (place_ref_cases hgood.inv hpt).1.slice], rfl⟩
  · exact absurd ht' throw_ne_ok

/-- Proof-only evidence extracted from a well-typed and borrow-checked `.borrow2 p q`. -/
private structure Borrow2Ok (g : Ghost) (p q : Place) (t : Option Ty) (targets : List Target)
    (tp tq : Ty) : Prop where
  /-- `p` has type `tp` -/
  placeTyP : Check.placeTy g.ctx p = .ok tp
  /-- `q` has type `tq` -/
  placeTyQ : Check.placeTy g.ctx q = .ok tq
  /-- `p` is writable -/
  writableP : Check.expectWritable g.ctx p "a double borrow" = .ok ()
  /-- `q` is writable -/
  writableQ : Check.expectWritable g.ctx q "a double borrow" = .ok ()
  /-- `tp` holds no reference -/
  noRefP : Lower.Ty.holdsRef tp = false
  /-- `tq` holds no reference -/
  noRefQ : Lower.Ty.holdsRef tq = false
  /-- the inferred result type is a pair of exclusive references -/
  resTy : t = some (.pair (.ref true tp) (.ref true tq))
  /-- the checker accepted accessing `p` -/
  accessP :
    accessPlace g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx (.borrow2 p q)) true p = .ok ()
  /-- the checker accepted accessing `q` -/
  accessQ :
    accessPlace g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx (.borrow2 p q)) true q = .ok ()
  /-- the borrow targets equal the concatenation of `p`'s and `q`'s targets -/
  targetsEq :
    targets = borrowTargets g.borrowCtx g.loans true p ++ borrowTargets g.borrowCtx g.loans true q

/-- Unpacks typing and borrow-checking of `.borrow2 p q` into `Borrow2Ok`. -/
private theorem borrow2_checks_ok {g : Ghost} {p q : Place} {t : Option Ty} {targets : List Target}
    (ht : Check.typeOf g.ctx (.borrow2 p q) = .ok t)
    (hb : borrowExp g.borrowCtx g.loans g.liveAfter (.borrow2 p q) = .ok targets) :
    ∃ tp tq, Borrow2Ok g p q t targets tp tq := by
  simp only [Check.typeOf] at ht
  obtain ⟨tp, hpt, ht⟩ := bind_eq_ok ht
  obtain ⟨tq, hqt, ht⟩ := bind_eq_ok ht
  obtain ⟨⟨⟩, hwp, ht⟩ := bind_eq_ok ht
  obtain ⟨⟨⟩, hwq, ht⟩ := bind_eq_ok ht
  have htp : t = some (.pair (.ref true tp) (.ref true tq)) := by
    split at ht <;>
      first
      | exact absurd ht throw_bind_ne
      | exact pure_eq_ok ht
  simp only [borrowExp, placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl, hpt, hqt,
    Ghost.usedLevels_borrowCtx, bind, Except.bind] at hb
  split at hb <;> try exact absurd hb throw_ne_ok
  rename_i hrefs
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrefs
  obtain ⟨⟨⟩, haccp, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨⟩, haccq, hb⟩ := bind_eq_ok hb
  exact ⟨tp, tq, ⟨hpt, hqt, hwp, hwq, hrefs.1, hrefs.2, htp, haccp, haccq, pure_eq_ok hb⟩⟩

/-- A double borrow keeps the invariant: each of its two references is a new reference, and the
two do not touch. -/
public theorem borrow2_keeps (ctx : Ctx) (p q : Place) : Keeps ctx (.borrow2 p q) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tp, tq, b2⟩ := borrow2_checks_ok ht hb
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i pp qq hrp hrq
  split at hout <;> cases hout
  rename_i hdis
  let live := usedLevels g.ctx (.borrow2 p q)
  have hmkP :
    NewRefOk g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, ⟨pp, none⟩, true⟩ targets :=
    BorrowSetup.newRefOk (b := ⟨g, live, st, true, p, ⟨pp, none⟩, targets⟩)
      ⟨⟨fun _ => List.mem_append_left _, accessPlace_access b2.accessP⟩, fun _ h => by
        rw [b2.targetsEq]
        exact List.mem_append_left _ h, hgood.inv,
        (resolve_made (r := ⟨g, g.liveAfter ++ live, st, ctx.width, true, none⟩) hgood.inv
            ⟨⟨tp, b2.placeTyP, b2.noRefP⟩, hrp⟩ fun _ => expectWritable_ok b2.writableP).1⟩
  have hmkQ :
    NewRefOk g st ⟨(rootPath g.ctx q).1, (rootPath g.ctx q).2, ⟨qq, none⟩, true⟩ targets :=
    BorrowSetup.newRefOk (b := ⟨g, live, st, true, q, ⟨qq, none⟩, targets⟩)
      ⟨⟨fun _ => List.mem_append_right _, accessPlace_access b2.accessQ⟩, fun _ h => by
        rw [b2.targetsEq]
        exact List.mem_append_right _ h, hgood.inv,
        (resolve_made (r := ⟨g, g.liveAfter ++ live, st, ctx.width, true, none⟩) hgood.inv
            ⟨⟨tq, b2.placeTyQ, b2.noRefQ⟩, hrq⟩ fun _ => expectWritable_ok b2.writableQ).1⟩
  refine
    post_normal.mpr
      ⟨_, _, by rw [ht, b2.resTy], hb,
        .ofCells
          (NewValue.push (p := ⟨_, .local, targets, .agg [.ref pp, .ref qq]⟩)
            ⟨fun x hx => ?_, ?_, by simp [shapeOk, refPair, b2.noRefP, b2.noRefQ], fun _ hx => by
              rw [b2.targetsEq] at hx
              exact
                (List.mem_append.mp hx).elim (borrowTargets_scope hgood.inv.scope b2.placeTyP _)
                  (borrowTargets_scope hgood.inv.scope b2.placeTyQ _)⟩
            hgood.inv)
          rfl⟩
  · simp only [held, heldElems] at hx
    simp at hx
    rcases hx with rfl | rfl
    · exact
        ⟨_,
          ⟨hmkP, rfl, by
            simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, slotExclusive, fieldExclusive]⟩,
          rootPath_lt b2.placeTyP⟩
    · exact
        ⟨_,
          ⟨hmkQ, rfl, by
            simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, slotExclusive, fieldExclusive]⟩,
          rootPath_lt b2.placeTyQ⟩
  · simp [Path.disjoint, held, heldElems, heldApart, Span.touches] at hdis ⊢
    rcases hdis with h | h <;> simp [h]

/-! ## Reads -/

/-- Inputs describing a variable read evaluation. This is data. -/
private structure ReadVarCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- checker state at the read -/
  ghost : Ghost
  /-- store before the read -/
  state : State
  /-- De Bruijn index of the variable being read -/
  idx : Nat
  /-- resolved path of the variable place -/
  path : Path
  /-- value read from the store -/
  val : Val

/-- Proof-only evidence that the variable read in `r` is well-checked, in scope, and evaluates
to `r.val`. -/
private structure ReadVarOk (r : ReadVarCtx) : Prop where
  /-- the read is a good visit -/
  good : Good r.ghost (.read (.var r.idx)) r.state
  /-- the variable index lies in scope -/
  inScope : r.idx < r.ghost.ctx.vars.length
  /-- the variable place resolves to `r.path` -/
  resolved : (Place.var r.idx).resolve r.ctx.width r.state = some r.path
  /-- reading `r.path` produces `r.val` -/
  got : r.state.get r.path = some r.val

/-- Reading a variable place reduces to `var_keeps` because `.read (.var idx)` and `.atom (.var idx)`
have identical checks and evaluation. -/
private theorem read_var_post {r : ReadVarCtx} (ok : ReadVarOk r) :
    r.ghost.post (.read (.var r.idx)) ⟨.normal r.val, r.state.tick⟩ = true := by
  have htyA :
    Check.typeOf r.ghost.ctx (.atom (.var r.idx)) =
      Check.typeOf r.ghost.ctx (.read (.var r.idx)) := by
    simp [Check.typeOf, Check.atomTy, Check.placeTy, Check.placeWritable.placeTy]
  have hbA :
    borrowExp r.ghost.borrowCtx r.ghost.loans r.ghost.liveAfter (.atom (.var r.idx)) =
      borrowExp r.ghost.borrowCtx r.ghost.loans r.ghost.liveAfter (.read (.var r.idx)) := by
    simp [borrowExp, usedLevels, placeLevels, atomLevels]
  rw [← post_congr _ htyA hbA]
  refine
    (var_keeps r.ctx r.idx r.ghost r.state (fun _ hs => by simp [Exp.callees] at hs)
          (good_iff.mpr
            ⟨by simpa [usedLevels, placeLevels, atomLevels] using ok.good.inv, by
              rw [htyA]
              exact ok.good.typed, by
              rw [hbA]
              exact ok.good.borrowed⟩)).2
      _ ?_
  have hrv : r.path = ⟨r.ghost.base + level r.ghost.ctx r.idx, []⟩ :=
    resolve_var (r := ⟨r.ctx.width, r.idx, r.path⟩) ok.good.inv.len ok.inScope ok.resolved
  have hget := ok.got
  rw [hrv, State.get_eq, cellAt_var ok.good.inv.len ok.inScope] at hget
  cases hc : r.state.cells[r.idx]? <;> simp_all [Exp.eval, Atom.eval, Val.get, Outcome.value]

/-- A read of a place keeps the invariant: a value without references holds none, a read of a
variable is a copy of it, and a read of a field of a pair is a new reference that copies the
pair's reference there. -/
public theorem read_keeps (ctx : Ctx) (p : Place) : Keeps ctx (.read p) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ty, rd⟩ := readChecked_ok hb
  have hpt : Check.placeTy g.ctx p = .ok ty := by
    rw [← placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl]
    exact rd.placeTy
  have hacc :
    access g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx (.read p)) (holdsExclusive ty) p =
      .ok () := by
    have ha := rd.access
    rw [Ghost.usedLevels_borrowCtx] at ha
    exact ha
  have htyR : Check.typeOf g.ctx (.read p) = .ok (some ty) := by
    simp [Check.typeOf, hpt, bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i path hres
  obtain ⟨v, hget, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hplace := resolve_placeAt hgood.inv hpt hres
  cases hr : Lower.Ty.holdsRef ty
  · have htargets := rd.targets
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets
    subst htargets
    exact
      hgood.inv.tick.postRefFree (res := ⟨.read p, ty, v⟩)
        ⟨htyR, hb, refFree_of_shapeOk hr (hplace.shape v hget), hr, fun _ => List.mem_append_left _⟩
  rcases (place_ref_cases hgood.inv hpt).2 hr with ⟨idx, rfl⟩ | ⟨pf, hpf⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hpt
    exact
      read_var_post (r := ⟨ctx, g, st, idx, path, v⟩)
        ⟨hgood, (List.getElem?_eq_some_iff.mp hvar).1, hres, hget⟩
  · obtain ⟨tyT, rfl⟩ : ∃ tyT, ty = .ref true tyT := by
      rcases hpf.selected with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨hyFree, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
    obtain ⟨cell, sel, rs⟩ :=
      ref_slot (rp := ⟨ctx.width, p, .ref true tyT, path, ⟨target, none⟩⟩)
        ⟨hgood.inv, hpt, hres, ⟨_, hget, rfl⟩⟩
    obtain rfl : targets = borrowTargets g.borrowCtx g.loans true p := by
      rw [rd.targets]
      simp [Lower.Ty.holdsRef, holdsExclusive, borrowTargets]
    exact
      single_post (s :=
        ⟨g, .read p, st, .ref true tyT, .ref true tyT, true, p, ⟨target, none⟩, .ref target⟩)
        ⟨hgood, htyR, hb, hpt, fun x hx => by simpa [usedLevels] using hx, hacc,
          rs.slot.copy (span := ⟨target, none⟩) (ex := true)
            ⟨rfl, fun _ h => h, by simp [rs.excl, slotExclusive]⟩,
          rfl, by simp [shapeOk, hyFree], rfl⟩

end Millipede.Borrow.NoAlias
