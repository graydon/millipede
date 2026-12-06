module

public import Millipede.Compile.BorrowSoundSteps2
public import Millipede.Compile.BorrowSoundCall

/-!
# Borrows keep the invariant

A borrow, a double borrow and a slice push a new reference whose loans are the place's root
variable at the place's steps and the loans of that variable. `resolve_made` proves where the
new reference lies, `Made`: in the root variable's own cell, which then holds no reference, at
the path the steps give exactly, or through a reference or slice that a slot of the root
variable holds, `Slot`, which `ref_slot` finds, at a path the steps after the slot give exactly,
inside it. `NewRefOk.covered` and `NewRefOk.pairs` prove from it and from the checker's access to
the place that the new reference is covered and linked to every live reference it touches, and
`NewValue.push` that pushing new references keeps the invariant. `borrow_keeps`,
`borrow2_keeps` and `slice_keeps` put this together for the three terms, and `read_keeps` for a
read, whose value is a new reference when it is a field of a pair of references.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Where a new reference lies -/

/-- A new reference the checker records as borrowing a place: the level of the place's root
variable, the steps from it, the span the reference passes, and whether it is exclusive. This
is data. -/
structure NewRef where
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
inductive Made (g : Ghost) (st : State) (n : NewRef) : Prop
  /-- in the root variable's own cell -/
  | own (hroot : n.span.path.root = g.base + n.root) (hexact : Exact n.steps n.span.path.sel)
      (hcell : (st.cellAt (g.base + n.root)).all refFree = true)
  /-- through a reference or slice the root variable holds -/
  | via (cell : Val) (x : Held) (hcell : st.cellAt (g.base + n.root) = some cell)
      (hx : x ∈ held cell) (hexact : ExactVia x n.steps n.span.path)
      (hwithin : Within n.span x.span) (hex : n.exclusive = true → g.exclusiveAt n.root x = true)

theorem afterSlot_append :
    ∀ {sel : List Nat} {steps : List Step} {a : Step} {t more : List Step},
      afterSlot sel steps = some (a :: t) → afterSlot sel (steps ++ more) = some (a :: t ++ more)
  | [], _, _, _, _, h => by simp_all [afterSlot]
  | _ :: _, [], _, _, _, h => by simp [afterSlot] at h
  | k :: sel, .field j :: steps, a, t, more, h => by
    simp only [afterSlot, List.cons_append] at h ⊢
    split at h
    · simp only [‹(k == j) = true›, ↓reduceIte]; exact afterSlot_append h
    · cases h
  | _ :: _, .index _ :: _, _, _, _, h | _ :: _, .deref :: _, _, _, _, h => by simp [afterSlot] at h

/-- Steps that stop at or above a slot are no more than the slot's selectors. -/
theorem afterSlot_len : ∀ {sel : List Nat} {steps : List Step}, afterSlot sel steps = some [] →
    steps.length ≤ sel.length
  | [], _, h => by simp_all [afterSlot]
  | _ :: _, [], _ => by simp
  | k :: sel, .field j :: steps, h => by
    simp only [afterSlot] at h
    split at h
    · simpa using afterSlot_len h
    · cases h
  | _ :: _, .index _ :: _, h | _ :: _, .deref :: _, h => by simp [afterSlot] at h

/-- The steps that select a slot field by field, and then go on, go on after the slot. -/
theorem afterSlot_map (t : List Step) :
    ∀ sel : List Nat, afterSlot sel (sel.map .field ++ t) = some t
  | [] => rfl
  | k :: sel => by simp [afterSlot, afterSlot_map t sel]

/-- One more step after a path reached through a reference reaches the path one selector
longer. -/
theorem ExactVia.snoc {x : Held} {steps : List Step} {p : Path} (h : ExactVia x steps p)
    (hnc : x.sel.length < steps.length) {s : Step} {j : Nat} (hs : stepMay s j = true) :
    ExactVia x (steps ++ [s]) ⟨p.root, p.sel ++ [j]⟩ := by
  obtain ⟨t, ht, hte⟩ := h.tail
  have hdrop : (p.sel ++ [j]).drop x.span.path.sel.length =
      p.sel.drop x.span.path.sel.length ++ [j] :=
    List.drop_append_of_le_length h.below.length_le
  refine ⟨h.root, h.below.trans (List.prefix_append _ _), ?_⟩
  cases hte with
  | copy => exact absurd (afterSlot_len ht) (by omega)
  | deref hrun hexact => exact ⟨_, afterSlot_append ht, .deref hrun (hdrop ▸ hexact.snoc hs)⟩
  | index hrun hlt hd hmay hexact =>
    exact ⟨_, afterSlot_append ht, .index hrun hlt (by rw [hdrop, hd]; rfl) hmay (hexact.snoc hs)⟩

/-- A path reached through a reference by a dereference or an index lies inside the
reference. -/
theorem within_of_exactVia {x : Held} {steps : List Step} {p : Path} (h : ExactVia x steps p)
    (hnc : x.sel.length < steps.length) (run : Option (Nat × Nat)) :
    Within ⟨p, run⟩ x.span := by
  obtain ⟨t, ht, hte⟩ := h.tail
  obtain ⟨u, hu⟩ := h.below
  cases hte with
  | copy => exact absurd (afterSlot_len ht) (by omega)
  | deref hrun _ =>
    rcases u with _ | ⟨j, u⟩
    · exact .whole h.root (by simpa using hu.symm) (.inl hrun)
    · exact .below j u h.root hu.symm (by simp [Span.hasElem, hrun])
  | index hrun hlt hd _ _ =>
    rw [← hu, List.drop_left] at hd
    subst hd
    exact .below _ _ h.root hu.symm (by simp [Span.hasElem, hrun]; omega)

/-- One more step below where a new reference lies lies there too, when the references of the
root variable's cell lie above the steps. -/
theorem Made.snoc {g : Ghost} {st : State} {n : NewRef} (hm : Made g st n)
    (hlen : ∀ cell x, st.cellAt (g.base + n.root) = some cell → x ∈ held cell →
      x.sel.length < n.steps.length) {s : Step} {j : Nat} (hs : stepMay s j = true)
    (run : Option (Nat × Nat)) :
    Made g st ⟨n.root, n.steps ++ [s], ⟨⟨n.span.path.root, n.span.path.sel ++ [j]⟩, run⟩,
      n.exclusive⟩ := by
  cases hm with
  | own hroot hexact hcell => exact .own hroot (hexact.snoc hs) hcell
  | via cell x hc hx hexact _ hex =>
    have hnc := hlen cell x hc hx
    exact .via cell x hc hx (hexact.snoc hnc hs)
      (within_of_exactVia (hexact.snoc hnc hs) (by simp; omega) run) hex

/-- A place the checks accept, of a type without references, and the path it resolves to. This
is proof-only evidence. -/
structure PlaceOk (g : Ghost) (st : State) (width : Width) (p : Place) (R : Path) : Prop where
  /-- the place has a type without references -/
  ty : ∃ t, Check.placeTy g.ctx p = .ok t ∧ Lower.Ty.holdsRef t = false
  /-- the place resolves to the path -/
  resolved : p.resolve width st = some R

/-- A slot of the cell of the root variable `rp.1` that holds the reference or slice `x` and no
reference below it, and that the steps `rp.2` select. This is proof-only evidence. -/
structure Slot (g : Ghost) (st : State) (rp : Nat × List Step) (cell : Val) (x : Held) :
    Prop where
  /-- the root variable's cell -/
  cellAt : st.cellAt (g.base + rp.1) = some cell
  /-- the cell holds `x` -/
  mem : x ∈ held cell
  /-- the cell holds no reference below `x`'s slot -/
  above : ∀ y ∈ held cell, y.sel.length ≤ x.sel.length
  /-- the steps select the slot -/
  steps : rp.2 = x.sel.map .field

theorem resolve_field {width : Width} {st : State} {base : Place} {k : Nat} {R : Path}
    (h : (Place.field base k).resolve width st = some R) :
    ∃ bp, base.resolve width st = some bp ∧ R = ⟨bp.root, bp.sel ++ [k]⟩ := by
  simp only [Place.resolve] at h
  split at h <;> cases h
  exact ⟨_, by assumption, rfl⟩

/-- A place whose value is a reference or slice is a slot of its root variable's cell, as only
a variable or a field of a pair of references holds one, exclusive as the place's type is. -/
theorem ref_slot {g : Ghost} {live : List Nat} {st : State} {width : Width} {p : Place} {t : Ty}
    {bp : Path} {sp : Span} (hinv : g.Inv live st) (ht : Check.placeTy g.ctx p = .ok t)
    (hres : p.resolve width st = some bp) (hv : ∃ v, st.get bp = some v ∧ held v = [⟨[], sp⟩]) :
    ∃ cell sel, Slot g st (rootPath g.ctx p) cell ⟨sel, sp⟩ ∧
      g.exclusiveAt (rootPath g.ctx p).1 ⟨sel, sp⟩ = slotExclusive t [] := by
  obtain ⟨v, hget, hv⟩ := hv
  cases hr : Lower.Ty.holdsRef t
  · have := held_of_refFree _ (refFree_of_shapeOk hr ((resolve_placeAt hinv ht hres).shape v hget))
    simp [hv] at this
  rcases (place_ref_cases hinv ht).2 hr with ⟨idx, rfl⟩ | ⟨idx, k, var, a, b, rfl, hvar, hvty, hk⟩
  · -- a variable that holds a reference or slice
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht
    obtain ⟨cell, hcell, -⟩ := hinv.varCell hvar
    rw [hinv.resolve_var (List.getElem?_eq_some_iff.mp hvar).1 hres, State.get_eq] at hget
    simp only [hcell, Option.bind_some, Val.get, Option.some.injEq] at hget
    subst hget
    exact ⟨_, [], ⟨hcell, by simp [hv], by simp [hv], rfl⟩,
      by simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar]⟩
  · -- a field of a pair of references
    obtain ⟨cell, hcell, hshape⟩ := hinv.varCell hvar
    rw [hvty] at hshape
    obtain ⟨_, _, p0, q0, rfl⟩ := shapeOk_pair hshape
    obtain ⟨bp', hbp', rfl⟩ := resolve_field hres
    rw [hinv.resolve_var (List.getElem?_eq_some_iff.mp hvar).1 hbp', State.get_eq, hcell] at hget
    refine ⟨.agg [.ref p0, .ref q0], [k], ?_⟩
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.get] at hget <;> subst hget <;>
      simp [held] at hv <;> subst hv <;>
      exact ⟨⟨hcell, by simp [held, heldElems], by simp [held, heldElems], rfl⟩,
        by simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar, hvty, slotExclusive,
          fieldExclusive]⟩

/-- A new reference one step past a slot that holds a reference or slice lies through it, and
the references of the slot's cell lie above its steps. -/
theorem Slot.made {g : Ghost} {st : State} {rp : Nat × List Step} {cell : Val} {x : Held}
    (h : Slot g st rp cell x) {s : Step} {path : Path} (hte : TailExact x path [s])
    (hpath : path.root = x.span.path.root ∧ x.span.path.sel <+: path.sel) {ex : Bool}
    (hex : ex = true → g.exclusiveAt rp.1 x = true) (run : Option (Nat × Nat)) :
    Made g st ⟨rp.1, rp.2 ++ [s], ⟨path, run⟩, ex⟩ ∧
      ∀ c y, st.cellAt (g.base + rp.1) = some c → y ∈ held c → y.sel.length < (rp.2 ++ [s]).length := by
  have hexact : ExactVia x (rp.2 ++ [s]) path :=
    ⟨hpath.1, hpath.2, ⟨_, h.steps ▸ afterSlot_map _ _, hte⟩⟩
  refine ⟨.via cell x h.cellAt h.mem hexact (within_of_exactVia hexact (by simp [h.steps]) run) hex,
    fun c y hc hy => ?_⟩
  rw [h.cellAt] at hc
  cases hc
  have := h.above y hy
  simp [h.steps]
  omega

/-- A new reference that copies the reference or slice of a slot, or lies inside it, lies
through it. -/
theorem Slot.copy {g : Ghost} {st : State} {rp : Nat × List Step} {cell : Val} {x : Held}
    (h : Slot g st rp cell x) {X : Span} (hX : X.path = x.span.path) (hw : Within X x.span)
    {ex : Bool} (hex : ex = true → g.exclusiveAt rp.1 x = true) : Made g st ⟨rp.1, rp.2, X, ex⟩ :=
  .via cell x h.cellAt h.mem ⟨by rw [hX], by rw [hX]; exact List.prefix_refl _, ⟨[], by simpa [h.steps] using afterSlot_map [] x.sel,
    .copy (by rw [hX])⟩⟩ hw hex

/-- Where the path a place resolves to lies: `Made`, for every run, and the references of the
place's root variable lie above the place's steps. -/
theorem resolve_made {g : Ghost} {live : List Nat} {st : State} {width : Width} {ex : Bool}
    (hinv : g.Inv live st) (run : Option (Nat × Nat)) :
    ∀ {p : Place} {R : Path}, PlaceOk g st width p R →
      (ex = true → Check.placeWritable g.ctx p = .ok true) →
      Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, ⟨R, run⟩, ex⟩ ∧
        ∀ cell x, st.cellAt (g.base + (rootPath g.ctx p).1) = some cell → x ∈ held cell →
          x.sel.length < (rootPath g.ctx p).2.length
  | .var idx, R, ⟨⟨t, ht, hfree⟩, hres⟩, _ => by
    -- a variable of a type without references holds none
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht
    obtain ⟨cell, hcell, hshape⟩ := hinv.varCell hvar
    rw [hinv.resolve_var (List.getElem?_eq_some_iff.mp hvar).1 hres]
    have hfc := refFree_of_shapeOk hfree hshape
    refine ⟨.own rfl ⟨rfl, rfl⟩ (by simp [rootPath, hcell, hfc]), fun c x hc hx => ?_⟩
    simp only [rootPath, hcell, Option.some.injEq] at hc
    subst hc
    simp [held_of_refFree _ hfc] at hx
  | .field base k, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    -- a field of a structure without references
    obtain ⟨fs, l, htb, hk⟩ := placeTy_field ht
    obtain ⟨bp, hbp, rfl⟩ := resolve_field hres
    have hbfree : Lower.Ty.holdsRef (.struct fs l) = false := by
      rcases (place_ref_cases hinv htb).1.struct with ⟨a, b, hpair, -, -⟩ | h
      · obtain ⟨rfl, rfl⟩ := refPair_eq hpair
        rcases pair_get hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Lower.Ty.holdsRef] at hfree
      · exact h
    obtain ⟨hm, hlen⟩ := resolve_made hinv run ⟨⟨_, htb, hbfree⟩, hbp⟩ hw
    exact ⟨hm.snoc hlen (s := .field k) (by simp [stepMay]) run,
      fun c x hc hx => by simpa [rootPath] using Nat.lt_succ_of_lt (hlen c x hc hx)⟩
  | .index base a, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    simp only [Place.resolve] at hres
    split at hres
    case h_2 => cases hres
    rename_i bp i hbp hi
    have hmay : ∀ start, indexMay a start (start + i) = true ∧ stepMay (.index a) i = true := by
      intro start
      cases a with
      | lit s j =>
        simp only [Atom.evalScalar, Atom.eval] at hi
        by_cases hj : j < s.size width <;> simp_all [indexMay, stepMay]
      | _ => simp [indexMay, stepMay]
    rcases placeTy_index ht with ⟨n, htb⟩ | ⟨exb, htb⟩
    · -- an element of an array without references
      have hbfree := (place_ref_cases hinv htb).1.arr
      split at hres
      · split at hres <;> cases hres
        obtain ⟨hm, hlen⟩ := resolve_made hinv run ⟨⟨_, htb, hbfree⟩, hbp⟩ fun he => by
          simpa [Check.placeWritable, htb, bind, Except.bind] using hw he
        exact ⟨hm.snoc hlen (hmay 0).2 run,
          fun c x hc hx => by simpa [rootPath] using Nat.lt_succ_of_lt (hlen c x hc hx)⟩
      · have := refFree_of_shapeOk hbfree ((resolve_placeAt hinv htb hbp).shape _ ‹_›)
        simp [refFree, pointsBelow] at this
      · cases hres
    · -- an element of a slice, which a slot holds
      split at hres
      · obtain ⟨_, _, _, _, h⟩ := shapeOk_slice ((resolve_placeAt hinv htb hbp).shape _ ‹_›)
        cases h
      · rename_i array start len hsl
        split at hres <;> cases hres
        obtain ⟨cell, sel, hs, hex⟩ := ref_slot hinv htb hbp ⟨_, hsl, rfl⟩
        exact hs.made (path := ⟨array.root, array.sel ++ [start + i]⟩)
          (.index (sel := []) rfl ‹_› (by simp) (hmay start).1 ⟨rfl, rfl⟩)
          ⟨rfl, List.prefix_append _ _⟩ (fun he => by
            simpa [hex, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
              Except.pure] using hw he) run
      · cases hres
  | .deref base, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    -- a dereference lands through a reference that a slot holds
    obtain ⟨exb, htb⟩ := placeTy_deref ht
    simp only [Place.resolve] at hres
    split at hres
    case h_2 => cases hres
    rename_i bp hbp
    split at hres <;> cases hres
    obtain ⟨cell, sel, hs, hex⟩ := ref_slot hinv htb hbp ⟨_, ‹_›, rfl⟩
    exact hs.made (.deref rfl ⟨by simp [stepsMatch], by simp⟩) ⟨rfl, List.prefix_refl _⟩
      (fun he => by
        simpa [hex, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
          Except.pure] using hw he) run

/-! ## A new reference is covered and linked -/

/-- What a new reference needs of the checker's state and the store at its borrow, given the
places the checker says it points at. This is proof-only evidence. -/
structure NewRefOk (g : Ghost) (st : State) (n : NewRef) (targets : List Target) : Prop where
  /-- the invariant, with the root variable live -/
  inv : g.Inv (g.liveAfter ++ [n.root]) st
  /-- where the new reference lies -/
  made : Made g st n
  /-- the checker's access to the place refuses every live loan of another holder on it, unless
  both are shared -/
  access : ∀ l ∈ g.loans, l.holder ∈ g.liveAfter → l.holder ≠ n.root → l.target.root = n.root →
    overlap l.target.path n.steps = true → l.target.exclusive = false ∧ n.exclusive = false
  /-- the new reference borrows the place -/
  own : (⟨n.root, n.steps, n.exclusive⟩ : Target) ∈ targets
  /-- the new reference points where the root variable's loans point -/
  inherits : ∀ l ∈ g.loans, l.holder = n.root → l.target ∈ targets

theorem State.mem_of_cellAt {st : State} {lvl : Nat} {c : Val} (h : st.cellAt lvl = some c) :
    c ∈ st.cells := by
  unfold State.cellAt at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

theorem Ghost.Inv.lt_of_cellAt {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {r : Nat} {c : Val} (hc : st.cellAt (g.base + r) = some c) : r < g.ctx.vars.length := by
  have := h.len
  unfold State.cellAt at hc
  split at hc
  · omega
  · cases hc

/-- A new reference is covered by its own loan on the place, or by the loan that covers the
reference it is made through. -/
theorem NewRefOk.covered {g : Ghost} {st : State} {n : NewRef} {p : Pushed}
    (h : NewRefOk g st n p.targets) {xn : Held} (hs : xn.span = n.span)
    (hex : (g.pushed p).exclusiveAt g.ctx.vars.length xn = n.exclusive) :
    (g.pushed p).covered g.ctx.vars.length xn = true := by
  have hb : (g.pushed p).base = g.base := rfl
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, hb, hex, hs]
  cases h.made with
  | own hroot hexact _ =>
    exact .inr ⟨⟨_, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.own], ⟨⟨⟨rfl, hroot.symm⟩, hexact.1⟩, by
      cases n.exclusive <;> simp⟩⟩
  | via cell x hc hx hexact hw hexx =>
    have hcov := h.inv.covered _ (mem_heldAt (h.inv.lt_of_cellAt hc) hc hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcov
    obtain ⟨t, ht⟩ := hw.prefix
    rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hexl⟩⟩
    · exact .inl (hw.root ▸ h1)
    · refine .inr ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.inherits l hl hh],
        ⟨⟨⟨rfl, by rw [hroot, hw.root]⟩, ht ▸ stepsMatch_append t hsteps⟩, ?_⟩⟩
      cases hne : n.exclusive <;> simp_all

/-- A new reference conflicts with no live reference without a link: a reference into the root
variable's cell is covered by a loan the checker's access refuses, and a reference that touches
one made through the root variable's reference touches that reference, so the invariant links
it to the root variable, whose links the new reference inherits, or links the root variable to
it by a loan the checker's access refuses. -/
theorem NewRefOk.pairs {g : Ghost} {st : State} {n : NewRef} {p : Pushed}
    (h : NewRefOk g st n p.targets) {xn : Held} (hs : xn.span = n.span)
    (hex : (g.pushed p).exclusiveAt g.ctx.vars.length xn = n.exclusive) :
    ∀ b ∈ g.heldAt st, (g.pushed p).pairOk (g.liveAfter ++ [g.ctx.vars.length])
      (g.ctx.vars.length, xn) b = true := by
  rintro ⟨h', y⟩ hb
  have hlt' : h' < g.ctx.vars.length := mem_heldAt_lt hb
  have hexy := Ghost.exclusiveAt_pushed g p hlt' y
  -- only a conflict with a live reference needs a link
  by_cases hm : h' ∈ g.liveAfter
  case neg => simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
  by_cases hconf : n.span.touches y.span = true ∧ (n.exclusive || g.exclusiveAt h' y) = true
  case neg =>
    simp only [Ghost.pairOk, hex, hexy, hs]
    cases h1 : n.span.touches y.span <;> cases h2 : n.exclusive <;>
      cases h3 : g.exclusiveAt h' y <;> simp_all
  obtain ⟨htouch, hexc⟩ := hconf
  obtain ⟨hroot, hcomp⟩ := touches_comparable htouch
  have hcomp' : Comparable y.span.path.sel n.span.path.sel := hcomp.symm
  simp only [Ghost.pairOk, Bool.or_eq_true]
  cases h.made with
  | own hroot' hexact hcell =>
    -- the other reference points into the root's cell, so a loan of its holder covers it
    exfalso
    have hcov := h.inv.covered _ hb
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcov
    rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hlroot⟩, hsteps⟩, hexl⟩⟩
    · omega
    · have hne : h' ≠ n.root := by
        rintro rfl
        cases hc : st.cellAt (g.base + n.root) with
        | none =>
          simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at hb
          obtain ⟨a, -, hb⟩ := hb
          split at hb <;> simp_all
        | some c =>
          have := held_of_mem_heldAt hb hc
          rw [hc] at hcell
          simp [held_of_refFree _ (by simpa using hcell)] at this
      obtain ⟨h1, h2⟩ := h.access l hl (hh ▸ hm) (hh ▸ hne) (by omega)
        (overlap_exact hsteps hexact hcomp')
      simp_all
  | via cell x hc hx hexact hw hexx =>
    have hyx : y.span.touches x.span = true :=
      touches_within hw (by rw [Span.touches_comm]; exact htouch)
    by_cases hsame : h' = n.root
    · -- the root variable itself: the new reference's own loan links them
      subst hsame
      have hxy := heldApart_eq (h.inv.cells cell (State.mem_of_cellAt hc)).1
        (held_of_mem_heldAt hb hc) hx hyx
      subst hxy
      refine .inl (.inr ?_)
      simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨_, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.own],
        ⟨⟨⟨⟨rfl, rfl⟩, by rw [hs]; exact reachesVia_of_exactVia hexact⟩, ?_⟩, ?_⟩⟩
      · rw [hex]; cases n.exclusive <;> simp
      · rw [hexy]; cases hne : n.exclusive <;> simp_all
    · have hpair := h.inv.pairs _ (mem_heldAt (h.inv.lt_of_cellAt hc) hc hx) _ hb
      simp only [Ghost.pairOk, Bool.or_eq_true] at hpair
      rcases hpair with (h0 | hl) | hl
      · -- the root's reference conflicts with the other one
        exfalso
        have hexc' : (g.exclusiveAt n.root x || g.exclusiveAt h' y) = true := by
          cases hne : n.exclusive <;> simp_all
        simp [hsame, Ne.symm hsame, hm, Span.touches_comm x.span, hyx, hexc'] at h0
      · -- the root's link to the other holder is inherited
        refine .inl (.inr ?_)
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl ⊢
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hr⟩, hreach⟩, he1⟩, he2⟩⟩ := hl
        refine ⟨⟨_, l.target⟩, by simp [Ghost.pushed, h.inherits l hl hh], ⟨⟨⟨⟨rfl, hr⟩,
          hs ▸ reachesVia_extend hreach hw.root hw.prefix⟩, ?_⟩, hexy ▸ he2⟩⟩
        rw [hex]
        cases hne : n.exclusive <;> simp_all
      · -- a link of the other holder to the root is refused by the checker's access
        exfalso
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hr⟩, hreach⟩, he1⟩, he2⟩⟩ := hl
        obtain ⟨h1, h2⟩ := h.access l hl (hh ▸ hm) (hh ▸ hsame) hr
          (overlap_via hreach hexact hcomp')
        simp_all

/-! ## Pushing new references -/

/-- What pushing a value whose references are new references needs. This is proof-only
evidence. -/
structure NewValue (g : Ghost) (st : State) (p : Pushed) : Prop where
  /-- each reference the value holds is a new reference that `NewRefOk` holds of, rooted at a
  variable in scope and exclusive as its slot -/
  news : ∀ x ∈ held p.v, ∃ n, NewRefOk g st n p.targets ∧ x.span = n.span ∧
    n.root < g.ctx.vars.length ∧ (g.pushed p).exclusiveAt g.ctx.vars.length x = n.exclusive
  /-- the value's references are apart -/
  apart : heldApart (held p.v) = true
  /-- the value has the shape of its type -/
  shape : shapeOk p.ty p.v = true
  /-- the places the value points at are rooted at variables in scope -/
  scope : ∀ t ∈ p.targets, t.root ≤ g.ctx.vars.length

/-- Where a new reference lies is below its cell, in a cell without references. -/
theorem Made.lies {g : Ghost} {live : List Nat} {st : State} {n : NewRef} (hm : Made g st n)
    (hinv : g.Inv live st) (hr : n.root < g.ctx.vars.length) :
    n.span.path.root < st.cells.length ∧ (st.cellAt n.span.path.root).all refFree = true := by
  cases hm with
  | own hroot _ hcell => exact ⟨by rw [hroot, hinv.len]; omega, by rw [hroot]; exact hcell⟩
  | via cell x hc hx hexact _ _ =>
    rw [hexact.root]
    exact ⟨root_lt_of_down hinv.down (State.mem_of_cellAt hc) hx,
      (hinv.cells cell (State.mem_of_cellAt hc)).2 x hx⟩

/-- Pushing a value whose references are new references keeps the invariant. -/
theorem NewValue.push {g : Ghost} {st : State} {p : Pushed} (h : NewValue g st p) {L : List Nat}
    (hinv : g.Inv (g.liveAfter ++ L) st) :
    (g.pushed p).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push p.v) := by
  have lies : ∀ x ∈ held p.v, x.span.path.root < st.cells.length ∧
      (st.cellAt x.span.path.root).all refFree = true := fun x hx => by
    obtain ⟨n, hn, hs, hr, _⟩ := h.news x hx
    exact hs ▸ hn.made.lies hinv hr
  refine Ghost.Inv.push
    { old := hinv, liveSub := (fun x hx hlt => ?_), apart := h.apart, shape := h.shape,
      down := pointsBelow_of_held fun x hx => (lies x hx).1, scope := h.scope,
      pointsAt := (fun x hx => (lies x hx).2), covered := (fun x hx => ?_),
      pairs := (fun x hx => ?_) }
  · simp only [List.mem_append, List.mem_singleton] at hx
    exact List.mem_append_left _ (hx.resolve_right (by omega))
  · obtain ⟨n, hn, hs, _, he⟩ := h.news x hx
    exact hn.covered hs he
  · obtain ⟨n, hn, hs, _, he⟩ := h.news x hx
    exact hn.pairs hs he

/-- A new reference or slice value of a reference or slice type, exclusive as the new reference
is. This is proof-only evidence. -/
structure RefValue (g : Ghost) (n : NewRef) (p : Pushed) : Prop where
  /-- the value is the new reference -/
  held : held p.v = [⟨[], n.span⟩]
  /-- the value has the shape of its type -/
  shape : shapeOk p.ty p.v = true
  /-- the type is a reference or slice type, exclusive as the new reference is -/
  ty : p.ty.isByRef = true ∧ p.ty.isExclusive = n.exclusive
  /-- the place's root variable is in scope -/
  root : n.root < g.ctx.vars.length
  /-- the places the value points at are rooted at variables in scope -/
  scope : ∀ t ∈ p.targets, t.root ≤ g.ctx.vars.length

/-- Pushing a new reference or slice that `NewRefOk` holds of keeps the invariant. -/
theorem NewRefOk.push {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {L : List Nat}
    (h : NewRefOk g st n p.targets) (hinv : g.Inv (g.liveAfter ++ L) st) (hv : RefValue g n p) :
    (g.pushed p).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push p.v) := by
  refine NewValue.push ⟨fun x hx => ?_, by simp [hv.held, heldApart], hv.shape, hv.scope⟩ hinv
  rw [hv.held, List.mem_singleton] at hx
  subst hx
  refine ⟨n, h, rfl, hv.root, ?_⟩
  unfold Ghost.exclusiveAt
  rw [Ghost.varTy_pushed_top, ← hv.ty.2]
  cases hp : p.ty <;> simp_all [Ty.isExclusive, slotExclusive]

/-! ## The borrows -/

theorem rootPath_borrowCtx (g : Ghost) : ∀ p, rootPath g.borrowCtx p = rootPath g.ctx p
  | .var _ => rfl
  | .field base _ | .index base _ | .deref base => by simp [rootPath, rootPath_borrowCtx g base]

theorem rootPath_lt {c : Check.Ctx} : ∀ {p : Place} {t : Ty}, Check.placeTy c p = .ok t →
    (rootPath c p).1 < c.vars.length
  | .var _, _, h => by
    obtain ⟨_, hv, _⟩ := placeTy_var.mp h
    have := (List.getElem?_eq_some_iff.mp hv).1
    simp only [rootPath, level]
    omega
  | .field base _, _, h => by
    obtain ⟨_, _, hb, _⟩ := placeTy_field h; simpa [rootPath] using rootPath_lt hb
  | .index base _, _, h => by
    rcases placeTy_index h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simpa [rootPath] using rootPath_lt hb
  | .deref base, _, h => by obtain ⟨_, hb⟩ := placeTy_deref h; simpa [rootPath] using rootPath_lt hb

theorem rootPath_mem_placeLevels (c : Check.Ctx) :
    ∀ p : Place, (rootPath c p).1 ∈ placeLevels c p
  | .var _ => by simp [rootPath, placeLevels]
  | .field base _ | .deref base => by
    simpa [rootPath, placeLevels] using rootPath_mem_placeLevels c base
  | .index base _ => by simp [rootPath, placeLevels, rootPath_mem_placeLevels c base]

/-- The places a borrow points at are rooted at variables in scope. -/
theorem borrowTargets_scope {g : Ghost} {live : List Nat} {st : State} (hinv : g.Inv live st)
    {ex : Bool} {p : Place} {t : Ty} (hpt : Check.placeTy g.ctx p = .ok t) :
    ∀ x ∈ borrowTargets g.borrowCtx g.loans ex p, x.root ≤ g.ctx.vars.length := by
  intro x hx
  have hlt := rootPath_lt hpt
  simp only [borrowTargets, rootPath_borrowCtx g p,
    List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Nat.le_of_lt hlt
  · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) hx) (Nat.le_of_lt hlt)

/-- What the checker gives at a borrow of a place, exclusive when `ex` is set, with the
variables `L` live at it besides those live after it. This is proof-only evidence. -/
structure BorrowFacts (g : Ghost) (L : List Nat) (ex : Bool) (p : Place) : Prop where
  /-- the place's variables are live -/
  live : ∀ x ∈ placeLevels g.ctx p, x ∈ L
  /-- the checker's access to the place -/
  access : access g.borrowCtx g.loans (g.liveAfter ++ L) ex p = .ok ()

/-- A borrow of a place the checker accepts, which points at the places `borrowTargets` gives,
makes a new reference that `NewRefOk` holds of, given where it lies. -/
theorem BorrowFacts.newRefOk {g : Ghost} {L : List Nat} {st : State} {ex : Bool} {p : Place}
    {X : Span} {targets : List Target} (h : BorrowFacts g L ex p)
    (ht : ∀ t ∈ borrowTargets g.borrowCtx g.loans ex p, t ∈ targets)
    (hinv : g.Inv (g.liveAfter ++ L) st)
    (hm : Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩) :
    NewRefOk g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩ targets := by
  have hrp : rootPath g.borrowCtx p = rootPath g.ctx p := rootPath_borrowCtx g p
  refine ⟨hinv.mono fun x hx => ?_, hm, fun l hl hm hne hr hov => ?_,
    ht _ (by simp [borrowTargets, hrp]), fun l hl hh => ht _ ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact .inl hx
    · exact .inr (h.live _ (rootPath_mem_placeLevels _ p))
  · exact access_refuses h.access hl (List.mem_append_left _ hm) (hrp ▸ hne) (hrp ▸ hr)
      (hrp ▸ hov)
  · simp only [borrowTargets, hrp, List.mem_cons]
    have hh : l.holder = (rootPath g.ctx p).1 := hh
    exact .inr (hh ▸ mem_heldBy hl)

theorem expectWritable_ok {c : Check.Ctx} {p : Place} {what : String}
    (h : Check.expectWritable c p what = .ok ()) : Check.placeWritable c p = .ok true := by
  unfold Check.expectWritable at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · exact absurd h throw_ne_ok
  · exact hb

theorem throw_bind_ne {α : Type} {m : String} {k : Unit → Except String α} {r : α} :
    (throw m >>= k) ≠ .ok r := fun h => by
  obtain ⟨_, h, _⟩ := bind_eq_ok h; exact throw_ne_ok h

/-- A term whose run visits only itself keeps the invariant when its outcomes do. -/
theorem keeps_one {ctx : Ctx} {e : Exp} (hv : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (h : ∀ g st out, Good g e st → e.eval ctx st = some out → g.post e out = true) :
    Keeps ctx e :=
  fun g st _ hgood => ⟨by simp [hv, hgood], fun out hout => h g st out (good_iff.mp hgood) hout⟩

/-- A borrow keeps the invariant. -/
theorem borrow_keeps (ctx : Ctx) (ex : Bool) (p : Place) : Keeps ctx (.borrow ex p) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  -- what the checks say of the borrow
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨hw, hfree, htp⟩ : (ex = true → Check.placeWritable g.ctx p = .ok true) ∧
      Lower.Ty.holdsRef tp = false ∧ t = some (.ref ex tp) := by
    split at ht'
    · obtain ⟨⟨⟩, hwr, ht'⟩ := bind_eq_ok ht'
      split at ht'
      · exact absurd ht' throw_bind_ne
      · rename_i hn
        exact ⟨fun _ => expectWritable_ok hwr, by simpa using hn, pure_eq_ok ht'⟩
    · rename_i hne
      split at ht'
      · exact absurd ht' throw_bind_ne
      · rename_i hn
        exact ⟨fun h => absurd h hne, by simpa using hn, pure_eq_ok ht'⟩
  have hb' := hb
  simp only [borrowExp, Ghost.usedLevels_borrowCtx] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  simp only [Exp.eval, Option.map_eq_some_iff] at hout
  obtain ⟨R, hres, rfl⟩ := hout
  -- the new reference is covered and linked
  have hN := BorrowFacts.newRefOk ⟨fun x hx => by simpa [usedLevels] using hx,
    accessPlace_access hacc⟩ (fun _ h => h) hgood.inv
    (resolve_made (width := ctx.width) hgood.inv none ⟨⟨tp, hpt, hfree⟩, hres⟩ hw).1
  exact post_normal.mpr ⟨_, _, by rw [ht, htp], hb, .ofCells (hN.push (p := ⟨_, .local, _, .ref R⟩)
    hgood.inv ⟨by simp [held], by simp [shapeOk, hfree], ⟨rfl, rfl⟩, rootPath_lt hpt,
      borrowTargets_scope hgood.inv hpt⟩) rfl⟩

/-- A slice keeps the invariant: a slice of an array is a new reference to the array's place,
and a slice of a slice lies inside the slice it is taken from. -/
theorem slice_keeps (ctx : Ctx) (ex : Bool) (p : Place) (lo hi : Atom) :
    Keeps ctx (.slice ex p lo hi) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok (expectAtom_bind (expectAtom_bind ht'))
  have hb' := hb
  simp only [borrowExp, Ghost.usedLevels_borrowCtx] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, _, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, _, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  have hfacts : BorrowFacts g (usedLevels g.ctx (.slice ex p lo hi)) ex p :=
    ⟨fun x hx => by simp [usedLevels, hx], accessPlace_access hacc⟩
  have hplace := fun {path} (h : p.resolve ctx.width st = some path) =>
    resolve_placeAt hgood.inv hpt h
  simp only [Exp.eval] at hout
  split at hout
  case h_2 => cases hout
  rename_i path l h hres _ _
  -- the new slice's type, a slice type without references
  obtain ⟨elem, he, htp, hw⟩ : ∃ elem, Lower.Ty.holdsRef elem = false ∧
      t = some (.slice ex elem) ∧ ((∃ n, tp = .arr elem n) ∧
        (ex = true → Check.placeWritable g.ctx p = .ok true) ∨
        ∃ ex', tp = .slice ex' elem ∧ (ex = true → ex' = true)) := by
    split at ht'
    · rename_i elem n
      have he : Lower.Ty.holdsRef elem = false := by
        simpa [Lower.Ty.holdsRef] using (place_ref_cases hgood.inv hpt).1.arr
      split at ht'
      · obtain ⟨⟨⟩, hwr, ht'⟩ := bind_eq_ok ht'
        exact ⟨elem, he, pure_eq_ok ht', .inl ⟨⟨n, rfl⟩, fun _ => expectWritable_ok hwr⟩⟩
      · rename_i hne
        exact ⟨elem, he, pure_eq_ok ht', .inl ⟨⟨n, rfl⟩, fun h => absurd h hne⟩⟩
    · rename_i ex' elem
      split at ht'
      · exact absurd ht' throw_bind_ne
      · rename_i hn
        exact ⟨elem, (place_ref_cases hgood.inv hpt).1.slice, pure_eq_ok ht',
          .inr ⟨ex', rfl, fun h => by simpa [h] using hn⟩⟩
    · exact absurd ht' throw_ne_ok
  rcases hw with ⟨⟨n, rfl⟩, hw⟩ | ⟨ex', rfl, hex'⟩
  · -- a slice of an array is a new reference to its place
    have hfree := (place_ref_cases hgood.inv hpt).1.arr
    split at hout
    · split at hout <;> cases hout
      have hN := hfacts.newRefOk (fun _ h => h) hgood.inv
        (resolve_made (width := ctx.width) hgood.inv (some (l, h - l)) ⟨⟨_, hpt, hfree⟩, hres⟩ hw).1
      exact post_normal.mpr ⟨_, _, by rw [ht, htp], hb, .ofCells (hN.push
        (p := ⟨_, .local, _, .slice path l (h - l)⟩) hgood.inv ⟨by simp [held],
          by simp [shapeOk, he], ⟨rfl, rfl⟩, rootPath_lt hpt, borrowTargets_scope hgood.inv hpt⟩) rfl⟩
    · have := refFree_of_shapeOk hfree ((hplace hres).shape _ ‹_›)
      simp [refFree, pointsBelow] at this
    · cases hout
  · -- a slice of a slice lies inside it
    split at hout
    · obtain ⟨_, _, _, _, h⟩ := shapeOk_slice ((hplace hres).shape _ ‹_›)
      cases h
    · rename_i array start len hsl
      split at hout <;> cases hout
      obtain ⟨cell, sel, hs, hex⟩ := ref_slot hgood.inv hpt hres ⟨_, hsl, rfl⟩
      have hN := hfacts.newRefOk (X := ⟨array, some (start + l, h - l)⟩) (fun _ h => h) hgood.inv
        (hs.copy (X := ⟨array, some (start + l, h - l)⟩) rfl (.whole rfl rfl (.inr ⟨start, len, _, _, rfl, rfl, by omega, by omega⟩))
          fun hexx => by simp [hex, slotExclusive, hex' hexx])
      exact post_normal.mpr ⟨_, _, by rw [ht, htp], hb, .ofCells (hN.push
        (p := ⟨_, .local, _, .slice array (start + l) (h - l)⟩) hgood.inv ⟨by simp [held],
          by simp [shapeOk, he], ⟨rfl, rfl⟩, rootPath_lt hpt, borrowTargets_scope hgood.inv hpt⟩) rfl⟩
    · cases hout

/-- Two disjoint paths, as references, do not touch. -/
theorem touches_of_disjoint {p q : Path} (h : p.disjoint q = true) :
    (⟨p, none⟩ : Span).touches ⟨q, none⟩ = false := by
  simp only [Path.disjoint, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.or_eq_false_iff] at h
  cases hr : (p.root == q.root)
  · simp [Span.touches, hr]
  · rcases h with h | h
    · simp at hr; exact absurd hr h
    · simp [Span.touches, h.1, h.2]

/-- A double borrow keeps the invariant: each of its two references is a new reference, and the
two do not touch. -/
theorem borrow2_keeps (ctx : Ctx) (p q : Place) : Keeps ctx (.borrow2 p q) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨tq, hqt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨⟨⟩, hwp, ht'⟩ := bind_eq_ok ht'
  obtain ⟨⟨⟩, hwq, ht'⟩ := bind_eq_ok ht'
  have htp : t = some (.pair (.ref true tp) (.ref true tq)) := by
    split at ht'
    · exact absurd ht' throw_bind_ne
    · exact pure_eq_ok ht'
  have hb' := hb
  simp only [borrowExp, placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl, hpt, hqt,
    Ghost.usedLevels_borrowCtx, bind, Except.bind] at hb'
  split at hb'
  · exact absurd hb' throw_ne_ok
  rename_i hrefs
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrefs
  obtain ⟨⟨⟩, haccp, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, haccq, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  simp only [Exp.eval] at hout
  split at hout
  case h_2 => cases hout
  rename_i pp qq hrp hrq
  split at hout <;> cases hout
  rename_i hdis
  -- each of the two references is a new reference
  have hN1 := BorrowFacts.newRefOk ⟨fun x hx => by simp [usedLevels, hx], accessPlace_access haccp⟩
    (fun _ h => List.mem_append_left (borrowTargets g.borrowCtx g.loans true q) h) hgood.inv
    (resolve_made (width := ctx.width) hgood.inv none ⟨⟨_, hpt, hrefs.1⟩, hrp⟩
      fun _ => expectWritable_ok hwp).1
  have hN2 := BorrowFacts.newRefOk ⟨fun x hx => by simp [usedLevels, hx], accessPlace_access haccq⟩
    (fun _ h => List.mem_append_right (borrowTargets g.borrowCtx g.loans true p) h) hgood.inv
    (resolve_made (width := ctx.width) hgood.inv none ⟨⟨_, hqt, hrefs.2⟩, hrq⟩
      fun _ => expectWritable_ok hwq).1
  refine post_normal.mpr ⟨_, _, by rw [ht, htp], hb, .ofCells (NewValue.push
    (p := ⟨_, .local, _, .agg [.ref pp, .ref qq]⟩) ⟨fun x hx => ?_,
      by simp [held, heldElems, heldApart, touches_of_disjoint hdis],
      by simp [shapeOk, refPair, hrefs.1, hrefs.2], fun x hx => ?_⟩ hgood.inv) rfl⟩
  · simp only [held, heldElems, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, hN1, rfl, rootPath_lt hpt, by
        simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, slotExclusive, fieldExclusive]⟩
    · exact ⟨_, hN2, rfl, rootPath_lt hqt, by
        simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, slotExclusive, fieldExclusive]⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact borrowTargets_scope hgood.inv hpt x hx
    · exact borrowTargets_scope hgood.inv hqt x hx

/-! ## Reads -/

/-- A read of a place keeps the invariant: a value without references holds none, a read of a
variable is a copy of it, and a read of a field of a pair is a new reference that copies the
pair's reference there. -/
theorem read_keeps (ctx : Ctx) (p : Place) : Keeps ctx (.read p) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ty, hpt, hacc, htargets⟩ := readChecked_ok hb
  rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl] at hpt
  rw [Ghost.usedLevels_borrowCtx] at hacc
  have htyR : Check.typeOf g.ctx (.read p) = .ok (some ty) := by
    simp [Check.typeOf, hpt, bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval] at hout
  split at hout
  case h_2 => cases hout
  rename_i path hres
  obtain ⟨v, hget, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hplace := resolve_placeAt hgood.inv hpt hres
  cases hr : Lower.Ty.holdsRef ty
  · -- a value of a type without references
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets
    subst htargets
    refine post_normal.mpr ⟨ty, [], htyR, hb, Ghost.Inv.congr (hgood.inv.tick.pushRefFree
      (refFree_of_shapeOk hr (hplace.shape v hget)) hr .local _ fun x hx hlt => ?_) rfl
      (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    exact List.mem_append_left _ (hx.resolve_right (by omega))
  rcases (place_ref_cases hgood.inv hpt).2 hr with ⟨idx, rfl⟩ | ⟨idx, k, var, a, b, rfl, -, -, hk⟩
  · -- a read of a variable is a copy of it
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hpt
    have hidx := (List.getElem?_eq_some_iff.mp hvar).1
    have htyA : Check.typeOf g.ctx (.atom (.var idx)) = Check.typeOf g.ctx (.read (.var idx)) := by
      simp [Check.typeOf, Check.atomTy, Check.placeTy, Check.placeWritable.placeTy]
    have hbA : borrowExp g.borrowCtx g.loans g.liveAfter (.atom (.var idx)) =
        borrowExp g.borrowCtx g.loans g.liveAfter (.read (.var idx)) := by
      simp [borrowExp, usedLevels, placeLevels, atomLevels]
    have hevA : (Exp.atom (.var idx)).eval ctx st = some (.value v st.tick) := by
      rw [hgood.inv.resolve_var hidx hres, State.get_eq, cellAt_var hgood.inv.len hidx] at hget
      cases hc : st.cells[idx]? <;> simp_all [Exp.eval, Atom.eval, Val.get]
    rw [← post_congr _ htyA hbA]
    exact (var_keeps ctx idx g st (fun s hs => by simp [Exp.callees] at hs) (good_iff.mpr
      ⟨by simpa [usedLevels, placeLevels, atomLevels] using hgood.inv, htyA ▸ hgood.typed,
        hbA ▸ hgood.borrowed⟩)).2 _ hevA
  · -- a read of a field of a pair copies one of its references
    obtain ⟨tyT, rfl⟩ : ∃ tyT, ty = .ref true tyT := by
      rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨hyFree, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
    obtain ⟨cell, sel, hs, hex⟩ := ref_slot hgood.inv hpt hres ⟨_, hget, rfl⟩
    have htg : targets = borrowTargets g.borrowCtx g.loans true (.field (.var idx) k) := by
      rw [htargets]
      simp [Lower.Ty.holdsRef, holdsExclusive, borrowTargets]
    subst htg
    have hN := BorrowFacts.newRefOk (L := usedLevels g.ctx (.read (.field (.var idx) k)))
      ⟨fun x hx => by simpa [usedLevels] using hx, hacc⟩ (fun _ h => h) hgood.inv
      (hs.copy (X := ⟨target, none⟩) rfl (.whole rfl rfl (.inl rfl)) (by simp [hex, slotExclusive]))
    exact post_normal.mpr ⟨_, _, htyR, hb, .ofCells (hN.push (p := ⟨_, .local, _, .ref target⟩)
      hgood.inv ⟨by simp [held], by simp [shapeOk, hyFree], ⟨rfl, rfl⟩, rootPath_lt hpt,
        borrowTargets_scope hgood.inv hpt⟩) rfl⟩

end Millipede.Borrow.NoAlias
