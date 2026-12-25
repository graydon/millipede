module

public import Millipede.Compile.BorrowSoundSteps2
public import Millipede.Compile.BorrowSoundCall

/-!
# Borrows keep the invariant

A borrow, a double borrow and a slice push a new reference whose loans are the place's root
variable at the place's steps and that variable's loans. `resolve_made` proves where it lies,
`Made`: in the root's own cell, which holds no reference, or through a reference or slice that a
slot of the root's cell holds, `Slot`, which `ref_slot` finds. `NewRefOk.covered` and
`NewRefOk.pairs` prove that it is covered and linked to every live reference it touches, and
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
    cases h; exact ⟨List.ne_nil_of_length_pos hl, fun _ => rfl⟩
  | _ :: _, [], _, _, hl => by simp at hl
  | _ :: _, s :: _, _, h, hl => by
    cases s <;> simp only [afterSlot, List.cons_append] at h ⊢ <;> try contradiction
    split at h <;> simp_all; exact afterSlot_long h (by simpa using hl)

/-- The steps that select a slot field by field, and then go on, go on after the slot. -/
private theorem afterSlot_map (t : List Step) :
    ∀ sel : List Nat, afterSlot sel (sel.map .field ++ t) = some t
  | [] => rfl
  | k :: sel => by simp [afterSlot, afterSlot_map t sel]

/-- A path reached through a reference by a dereference or an index lies inside the
reference. -/
private theorem within_of_exactVia {x : Held} {steps : List Step} {p : Path} (h : ExactVia x steps p)
    (hnc : x.sel.length < steps.length) (run : Option (Nat × Nat)) :
    ∀ a : Span, a.touches ⟨p, run⟩ = true → a.touches x.span = true := fun _ =>
  touches_within
    (by
      obtain ⟨t, ht, hte⟩ := h.tail; obtain ⟨u, hu⟩ := h.below
      obtain ⟨t, ht, hte⟩ := h.tail; obtain ⟨u, hu⟩ := h.below
      cases hte with
      | copy => exact absurd rfl (afterSlot_long ht hnc).1
      | deref hrun _ =>
        cases u with
        | nil => exact .whole h.root (by simpa using hu.symm) (.inl hrun)
        | cons j u => exact .below j u h.root hu.symm (by simp [Span.hasElem, hrun])
      | index hrun _ hd _ _ =>
        rw [← hu, List.drop_left] at hd; subst hd
        exact
          .below _ _ h.root hu.symm
            (by
              simp [Span.hasElem, hrun]; omega))

/-- Where a new reference lies, with the references of the root variable's cell above its
steps, so that more steps go past them. This is proof-only evidence. -/
public def MadeAbove (g : Ghost) (st : State) (n : NewRef) : Prop :=
  Made g st n ∧
    ∀ cell x,
      st.cellAt (g.base + n.root) = some cell → x ∈ held cell → x.sel.length < n.steps.length

/-- One more step below where a new reference lies lies there too, when the references of the
root variable's cell lie above the steps. -/
private theorem MadeAbove.snoc {g : Ghost} {st : State} {n : NewRef} (h : MadeAbove g st n) {s : Step}
    {j : Nat} (hs : stepMay s j = true) (run : Option (Nat × Nat)) :
    MadeAbove g st
      ⟨n.root, n.steps ++ [s], ⟨⟨n.span.path.root, n.span.path.sel ++ [j]⟩, run⟩, n.exclusive⟩ := by
  obtain ⟨hm, hlen⟩ := h
  refine ⟨?_, fun c x hc hx => by simpa using Nat.lt_succ_of_lt (hlen c x hc hx)⟩
  cases hm with
  | own hroot hexact hcell => exact .own hroot (hexact.snoc hs) hcell
  | via cell x hc hx hexact _ hex =>
    obtain ⟨t, ht, hte⟩ := hexact.tail; have hnc := hlen cell x hc hx
    have hdrop := List.drop_append_of_le_length (l₂ := [j]) hexact.below.length_le
    have hsnoc : ExactVia x (n.steps ++ [s]) ⟨n.span.path.root, n.span.path.sel ++ [j]⟩ :=
      ⟨hexact.root, hexact.below.trans (List.prefix_append _ _), _, (afterSlot_long ht hnc).2 _, by
        cases hte with
        | copy => exact absurd rfl (afterSlot_long ht hnc).1
        | deref hrun h => exact .deref hrun (hdrop ▸ h.snoc hs)
        | index hrun hlt hd hmay h =>
          exact
            .index hrun hlt
              (by
                rw [hdrop, hd]; rfl)
              hmay (h.snoc hs)⟩
    exact
      .via cell x hc hx hsnoc
        (within_of_exactVia hsnoc
          (by
            simp; omega)
          run)
        hex

/-- A place the checks accept, of a type without references, and the path it resolves to. This
is proof-only evidence. -/
private structure PlaceOk (g : Ghost) (st : State) (width : Width) (p : Place) (R : Path) : Prop where
  /-- the place has a type without references -/
  ty : ∃ t, Check.placeTy g.ctx p = .ok t ∧ Lower.Ty.holdsRef t = false
  /-- the place resolves to the path -/
  resolved : p.resolve width st = some R

/-- A slot of the cell of the root variable `rp.1` that holds the reference or slice `x` and no
reference below it, and that the steps `rp.2` select. This is proof-only evidence. -/
public structure Slot (g : Ghost) (st : State) (rp : Nat × List Step) (cell : Val) (x : Held) : Prop where
  /-- the root variable's cell -/
  cellAt : st.cellAt (g.base + rp.1) = some cell
  /-- the cell holds `x` -/
  mem : x ∈ held cell
  /-- the cell holds no reference below `x`'s slot -/
  above : ∀ y ∈ held cell, y.sel.length ≤ x.sel.length
  /-- the steps select the slot -/
  steps : rp.2 = x.sel.map .field

private theorem resolve_field {width : Width} {st : State} {base : Place} {k : Nat} {R : Path}
    (h : (Place.field base k).resolve width st = some R) :
    ∃ bp, base.resolve width st = some bp ∧ R = ⟨bp.root, bp.sel ++ [k]⟩ := by
  simp only [Place.resolve] at h; split at h <;> cases h; exact ⟨_, by assumption, rfl⟩

/-- A place whose value is a reference or slice is a slot of its root variable's cell, as only
a variable or a field of a pair of references holds one, exclusive as the place's type is. -/
private theorem ref_slot {g : Ghost} {live : List Nat} {st : State} {width : Width} {p : Place} {t : Ty}
    {bp : Path} {sp : Span} (hinv : g.Inv live st) (ht : Check.placeTy g.ctx p = .ok t)
    (hres : p.resolve width st = some bp) (hv : ∃ v, st.get bp = some v ∧ held v = [⟨[], sp⟩]) :
    ∃ cell sel,
      Slot g st (rootPath g.ctx p) cell ⟨sel, sp⟩ ∧
        g.exclusiveAt (rootPath g.ctx p).1 ⟨sel, sp⟩ = slotExclusive t [] := by
  obtain ⟨v, hget, hv⟩ := hv; cases hr : Lower.Ty.holdsRef t
  · exact
      absurd
        (held_of_refFree _ (refFree_of_shapeOk hr ((resolve_placeAt hinv ht hres).shape v hget)))
        (by simp [hv])
  rcases (place_ref_cases hinv ht).2 hr with ⟨idx, rfl⟩ | ⟨idx, k, var, a, b, rfl, hvar, hvty, hk⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht; obtain ⟨cell, hcell, -⟩ := hinv.varCell hvar
    rw [hinv.resolve_var (List.getElem?_eq_some_iff.mp hvar).1 hres, State.get_eq] at hget
    simp only [hcell, Option.bind_some, Val.get, Option.some.injEq] at hget; subst hget
    exact
      ⟨_, [], ⟨hcell, by simp [hv], by simp [hv], rfl⟩, by
        simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar]⟩
  · obtain ⟨cell, hcell, hshape⟩ := hinv.varCell hvar; rw [hvty] at hshape
    obtain ⟨_, _, p0, q0, rfl⟩ := shapeOk_pair hshape; obtain ⟨bp', hbp', rfl⟩ := resolve_field hres
    rw [hinv.resolve_var (List.getElem?_eq_some_iff.mp hvar).1 hbp', State.get_eq, hcell] at hget
    refine ⟨.agg [.ref p0, .ref q0], [k], ?_⟩
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.get] at hget <;> subst hget <;>
      simp [held] at hv <;>
      subst hv <;>
      exact
        ⟨⟨hcell, by simp [held, heldElems], by simp [held, heldElems], rfl⟩, by
          simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar, hvty, slotExclusive,
            fieldExclusive]⟩

/-- A new reference one step past a slot that holds a reference or slice lies through it, and
the references of the slot's cell lie above its steps. -/
public theorem Slot.made {g : Ghost} {st : State} {rp : Nat × List Step} {cell : Val} {x : Held}
    (h : Slot g st rp cell x) {s : Step} {path : Path} (hte : TailExact x path [s])
    (hpath : path.root = x.span.path.root ∧ x.span.path.sel <+: path.sel) {ex : Bool}
    (hex : ex = true → g.exclusiveAt rp.1 x = true) (run : Option (Nat × Nat)) :
    MadeAbove g st ⟨rp.1, rp.2 ++ [s], ⟨path, run⟩, ex⟩ := by
  have hexact : ExactVia x (rp.2 ++ [s]) path :=
    ⟨hpath.1, hpath.2, ⟨_, h.steps ▸ afterSlot_map _ _, hte⟩⟩
  refine
    ⟨.via cell x h.cellAt h.mem hexact (within_of_exactVia hexact (by simp [h.steps]) run) hex,
      fun c y hc hy => ?_⟩
  rw [h.cellAt] at hc; cases hc; have := h.above y hy; simp [h.steps]; omega

/-- A new reference that copies the reference or slice of a slot, or lies inside it, lies
through it. -/
public theorem Slot.copy {g : Ghost} {st : State} {rp : Nat × List Step} {cell : Val} {x : Held}
    (h : Slot g st rp cell x) {X : Span} (hX : X.path = x.span.path)
    (hw : ∀ a : Span, a.touches X = true → a.touches x.span = true) {ex : Bool}
    (hex : ex = true → g.exclusiveAt rp.1 x = true) : Made g st ⟨rp.1, rp.2, X, ex⟩ :=
  .via cell x h.cellAt h.mem
    ⟨by rw [hX], by
      rw [hX]; exact List.prefix_refl _,
      ⟨[], by simpa [h.steps] using afterSlot_map [] x.sel, .copy⟩⟩
    hw hex

/-- Where the path a place resolves to lies: `Made`, for every run, and the references of the
place's root variable lie above the place's steps. -/
private theorem resolve_made {g : Ghost} {live : List Nat} {st : State} {width : Width} {ex : Bool}
    (hinv : g.Inv live st) (run : Option (Nat × Nat)) :
    ∀ {p : Place} {R : Path},
      PlaceOk g st width p R →
        (ex = true → Check.placeWritable g.ctx p = .ok true) →
        MadeAbove g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, ⟨R, run⟩, ex⟩
  | .var idx, R, ⟨⟨t, ht, hfree⟩, hres⟩, _ => by
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht; obtain ⟨cell, hcell, hshape⟩ := hinv.varCell hvar
    rw [hinv.resolve_var (List.getElem?_eq_some_iff.mp hvar).1 hres]
    have hc := refFree_of_shapeOk hfree hshape
    exact
      ⟨.own rfl ⟨rfl, rfl⟩ (by simp [rootPath, hcell, hc]), fun _ _ h hx => by
        simp [rootPath, hcell] at h; cases h; simp [held_of_refFree _ hc] at hx⟩
  | .field base k, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    obtain ⟨fs, l, htb, hk⟩ := placeTy_field ht; obtain ⟨bp, hbp, rfl⟩ := resolve_field hres
    have hbfree : Lower.Ty.holdsRef (.struct fs l) = false :=
      (place_ref_cases hinv htb).1.struct.resolve_left fun ⟨a, b, hpair, _, _⟩ => by
        obtain ⟨rfl, rfl⟩ := refPair_eq hpair
        rcases pair_get hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Lower.Ty.holdsRef] at hfree
    exact
      (resolve_made hinv run ⟨⟨_, htb, hbfree⟩, hbp⟩ hw).snoc (s := .field k) (by simp [stepMay])
        run
  | .index base a, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    simp only [Place.resolve] at hres;
    split at hres <;>
      first
      | cases hres
      | rename_i bp i hbp hi
    have hmay : ∀ s, indexMay a s (s + i) = true ∧ stepMay (.index a) i = true := fun s => by
      cases a <;> simp only [Atom.evalScalar, Atom.eval] at hi <;> (try split at hi) <;>
        simp_all [indexMay, stepMay]
    rcases placeTy_index ht with ⟨n, htb⟩ | ⟨exb, htb⟩
    · have hbfree := (place_ref_cases hinv htb).1.arr; split at hres <;> try contradiction
      · split at hres <;> cases hres
        exact
          (resolve_made hinv run ⟨⟨_, htb, hbfree⟩, hbp⟩ fun he => by
                simpa [Check.placeWritable, htb, bind, Except.bind] using hw he).snoc
            (hmay 0).2 run
      · exact
          absurd (refFree_of_shapeOk hbfree ((resolve_placeAt hinv htb hbp).shape _ ‹_›))
            (by simp [pointsBelow])
    · split at hres <;> try contradiction
      · obtain ⟨_, _, _, _, h⟩ := shapeOk_slice ((resolve_placeAt hinv htb hbp).shape _ ‹_›);
        cases h
      · rename_i array start len hsl; split at hres <;> cases hres
        obtain ⟨cell, sel, hs, hex⟩ := ref_slot hinv htb hbp ⟨_, hsl, rfl⟩
        exact
          hs.made (path := ⟨array.root, array.sel ++ [start + i]⟩)
            (.index (sel := []) rfl ‹_› (by simp) (hmay start).1 ⟨rfl, rfl⟩)
            ⟨rfl, List.prefix_append _ _⟩
            (fun he => by
              simpa [hex, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
                Except.pure] using hw he)
            run
  | .deref base, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    obtain ⟨exb, htb⟩ := placeTy_deref ht; simp only [Place.resolve] at hres
    split at hres <;>
      first
      | cases hres
      | rename_i bp hbp; split at hres <;> cases hres
    obtain ⟨cell, sel, hs, hex⟩ := ref_slot hinv htb hbp ⟨_, ‹_›, rfl⟩
    exact
      hs.made (.deref rfl ⟨by simp [stepsMatch], by simp⟩) ⟨rfl, List.prefix_refl _⟩
        (fun he => by
          simpa [hex, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
            Except.pure] using hw he)
        run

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

private theorem State.mem_of_cellAt {st : State} {lvl : Nat} {c : Val} (h : st.cellAt lvl = some c) :
    c ∈ st.cells := by
  unfold State.cellAt at h; split at h <;> try contradiction
  exact List.mem_of_getElem? h

private theorem Ghost.Inv.lt_of_cellAt {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {r : Nat} {c : Val} (hc : st.cellAt (g.base + r) = some c) : r < g.ctx.vars.length := by
  have := h.len; unfold State.cellAt at hc; split at hc <;> simp_all <;> omega

/-- A new reference pushed as `xn` is covered and conflicts with no live reference without a
link. It is covered by its own loan on the place, or by the loan that covers the reference it is
made through. A reference into the root variable's cell is covered by a loan the checker's access
refuses, and a reference that touches one made through the root variable's reference touches
that reference, so the invariant links it to the root variable, whose links the new reference
inherits, or links the root variable to it by a loan the checker's access refuses. -/
public theorem NewRefOk.pushed {g : Ghost} {st : State} {n : NewRef} {p : Pushed}
    (h : NewRefOk g st n p.targets) {xn : Held} (hs : xn.span = n.span)
    (hex : (g.pushed p).exclusiveAt g.ctx.vars.length xn = n.exclusive) :
    (g.pushed p).covered g.ctx.vars.length xn = true ∧
      ∀ b ∈ g.heldAt st,
        (g.pushed p).pairOk (g.liveAfter ++ [g.ctx.vars.length]) (g.ctx.vars.length, xn) b := by
  refine ⟨?_, ?_⟩
  have hb : (g.pushed p).base = g.base := rfl
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, hb, hex, hs]
  cases h.made with
  | own hroot hexact _ =>
    exact
      .inr
        ⟨⟨_, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.own],
          ⟨⟨⟨rfl, hroot.symm⟩, hexact.1⟩, by cases n.exclusive <;> simp⟩⟩
  | via cell x hc hx hexact _ _ =>
    obtain ⟨t, ht⟩ := hexact.below
    have hcov := h.inv.covered _ (mem_heldAt (h.inv.lt_of_cellAt hc) hc hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcov
    exact
      hcov.imp (fun h1 => hexact.root ▸ h1) fun ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, _⟩⟩ =>
        ⟨⟨_, l.target⟩, by simp [Ghost.pushed, h.inherits l hl hh],
          ⟨⟨⟨rfl, by rw [hroot, hexact.root]⟩, ht ▸ stepsMatch_append t hsteps⟩, by
            cases hne : n.exclusive <;> simp_all⟩⟩
  rintro ⟨h', y⟩ hb; have hlt' : h' < g.ctx.vars.length := mem_heldAt_lt hb
  have hexy := Ghost.exclusiveAt_pushed g p hlt' y
  by_cases hm : h' ∈ g.liveAfter; rotate_left
  · simp [Ghost.pairOk, hm, show h' ≠ g.ctx.vars.length by omega]
  by_cases hconf : n.span.touches y.span = true ∧ (n.exclusive || g.exclusiveAt h' y) = true;
  rotate_left
  · simp only [Ghost.pairOk, hex, hexy, hs]; cases ht : n.span.touches y.span <;> simp_all
  obtain ⟨htouch, hexc⟩ := hconf; obtain ⟨hroot, hcomp⟩ := touches_comparable htouch
  simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  cases h.made with
  | own hroot' hexact _ =>
    have hcov := h.inv.covered _ hb
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcov
    obtain ⟨l, hl, ⟨⟨⟨hh, _⟩, hsteps⟩, _⟩⟩ := hcov.resolve_left (by omega)
    have hne : h' ≠ n.root := fun e => by
      subst e; simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at hb
      obtain ⟨_, -, hb⟩ := hb; split at hb <;> simp_all [held_of_refFree]
    have ⟨_, _⟩ :=
      h.access l hl (hh ▸ hm) (hh ▸ hne) (by omega) (overlap_exact hsteps hexact hcomp.symm)
    simp_all
  | via cell x hc hx hexact hw
    hexx =>
    have hyx : y.span.touches x.span = true := hw _ (Span.touches_comm .. ▸ htouch)
    by_cases hsame : h' = n.root
    · subst hsame
      obtain rfl :=
        heldApart_eq (h.inv.cells cell (State.mem_of_cellAt hc)).1 (held_of_mem_heldAt hb hc) hx hyx
      refine
          .inl
            (.inr
              ⟨⟨_, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.own],
                ⟨⟨⟨⟨rfl, rfl⟩, hs ▸ reachesVia_of_exactVia hexact⟩, ?_⟩, ?_⟩⟩) <;>
        (cases hne : n.exclusive <;> simp_all)
    · have hpair := h.inv.pairs _ (mem_heldAt (h.inv.lt_of_cellAt hc) hc hx) _ hb
      simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hpair
      rcases hpair with (h0 | ⟨l, hl, ⟨⟨⟨⟨hh, hr⟩, hreach⟩, _⟩, he2⟩⟩) |
        ⟨l, hl, ⟨⟨⟨⟨hh, hr⟩, hreach⟩, _⟩, _⟩⟩
      · cases hne : n.exclusive <;> simp_all [Ne.symm hsame, Span.touches_comm x.span]
      · refine
          .inl
            (.inr
              ⟨⟨_, l.target⟩, by simp [Ghost.pushed, h.inherits l hl hh],
                ⟨⟨⟨⟨rfl, hr⟩, hs ▸ reachesVia_extend hreach hexact.root hexact.below⟩, by
                    rw [hex]; cases hne : n.exclusive <;> simp_all⟩,
                  hexy ▸ he2⟩⟩)
      · have ⟨_, _⟩ :=
          h.access l hl (hh ▸ hm) (hh ▸ hsame) hr (overlap_via hreach hexact hcomp.symm)
        simp_all

/-! ## Pushing new references -/

/-- Each reference a value pushed as a new variable holds is a new reference that `NewRefOk`
holds of, rooted at a variable in scope and exclusive as its slot. -/
public def NewRefs (g : Ghost) (st : State) (p : Pushed) : Prop :=
  ∀ x ∈ held p.v,
    ∃ n,
      NewRefOk g st n p.targets ∧
        x.span = n.span ∧
        n.root < g.ctx.vars.length ∧ (g.pushed p).exclusiveAt g.ctx.vars.length x = n.exclusive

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
public theorem NewValue.push {g : Ghost} {st : State} {p : Pushed} (h : NewValue g st p) {L : List Nat}
    (hinv : g.Inv (g.liveAfter ++ L) st) :
    (g.pushed p).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push p.v) := by
  have lies :
    ∀ x ∈ held p.v,
      x.span.path.root < st.cells.length ∧ (st.cellAt x.span.path.root).all refFree = true :=
    fun x hx => by
    obtain ⟨n, hn, hs, _⟩ := h.news x hx; rw [hs]
    cases hn.made with
    | own hroot _ hcell =>
      exact
        ⟨by
          rw [hroot, hinv.len]; omega, hroot ▸ hcell⟩
    | via _ _ hc hx hexact _ _ =>
      rw [hexact.root]
      exact
        ⟨root_lt_of_down hinv.down (State.mem_of_cellAt hc) hx,
          (hinv.cells _ (State.mem_of_cellAt hc)).2 _ hx⟩
  exact
    Ghost.Inv.push
      { old := hinv, apart := h.apart, shape := h.shape, scope := h.scope,
        liveSub := fun _ hx _ => by
          simp at hx; exact List.mem_append_left _ (hx.resolve_right (by omega)),
        down := pointsBelow_of_held fun x hx => (lies x hx).1,
        pointsAt := fun x hx => (lies x hx).2,
        covered := fun x hx => by
          obtain ⟨_, hn, hs, _, he⟩ := h.news x hx; exact (hn.pushed hs he).1,
        pairs := fun x hx => by
          obtain ⟨_, hn, hs, _, he⟩ := h.news x hx; exact (hn.pushed hs he).2 }

/-- A new reference or slice value that `NewRefOk` holds of, of a type exclusive as it is,
holds only new references. -/
public theorem NewRefOk.single {g : Ghost} {st : State} {n : NewRef} {p : Pushed}
    (h : NewRefOk g st n p.targets) (hr : n.root < g.ctx.vars.length)
    (hv : held p.v = [⟨[], n.span⟩] ∧ slotExclusive p.ty [] = n.exclusive) : NewRefs g st p := by
  intro x hx; rw [hv.1, List.mem_singleton] at hx; subst hx
  exact ⟨n, h, rfl, hr, by simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, hv.2]⟩

/-! ## The borrows -/

private theorem rootPath_borrowCtx (g : Ghost) : ∀ p, rootPath g.borrowCtx p = rootPath g.ctx p
  | .var _ => rfl
  | .field base _ | .index base _ | .deref base => by simp [rootPath, rootPath_borrowCtx g base]

private theorem rootPath_lt {c : Check.Ctx} :
    ∀ {p : Place} {t : Ty}, Check.placeTy c p = .ok t → (rootPath c p).1 < c.vars.length
  | .var _, _, h => by
    obtain ⟨_, hv, _⟩ := placeTy_var.mp h; have := (List.getElem?_eq_some_iff.mp hv).1
    simp only [rootPath, level]; omega
  | .field base _, _, h => by
    obtain ⟨_, _, hb, _⟩ := placeTy_field h; exact rootPath_lt (p := base) hb
  | .index base _, _, h => by
    rcases placeTy_index h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact rootPath_lt (p := base) hb
  | .deref base, _, h => by
    obtain ⟨_, hb⟩ := placeTy_deref h; exact rootPath_lt (p := base) hb

private theorem rootPath_mem_placeLevels (c : Check.Ctx) : ∀ p : Place, (rootPath c p).1 ∈ placeLevels c p
  | .var _ => by simp [rootPath, placeLevels]
  | .field base _ | .deref base => rootPath_mem_placeLevels c base
  | .index base _ => List.mem_append_left _ (rootPath_mem_placeLevels c base)

/-- The places a borrow points at are rooted at variables in scope. -/
private theorem borrowTargets_scope {g : Ghost} {live : List Nat} {st : State} (hinv : g.Inv live st)
    {ex : Bool} {p : Place} {t : Ty} (hpt : Check.placeTy g.ctx p = .ok t) :
    ∀ x ∈ borrowTargets g.borrowCtx g.loans ex p, x.root ≤ g.ctx.vars.length := by
  intro x hx; have hlt := rootPath_lt hpt
  simp only [borrowTargets, rootPath_borrowCtx g p, List.mem_cons] at hx
  rcases hx with rfl | hx; · exact Nat.le_of_lt hlt
  exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) hx) (Nat.le_of_lt hlt)

/-- What the checker gives at a borrow of a place, exclusive when `ex` is set, with the
variables `L` live at it besides those live after it. This is proof-only evidence. -/
private structure BorrowFacts (g : Ghost) (L : List Nat) (ex : Bool) (p : Place) : Prop where
  /-- the place's variables are live -/
  live : ∀ x ∈ placeLevels g.ctx p, x ∈ L
  /-- the checker's access to the place -/
  access : access g.borrowCtx g.loans (g.liveAfter ++ L) ex p = .ok ()

/-- A borrow of a place the checker accepts, which points at the places `borrowTargets` gives,
makes a new reference that `NewRefOk` holds of, given where it lies. -/
private theorem BorrowFacts.newRefOk {g : Ghost} {L : List Nat} {st : State} {ex : Bool} {p : Place}
    {X : Span} {targets : List Target} (h : BorrowFacts g L ex p)
    (ht : ∀ t ∈ borrowTargets g.borrowCtx g.loans ex p, t ∈ targets)
    (hinv : g.Inv (g.liveAfter ++ L) st)
    (hm : Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩) :
    NewRefOk g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩ targets := by
  have hrp : rootPath g.borrowCtx p = rootPath g.ctx p := rootPath_borrowCtx g p
  refine
    ⟨hinv.mono fun _ hx =>
        List.mem_append.mpr
          ((List.mem_append.mp hx).imp_right fun hx => by
            rw [List.mem_singleton.mp hx]; exact h.live _ (rootPath_mem_placeLevels _ p)),
      hm, fun l hl hm hne hr hov =>
      access_refuses h.access hl (List.mem_append_left _ hm) (hrp ▸ hne) (hrp ▸ hr) (hrp ▸ hov),
      ht _ (by simp [borrowTargets, hrp]), fun l hl hh =>
      ht _
        (by
          simp only [borrowTargets, hrp, List.mem_cons]
          exact .inr ((show l.holder = (rootPath g.ctx p).1 from hh) ▸ mem_heldBy hl))⟩

public theorem expectWritable_ok {c : Check.Ctx} {p : Place} {what : String}
    (h : Check.expectWritable c p what = .ok ()) : Check.placeWritable c p = .ok true := by
  unfold Check.expectWritable at h; obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b <;> simp_all [throw_ne_ok]

private theorem throw_bind_ne {α : Type} {m : String} {k : Unit → Except String α} {r : α} :
    (throw m >>= k) ≠ .ok r := fun h => by
  obtain ⟨_, h, _⟩ := bind_eq_ok h; exact throw_ne_ok h

/-- A term whose run visits only itself keeps the invariant when its outcomes do. -/
private theorem keeps_one {ctx : Ctx} {e : Exp} (hv : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (h : ∀ g st out, Good g e st → e.eval ctx st = some out → g.post e out = true) : Keeps ctx e :=
  fun g st _ hgood => ⟨by simp [hv, hgood], fun out hout => h g st out (good_iff.mp hgood) hout⟩

private theorem single_post {g : Ghost} {e : Exp} {st : State} {ty pt : Ty} {ex : Bool} {p : Place}
    {X : Span} {v : Val} (hgood : Good g e st) (hty : Check.typeOf g.ctx e = .ok (some ty))
    (hb :
      borrowExp g.borrowCtx g.loans g.liveAfter e = .ok (borrowTargets g.borrowCtx g.loans ex p))
    (hpt : Check.placeTy g.ctx p = .ok pt) (hL : ∀ x ∈ placeLevels g.ctx p, x ∈ usedLevels g.ctx e)
    (hacc : access g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx e) ex p = .ok ())
    (hm : Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩) (hv : held v = [⟨[], X⟩])
    (hsh : shapeOk ty v = true) (hex : slotExclusive ty [] = ex) :
    g.post e ⟨.normal v, st.tick⟩ = true :=
  post_normal.mpr
    ⟨_, _, hty, hb,
      .ofCells
        (NewValue.push (p := ⟨ty, .local, _, v⟩)
          ⟨(BorrowFacts.newRefOk ⟨hL, hacc⟩ (fun _ h => h) hgood.inv hm).single (rootPath_lt hpt)
              ⟨hv, hex⟩,
            by simp [hv, heldApart], hsh, borrowTargets_scope hgood.inv hpt⟩
          hgood.inv)
        rfl⟩

/-- A borrow keeps the invariant. -/
public theorem borrow_keeps (ctx : Ctx) (ex : Bool) (p : Place) : Keeps ctx (.borrow ex p) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht; simp only [Check.typeOf] at ht'; obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨hw, hfree, rfl⟩ :
    (ex = true → Check.placeWritable g.ctx p = .ok true) ∧
      Lower.Ty.holdsRef tp = false ∧ t = some (.ref ex tp) :=
    by
    split at ht'
    · obtain ⟨⟨⟩, hwr, ht'⟩ := bind_eq_ok ht'
      split at ht' <;> try exact absurd ht' throw_bind_ne
      exact
        ⟨fun _ => expectWritable_ok hwr, by simpa using ‹¬Lower.Ty.holdsRef tp = true›,
          pure_eq_ok ht'⟩
    · split at ht' <;> try exact absurd ht' throw_bind_ne
      exact
        ⟨fun h => absurd h ‹¬ex = true›, by simpa using ‹¬Lower.Ty.holdsRef tp = true›,
          pure_eq_ok ht'⟩
  have hb' := hb; simp only [borrowExp, Ghost.usedLevels_borrowCtx] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'; cases pure_eq_ok hb'
  simp only [Exp.eval, Option.map_eq_some_iff] at hout; obtain ⟨R, hres, rfl⟩ := hout
  exact
    single_post hgood ht hb hpt (fun _ h => h) (accessPlace_access hacc)
      (resolve_made (width := ctx.width) hgood.inv none ⟨⟨tp, hpt, hfree⟩, hres⟩ hw).1 rfl
      (by simp [shapeOk, hfree]) rfl

/-- A slice keeps the invariant: a slice of an array is a new reference to the array's place,
and a slice of a slice lies inside the slice it is taken from. -/
public theorem slice_keeps (ctx : Ctx) (ex : Bool) (p : Place) (lo hi : Atom) :
    Keeps ctx (.slice ex p lo hi) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed; have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok (expectAtom_bind (expectAtom_bind ht'))
  have hb' := hb; simp only [borrowExp, Ghost.usedLevels_borrowCtx] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'; obtain ⟨⟨⟩, _, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, _, hb'⟩ := bind_eq_ok hb'; cases pure_eq_ok hb'
  have hshape := fun {path} (h : p.resolve ctx.width st = some path) =>
    (resolve_placeAt hgood.inv hpt h).shape
  simp only [Exp.eval] at hout; split at hout <;> try contradiction
  rename_i path l h hres _ _; split at ht'
  · rename_i elem n; have hfree := (place_ref_cases hgood.inv hpt).1.arr
    obtain ⟨hw, rfl⟩ :
      (ex = true → Check.placeWritable g.ctx p = .ok true) ∧ t = some (.slice ex elem) := by
      split at ht'
      · obtain ⟨⟨⟩, hwr, ht'⟩ := bind_eq_ok ht';
        exact ⟨fun _ => expectWritable_ok hwr, pure_eq_ok ht'⟩
      · exact ⟨fun h => absurd h ‹_›, pure_eq_ok ht'⟩
    split at hout <;> try contradiction
    · split at hout <;> cases hout
      exact
        single_post hgood ht hb hpt (fun x hx => by simp [usedLevels, hx]) (accessPlace_access hacc)
          (resolve_made (width := ctx.width) hgood.inv (some (l, h - l)) ⟨⟨_, hpt, hfree⟩, hres⟩
              hw).1
          rfl (by simpa [shapeOk, Lower.Ty.holdsRef] using hfree) rfl
    · have := refFree_of_shapeOk hfree (hshape hres _ ‹_›); simp [refFree, pointsBelow] at this
  · rename_i ex' elem
    obtain ⟨hex', rfl⟩ : (ex = true → ex' = true) ∧ t = some (.slice ex elem) := by
      split at ht'
      · exact absurd ht' throw_bind_ne
      · rename_i hn; exact ⟨fun h => by simpa [h] using hn, pure_eq_ok ht'⟩
    split at hout <;> try contradiction
    · obtain ⟨_, _, _, _, h⟩ := shapeOk_slice (hshape hres _ ‹_›); cases h
    · rename_i array start len hsl; split at hout <;> cases hout
      obtain ⟨cell, sel, hs, hex⟩ := ref_slot hgood.inv hpt hres ⟨_, hsl, rfl⟩
      exact
        single_post hgood ht hb hpt (fun x hx => by simp [usedLevels, hx]) (accessPlace_access hacc)
          (hs.copy (X := ⟨array, some (start + l, h - l)⟩) rfl
            (fun _ =>
              touches_within
                (.whole rfl rfl (.inr ⟨start, len, _, _, rfl, rfl, by omega, by omega⟩)))
            fun hexx => by simp [hex, slotExclusive, hex' hexx])
          rfl (by simp [shapeOk, (place_ref_cases hgood.inv hpt).1.slice]) rfl
  · exact absurd ht' throw_ne_ok

/-- A double borrow keeps the invariant: each of its two references is a new reference, and the
two do not touch. -/
public theorem borrow2_keeps (ctx : Ctx) (p q : Place) : Keeps ctx (.borrow2 p q) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed; have ht' := ht
  simp only [Check.typeOf] at ht'; obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨tq, hqt, ht'⟩ := bind_eq_ok ht'; obtain ⟨⟨⟩, hwp, ht'⟩ := bind_eq_ok ht'
  obtain ⟨⟨⟩, hwq, ht'⟩ := bind_eq_ok ht'
  have htp : t = some (.pair (.ref true tp) (.ref true tq)) := by
    split at ht' <;>
      first
      | exact absurd ht' throw_bind_ne
      | exact pure_eq_ok ht'
  have hb' := hb
  simp only [borrowExp, placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl, hpt, hqt,
    Ghost.usedLevels_borrowCtx, bind, Except.bind] at hb'
  split at hb' <;> try exact absurd hb' throw_ne_ok
  rename_i hrefs; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrefs
  obtain ⟨⟨⟩, haccp, hb'⟩ := bind_eq_ok hb'; obtain ⟨⟨⟩, haccq, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'; simp only [Exp.eval] at hout; split at hout <;> try contradiction
  rename_i pp qq hrp hrq; split at hout <;> cases hout; rename_i hdis
  have mk :=
    fun {a} {ta} (ha : Check.placeTy g.ctx a = .ok ta) (hf : Lower.Ty.holdsRef ta = false) {pa}
      (hr : a.resolve ctx.width st = some pa)
      (hw : Check.expectWritable g.ctx a "a double borrow" = .ok ())
      (hacc :
        accessPlace g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx (.borrow2 p q)) true a =
          .ok ())
      (hL : ∀ x ∈ placeLevels g.ctx a, x ∈ usedLevels g.ctx (.borrow2 p q)) {T}
      (hsub : ∀ x ∈ borrowTargets g.borrowCtx g.loans true a, x ∈ T) =>
    BorrowFacts.newRefOk ⟨hL, accessPlace_access hacc⟩ hsub hgood.inv
      (resolve_made (width := ctx.width) hgood.inv none ⟨⟨_, ha, hf⟩, hr⟩ fun _ =>
          expectWritable_ok hw).1
  refine
    post_normal.mpr
      ⟨_, _, by rw [ht, htp], hb,
        .ofCells
          (NewValue.push (p := ⟨_, .local, _, .agg [.ref pp, .ref qq]⟩)
            ⟨fun x hx => ?_, ?_, by simp [shapeOk, refPair, hrefs.1, hrefs.2], fun _ hx =>
              (List.mem_append.mp hx).elim (borrowTargets_scope hgood.inv hpt _)
                (borrowTargets_scope hgood.inv hqt _)⟩
            hgood.inv)
          rfl⟩
  · simp only [held, heldElems] at hx; simp at hx; rcases hx with rfl | rfl
    · exact
        ⟨_,
          mk hpt hrefs.1 hrp hwp haccp (fun _ => List.mem_append_left _) fun _ =>
            List.mem_append_left _,
          rfl, rootPath_lt hpt, by
          simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, slotExclusive, fieldExclusive]⟩
    · exact
        ⟨_,
          mk hqt hrefs.2 hrq hwq haccq (fun _ => List.mem_append_right _) fun _ =>
            List.mem_append_right _,
          rfl, rootPath_lt hqt, by
          simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, slotExclusive, fieldExclusive]⟩
  · simp [Path.disjoint, held, heldElems, heldApart, Span.touches] at hdis ⊢
    rcases hdis with h | h <;> simp [h]

/-! ## Reads -/

/-- A read of a place keeps the invariant: a value without references holds none, a read of a
variable is a copy of it, and a read of a field of a pair is a new reference that copies the
pair's reference there. -/
public theorem read_keeps (ctx : Ctx) (p : Place) : Keeps ctx (.read p) := by
  refine keeps_one (fun _ _ => by simp [cvisits]) fun g st out hgood hout => ?_
  obtain ⟨targets, hb⟩ := hgood.borrowed; obtain ⟨ty, hpt, hacc, htargets⟩ := readChecked_ok hb
  rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl] at hpt;
  rw [Ghost.usedLevels_borrowCtx] at hacc
  have htyR : Check.typeOf g.ctx (.read p) = .ok (some ty) := by
    simp [Check.typeOf, hpt, bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval] at hout; split at hout <;> try contradiction
  rename_i path hres; obtain ⟨v, hget, rfl⟩ := Option.map_eq_some_iff.mp hout
  have hplace := resolve_placeAt hgood.inv hpt hres; cases hr : Lower.Ty.holdsRef ty
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets; subst htargets
    exact
      hgood.inv.tick.postRefFree htyR hb (refFree_of_shapeOk hr (hplace.shape v hget)) hr fun _ =>
        List.mem_append_left _
  rcases (place_ref_cases hgood.inv hpt).2 hr with ⟨idx, rfl⟩ | ⟨idx, k, var, a, b, rfl, -, -, hk⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hpt;
    have hidx := (List.getElem?_eq_some_iff.mp hvar).1
    have htyA : Check.typeOf g.ctx (.atom (.var idx)) = Check.typeOf g.ctx (.read (.var idx)) := by
      simp [Check.typeOf, Check.atomTy, Check.placeTy, Check.placeWritable.placeTy]
    have hbA :
      borrowExp g.borrowCtx g.loans g.liveAfter (.atom (.var idx)) =
        borrowExp g.borrowCtx g.loans g.liveAfter (.read (.var idx)) := by
      simp [borrowExp, usedLevels, placeLevels, atomLevels]
    rw [← post_congr _ htyA hbA]
    refine
      (var_keeps ctx idx g st (fun _ hs => by simp [Exp.callees] at hs)
            (good_iff.mpr
              ⟨by simpa [usedLevels, placeLevels, atomLevels] using hgood.inv, htyA ▸ hgood.typed,
                hbA ▸ hgood.borrowed⟩)).2
        _ ?_
    rw [hgood.inv.resolve_var hidx hres, State.get_eq, cellAt_var hgood.inv.len hidx] at hget
    cases hc : st.cells[idx]? <;> simp_all [Exp.eval, Atom.eval, Val.get]
  · obtain ⟨tyT, rfl⟩ : ∃ tyT, ty = .ref true tyT := by
      rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨hyFree, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
    obtain ⟨cell, sel, hs, hex⟩ := ref_slot hgood.inv hpt hres ⟨_, hget, rfl⟩
    obtain rfl : targets = borrowTargets g.borrowCtx g.loans true (.field (.var idx) k) := by
      rw [htargets]; simp [Lower.Ty.holdsRef, holdsExclusive, borrowTargets]
    exact
      single_post hgood htyR hb hpt (fun x hx => by simpa [usedLevels] using hx) hacc
        (hs.copy (X := ⟨target, none⟩) rfl (fun _ h => h) (by simp [hex, slotExclusive])) rfl
        (by simp [shapeOk, hyFree]) rfl

end Millipede.Borrow.NoAlias
