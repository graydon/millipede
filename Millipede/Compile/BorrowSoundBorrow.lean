module

public import Millipede.Compile.BorrowSoundCall
public import Millipede.Compile.BorrowSoundSteps2

/-!
# Borrows keep the invariant

A borrow, a double borrow and a slice push a new reference whose loans are the place's root
variable at the place's steps and that variable's loans. `resolve_made` proves where it lies,
`Made`: directly in the root's own cell (`OwnRef`), which holds no reference, or through a
reference or slice that a slot of the root's cell holds (`ViaRef` and `Slot`, which `ref_slot`
finds). `NewRefPush.covered` and `NewRefPush.pairs` prove that it is covered and linked to every
live reference it touches, and `NewValue.push` that pushing it keeps the invariant.
`borrow_keeps`, `borrow2_keeps`, `slice_keeps` and `read_keeps` put this together; a read of a
field of a pair is a new reference.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Where a new reference lies -/

/-- A new reference the checker records as borrowing a place: the level of the place's root
variable, the steps from it, the span the reference passes, and whether it is exclusive. This
is data. -/
private structure NewRef where
  /-- the level of the place's root variable -/
  root : Nat
  /-- the steps from the root variable to the place -/
  steps : List Step
  /-- the span the reference passes -/
  span : Span
  /-- whether the reference is exclusive -/
  exclusive : Bool

/-- Proof-only evidence that a new reference lies directly inside its root variable's own
reference-free cell at the path given by its steps. -/
private structure OwnRef (g : Ghost) (st : State) (n : NewRef) : Prop where
  /-- the reference points into the root variable's cell -/
  root : n.span.path.root = g.base + n.root
  /-- the steps match the reference's selector path one for one -/
  exact : Exact n.steps n.span.path.sel
  /-- the root variable's cell holds no references -/
  cellFree : (st.cellAt (g.base + n.root)).all refFree = true

/-- Proof-only evidence that a new reference lies inside an existing reference or slice `x` held
in the root variable's cell `cell`. -/
private structure ViaRef (g : Ghost) (st : State) (n : NewRef) (cell : Val) (x : Held) : Prop where
  /-- the root variable's cell is `cell` -/
  cellAt : st.cellAt (g.base + n.root) = some cell
  /-- `cell` holds `x` -/
  mem : x ∈ held cell
  /-- the steps reach `n.span.path` through `x` -/
  exact : ExactVia x n.steps n.span.path
  /-- any span touching `n.span` also touches `x.span` -/
  within : ∀ a : Span, a.touches n.span = true → a.touches x.span = true
  /-- an exclusive new reference comes from an exclusive `x` -/
  excl : n.exclusive = true → g.exclusiveAt n.root x = true

/-- How a new reference lies in the store: in its root variable's own cell (`OwnRef`), or through
a reference or slice held by that cell (`ViaRef`). This is proof-only evidence. -/
private inductive Made (g : Ghost) (st : State) (n : NewRef) : Prop
  /-- in the root variable's own cell -/
  | own (h : OwnRef g st n)
  /-- through a reference or slice the root variable holds -/
  | via (cell : Val) (x : Held) (h : ViaRef g st n cell x)

/-- Where a new reference lies, with the references of the root variable's cell above its
steps, so that more steps go past them. This is proof-only evidence. -/
private def MadeAbove (g : Ghost) (st : State) (n : NewRef) : Prop :=
  Made g st n ∧
    ∀ cell x,
      st.cellAt (g.base + n.root) = some cell → x ∈ held cell → x.sel.length < n.steps.length

/-- One more step below where a new reference lies lies there too, when the references of the
root variable's cell lie above the steps. -/
private theorem MadeAbove.snoc {g : Ghost} {st : State} {n : NewRef} (h : MadeAbove g st n)
    (e : StepEdge) (run : Option (Nat × Nat)) :
    MadeAbove g st
      ⟨n.root, n.steps ++ [e.step], ⟨⟨n.span.path.root, n.span.path.sel ++ [e.sel]⟩, run⟩,
        n.exclusive⟩ :=
  ⟨match h.1 with
    | .own o => .own ⟨o.root, o.exact.snoc e.may, o.cellFree⟩
    | .via cell x v =>
      let hsnoc := v.exact.snoc (e := e) (h.2 cell x v.cellAt v.mem)
      .via cell x
        ⟨v.cellAt, v.mem, hsnoc, fun _ =>
          touches_within
            (within_of_exactVia hsnoc (by simpa using Nat.lt_succ_of_lt (h.2 cell x v.cellAt v.mem))
              run),
          v.excl⟩,
    fun c x hc hx => by simpa using Nat.lt_succ_of_lt (h.2 c x hc hx)⟩

/-- Ghost state, runtime store, root path, cell value, and held reference identifying a slot.
This is data. -/
private structure SlotRef where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- runtime evaluation state -/
  state : State
  /-- root variable level and steps from it -/
  rp : Nat × List Step
  /-- cell value at the root variable -/
  cell : Val
  /-- held reference or slice inside `cell` -/
  held : Held

/-- A slot of the cell of the root variable `s.rp.1` that holds the reference or slice `s.held`
and no reference below it, and that the steps `s.rp.2` select. This is proof-only evidence. -/
private structure Slot (s : SlotRef) : Prop where
  /-- the root variable's cell -/
  cellAt : s.state.cellAt (s.ghost.base + s.rp.1) = some s.cell
  /-- the cell holds `s.held` -/
  mem : s.held ∈ held s.cell
  /-- the cell holds no reference below `s.held`'s slot -/
  above : ∀ y ∈ held s.cell, y.sel.length ≤ s.held.sel.length
  /-- the steps select the slot -/
  steps : s.rp.2 = s.held.sel.map .field

/-- Proof-only evidence that stepping one step past a slot yields a reference at `span`. -/
private structure SlotStep (s : SlotRef) (step : Step) (span : Span) (ex : Bool) : Prop where
  /-- the single step matches `span.path` past `s.held` -/
  tail : TailExact s.held span.path [step]
  /-- `span.path` stays in `s.held`'s target cell -/
  root : span.path.root = s.held.span.path.root
  /-- `span.path` extends `s.held`'s selector path -/
  below : s.held.span.path.sel <+: span.path.sel
  /-- an exclusive new reference comes from an exclusive slot -/
  excl : ex = true → s.ghost.exclusiveAt s.rp.1 s.held = true

/-- A new reference one step past a slot that holds a reference or slice lies through it, and
the references of the slot's cell lie above its steps. -/
private theorem Slot.made {s : SlotRef} {step : Step} {span : Span} {ex : Bool} (h : Slot s)
    (hs : SlotStep s step span ex) :
    MadeAbove s.ghost s.state ⟨s.rp.1, s.rp.2 ++ [step], span, ex⟩ :=
  have hexact : ExactVia s.held (s.rp.2 ++ [step]) span.path :=
    ⟨hs.root, hs.below, ⟨[step], by simpa [h.steps] using afterSlot_map [step] s.held.sel, hs.tail⟩⟩
  ⟨.via s.cell s.held
      ⟨h.cellAt, h.mem, hexact, fun _ =>
        touches_within (within_of_exactVia hexact (by simp [h.steps]) span.run), hs.excl⟩,
    fun _ y hc hy => by
    cases h.cellAt.symm.trans hc
    grind [h.above y hy, h.steps]⟩

/-- Proof-only evidence that a new reference copies or narrows the span held at slot `s`. -/
private structure SlotCopy (s : SlotRef) (span : Span) (ex : Bool) : Prop where
  /-- the new reference shares `s.held`'s path -/
  path : span.path = s.held.span.path
  /-- any span touching `span` also touches `s.held.span` -/
  within : ∀ a : Span, a.touches span = true → a.touches s.held.span = true
  /-- an exclusive new reference comes from an exclusive slot -/
  excl : ex = true → s.ghost.exclusiveAt s.rp.1 s.held = true

/-- A new reference that copies the reference or slice of a slot, or lies inside it, lies
through it. -/
private theorem Slot.copy {s : SlotRef} {span : Span} {ex : Bool} (h : Slot s)
    (hc : SlotCopy s span ex) : Made s.ghost s.state ⟨s.rp.1, s.rp.2, span, ex⟩ :=
  .via s.cell s.held
    ⟨h.cellAt, h.mem,
      ⟨by rw [hc.path], by simp [hc.path],
        ⟨[], by simpa [h.steps] using afterSlot_map [] s.held.sel, .copy⟩⟩,
      hc.within, hc.excl⟩

/-- Resolving a field projection yields the base path extended with the field index. -/
private theorem resolve_field {width : Width} {st : State} {base : Place} {k : Nat} {R : Path}
    (h : (Place.field base k).resolve width st = some R) :
    ∃ bp, base.resolve width st = some bp ∧ R = ⟨bp.root, bp.sel ++ [k]⟩ := by
  simp only [Place.resolve] at h
  split at h <;> cases h
  exact ⟨_, by assumption, rfl⟩

/-- Proof-only evidence that a well-typed place resolves to a value holding a single reference or
slice `span`. -/
private structure RefPlace (s : InvState) (p : Place) (ty : Ty) (path : Path) (span : Span) :
    Prop where
  /-- the place has type `ty` -/
  placeTy : Check.placeTy s.ghost.ctx p = .ok ty
  /-- the place resolves to `path` -/
  resolve : p.resolve s.width s.state = some path
  /-- the value at `path` holds only `span` -/
  val : ∃ v, s.state.get path = some v ∧ held v = [⟨[], span⟩]

/-- A place whose value is a reference or slice is a slot of its root variable's cell, as only
a variable or a field of a pair of references holds one, exclusive as the place's type is. -/
private theorem ref_slot {s : InvState} {p : Place} {ty : Ty} {path : Path} {span : Span}
    (hp : RefPlace s p ty path span) :
    ∃ cell sel,
      Slot ⟨s.ghost, s.state, rootPath s.ghost.ctx p, cell, ⟨sel, span⟩⟩ ∧
        s.ghost.exclusiveAt (rootPath s.ghost.ctx p).1 ⟨sel, span⟩ = slotExclusive ty [] := by
  obtain ⟨v, hget, hv⟩ := hp.val
  cases hr : Lower.Ty.holdsRef ty
  · exact
      absurd
        (held_of_refFree _
          (refFree_of_shapeOk hr ((resolve_placeAt s hp.placeTy hp.resolve).shape v hget)))
        (by simp [hv])
  rcases (place_ref_cases s.inv hp.placeTy).2 hr with ⟨idx, rfl⟩ | ⟨pf, hpf⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hp.placeTy
    obtain ⟨cell, hcell, -⟩ := LiveInv.varCell ⟨s.ghost, s.live, s.state, s.inv⟩ hvar
    rw [resolve_var s (List.getElem?_eq_some_iff.mp hvar).1 hp.resolve, State.get_eq] at hget
    simp only [hcell, Option.bind_some, Val.get, Option.some.injEq] at hget
    subst hget
    exact
      ⟨cell, [], ⟨hcell, by simp [hv], by simp [hv], rfl⟩, by
        simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar]⟩
  · have hres := hp.resolve
    rw [hpf.isField] at hres ⊢
    obtain ⟨cell, hcell, hshape⟩ := LiveInv.varCell ⟨s.ghost, s.live, s.state, s.inv⟩ hpf.varAt
    rw [hpf.pairTy] at hshape
    obtain ⟨p0, q0, rfl⟩ := (shapeOk_pair hshape).2.2
    obtain ⟨bp', hbp', rfl⟩ := resolve_field hres
    rw [resolve_var s (List.getElem?_eq_some_iff.mp hpf.varAt).1 hbp', State.get_eq, hcell] at hget
    rcases hpf.selected with ⟨hf, rfl⟩ | ⟨hf, rfl⟩ <;>
      ( rw [hf] at hget ⊢
        simp [Val.get] at hget
        subst hget
        simp [held] at hv
        rw [← hv]
        exact
          ⟨.agg [.ref p0, .ref q0], [pf.field],
            ⟨hcell, by simp [hf, held, heldElems], by simp [hf, held, heldElems], by
              simp [hf, rootPath]⟩,
            by
            simp [hf, rootPath, Ghost.exclusiveAt, Ghost.varTy_level hpf.varAt, hpf.pairTy,
              slotExclusive, fieldExclusive]⟩)

/-- Proof-only evidence that a reference-free place resolves to `R` and is writable when borrowed
exclusively. -/
private structure BorrowPlace (s : InvState) (p : Place) (R : Path) (ex : Bool) : Prop where
  /-- the place has a reference-free type -/
  typed : ∃ t, Check.placeTy s.ghost.ctx p = .ok t ∧ Lower.Ty.holdsRef t = false
  /-- the place resolves to `R` -/
  resolve : p.resolve s.width s.state = some R
  /-- an exclusive borrow requires the place to be writable -/
  writable : ex = true → Check.placeWritable s.ghost.ctx p = .ok true

/-- A dereference place lies one step past its slot for `resolve_made`. -/
private theorem resolve_made_deref {s : InvState} {base : Place} {R : Path} {ex : Bool}
    (run : Option (Nat × Nat)) (hp : BorrowPlace s (.deref base) R ex) :
    MadeAbove s.ghost s.state
      ⟨(rootPath s.ghost.ctx (.deref base)).1, (rootPath s.ghost.ctx (.deref base)).2, ⟨R, run⟩,
        ex⟩ := by
  obtain ⟨_, ht, -⟩ := hp.typed
  obtain ⟨exb, htb⟩ := placeTy_deref ht
  have hres := hp.resolve
  rcases hbp : base.resolve s.width s.state with _ | bp <;> simp only [Place.resolve, hbp] at hres
  · cases hres
  split at hres <;> cases hres
  obtain ⟨cell, sel, hrs⟩ := ref_slot ⟨htb, hbp, ⟨_, ‹_›, rfl⟩⟩
  exact
    hrs.1.made
      ⟨.deref rfl ⟨by simp [stepsMatch], by simp⟩, rfl, List.prefix_refl _, fun he => by
        simpa [hrs.2, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
          Except.pure] using hp.writable he⟩

/-- Where the path a place resolves to lies: `Made`, for every run, and the references of the
place's root variable lie above the place's steps. -/
private theorem resolve_made (s : InvState) (ex : Bool) (run : Option (Nat × Nat)) :
    ∀ {p : Place} {R : Path},
      BorrowPlace s p R ex →
        MadeAbove s.ghost s.state
          ⟨(rootPath s.ghost.ctx p).1, (rootPath s.ghost.ctx p).2, ⟨R, run⟩, ex⟩
  | .var _, _, hp => by
    obtain ⟨_, ht, hfree⟩ := hp.typed
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht
    obtain ⟨cell, hcell, hshape⟩ := LiveInv.varCell ⟨s.ghost, s.live, s.state, s.inv⟩ hvar
    rw [resolve_var s (List.getElem?_eq_some_iff.mp hvar).1 hp.resolve]
    have hc := refFree_of_shapeOk hfree hshape
    exact
      ⟨.own ⟨rfl, ⟨rfl, rfl⟩, by simp [rootPath, hcell, hc]⟩, fun _ _ h hx => by
        simp_all [rootPath, held_of_refFree]⟩
  | .field base k, _, hp => by
    obtain ⟨_, ht, hfree⟩ := hp.typed
    obtain ⟨fs, l, hfld⟩ := placeTy_field ht
    obtain ⟨bp, hbp, rfl⟩ := resolve_field hp.resolve
    have hbfree : Lower.Ty.holdsRef (.struct fs l) = false :=
      (place_ref_cases s.inv hfld.1).1.struct.resolve_left fun ⟨a, b, rpt⟩ => by
        obtain ⟨rfl, rfl⟩ := refPair_eq rpt.isPair
        rcases pair_get hfld.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Lower.Ty.holdsRef] at hfree
    exact
      (resolve_made s ex run ⟨⟨_, hfld.1, hbfree⟩, hbp, hp.writable⟩).snoc
        ⟨.field k, k, by simp [stepMay]⟩ run
  | .index base a, _, hp => by
    obtain ⟨_, ht, -⟩ := hp.typed
    have hres := hp.resolve
    simp only [Place.resolve] at hres
    split at hres <;>
      first
      | cases hres
      | rename_i bp i hbp hi
    have hmay : ∀ st0, indexMay a st0 (st0 + i) = true ∧ stepMay (.index a) i = true := fun st0 =>
      by
      cases a <;> simp only [Atom.evalScalar, Atom.eval] at hi <;> (try split at hi) <;>
        simp_all [indexMay, stepMay]
    rcases placeTy_index ht with ⟨n, htb⟩ | ⟨exb, htb⟩
    · have hbfree := (place_ref_cases s.inv htb).1.arr
      split at hres <;> try contradiction
      · split at hres <;> cases hres
        exact
          (resolve_made s ex run
                ⟨⟨_, htb, hbfree⟩, hbp, fun he => by
                  simpa [Check.placeWritable, htb, bind, Except.bind] using hp.writable he⟩).snoc
            ⟨.index a, i, (hmay 0).2⟩ run
      · exact
          absurd (refFree_of_shapeOk hbfree ((resolve_placeAt s htb hbp).shape _ ‹_›))
            (by simp [pointsBelow])
    · split at hres <;> try contradiction
      · exact absurd ((resolve_placeAt s htb hbp).shape _ ‹_›) (by simp [shapeOk])
      · rename_i array start len hsl
        split at hres <;> cases hres
        obtain ⟨cell, sel, hrs⟩ := ref_slot ⟨htb, hbp, ⟨_, hsl, rfl⟩⟩
        exact
          hrs.1.made
            ⟨.index (sel := []) rfl ‹_› (by simp) (hmay start).1 ⟨rfl, rfl⟩, rfl,
              List.prefix_append _ _, fun he => by
              simpa [hrs.2, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
                Except.pure] using hp.writable he⟩
  | .deref _, _, hp => resolve_made_deref run hp

/-! ## A new reference is covered and linked -/

/-- What a new reference needs of the checker's state and the store at its borrow, given the
places the checker says it points at. This is proof-only evidence. -/
private structure NewRefOk (g : Ghost) (st : State) (n : NewRef) (targets : List Target) :
    Prop where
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

/-- A variable level whose cell exists at `g.base + r` lies in scope. -/
private theorem lt_of_cellAt {g : Ghost} {st : State} {r : Nat} {c : Val}
    (hlen : st.cells.length = g.base + g.ctx.vars.length) (hc : st.cellAt (g.base + r) = some c) :
    r < g.ctx.vars.length := by
  unfold State.cellAt at hc
  split at hc <;> simp_all <;> omega

/-- Ghost state, runtime state, new reference, pushed variable, and held slot for one pushed
reference. This is data. -/
private structure PushRef where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- runtime evaluation state -/
  state : State
  /-- new reference metadata -/
  ref : NewRef
  /-- pushed variable entry -/
  pushed : Pushed
  /-- held slot of the pushed value -/
  slot : Held

/-- Proof-only evidence that a new reference `r.ref` pushed in `r.pushed` matches held slot
`r.slot`. -/
private structure NewRefPush (r : PushRef) : Prop where
  /-- the new reference meets `NewRefOk` -/
  refOk : NewRefOk r.ghost r.state r.ref r.pushed.targets
  /-- the held slot carries `r.ref`'s span -/
  sameSpan : r.slot.span = r.ref.span
  /-- the pushed variable's slot exclusiveness matches `r.ref.exclusive` -/
  sameExcl : (r.ghost.pushed r.pushed).exclusiveAt r.ghost.ctx.vars.length r.slot = r.ref.exclusive

/-- A new reference pushed as `r.slot` is covered by its own loan on the place, or by the loan
that covers the reference it is made through. -/
private theorem NewRefPush.covered {r : PushRef} (h : NewRefPush r) :
    (r.ghost.pushed r.pushed).covered r.ghost.ctx.vars.length r.slot = true := by
  rw [Ghost.covered_iff]
  cases h.refOk.made with
  | own o =>
    exact
      .inr
        ⟨⟨r.ghost.ctx.vars.length, ⟨r.ref.root, r.ref.steps, r.ref.exclusive⟩⟩, by
          simp [Ghost.pushed, h.refOk.own], rfl, by
          simp [Ghost.pushed, Ghost.pushVar, h.sameSpan, o.root], by
          simpa [h.sameSpan] using o.exact.1, by grind [h.sameExcl]⟩
  | via cell x v =>
    obtain ⟨t, ht⟩ := v.exact.below
    exact
      (Ghost.covered_iff.mp
            (h.refOk.inv.covered _
              (mem_heldAt (lt_of_cellAt h.refOk.inv.len v.cellAt) ⟨cell, v.cellAt, v.mem⟩))).imp
        (by grind [Ghost.pushed, Ghost.pushVar, h.sameSpan, v.exact.root]) fun ⟨l, hl, cover⟩ =>
        ⟨⟨r.ghost.ctx.vars.length, l.target⟩, by
          simp [Ghost.pushed, h.refOk.inherits l hl cover.holder], rfl, by
          grind [Ghost.pushed, Ghost.pushVar, h.sameSpan, v.exact.root, cover.root], by
          simpa [h.sameSpan, ← ht] using stepsMatch_append t cover.steps, by
          grind [h.sameExcl, cover.exclusive, v.excl]⟩

/-- Proof-only evidence that an existing live held reference `b` conflicts with new reference `n`. -/
private structure ConflictingHeld (g : Ghost) (st : State) (n : NewRef) (b : Nat × Held) :
    Prop where
  /-- `b` is held in `st` -/
  mem : b ∈ g.heldAt st
  /-- `b`'s holder is live after the term -/
  live : b.1 ∈ g.liveAfter
  /-- `n`'s span touches `b`'s span -/
  touches : n.span.touches b.2.span = true
  /-- at least one of the two references is exclusive -/
  someExcl : (n.exclusive || g.exclusiveAt b.1 b.2) = true

/-- Conflict case of `NewRefPush.pairs` when the new reference lies directly in its root
variable's own cell. -/
private theorem pairs_own {r : PushRef} {b : Nat × Held} (h : NewRefPush r)
    (own : OwnRef r.ghost r.state r.ref) (conf : ConflictingHeld r.ghost r.state r.ref b) :
    False := by
  rcases b with ⟨h', y⟩
  obtain ⟨hroot, hcomp⟩ := touches_comparable conf.touches
  obtain ⟨l, hl, cover⟩ :=
    (Ghost.covered_iff.mp (h.refOk.inv.covered _ conf.mem)).resolve_left (by grind [own.root])
  have hne : h' ≠ r.ref.root := fun he => by
    obtain ⟨_, -, hb⟩ := by simpa [he, Ghost.heldAt] using conf.mem
    have hcell := own.cellFree
    split at hb <;> simp_all [held_of_refFree]
  have hacc :=
    h.refOk.access l hl (by grind [cover.holder, conf.live]) (by grind [cover.holder])
      (by grind [cover.root, own.root]) (overlap_exact cover.steps own.exact hcomp.symm)
  grind [cover.exclusive, conf.someExcl]

/-- Conflict case of `NewRefPush.pairs` when the new reference lies through an existing reference
held by the root variable. -/
private theorem pairs_via {r : PushRef} {b : Nat × Held} (h : NewRefPush r)
    (hvia : ∃ cell x, ViaRef r.ghost r.state r.ref cell x)
    (conf : ConflictingHeld r.ghost r.state r.ref b) :
    (r.ghost.pushed r.pushed).pairOk (r.ghost.liveAfter ++ [r.ghost.ctx.vars.length])
        (r.ghost.ctx.vars.length, r.slot) b =
      true := by
  obtain ⟨cell, x, via⟩ := hvia
  rcases b with ⟨h', y⟩
  have hexy := Ghost.exclusiveAt_pushed r.ghost r.pushed (mem_heldAt_lt conf.mem) y
  have hyx : y.span.touches x.span = true :=
    via.within _ (by simpa [Span.touches_comm] using conf.touches)
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true]
  by_cases hsame : h' = r.ref.root
  · have hyEq : y = x :=
      heldApart_eq (h.refOk.inv.cells cell (State.cellAt_mem via.cellAt)).1
        (held_of_mem_heldAt (by simpa [hsame] using conf.mem) via.cellAt) via.mem hyx
    exact
      .inl
        (.inr
          ⟨⟨r.ghost.ctx.vars.length, ⟨r.ref.root, r.ref.steps, r.ref.exclusive⟩⟩, by
            simp [Ghost.pushed, h.refOk.own], rfl, hsame.symm, by
            simpa [h.sameSpan, hyEq] using reachesVia_of_exactVia via.exact, by grind [h.sameExcl],
            by grind [via.excl, conf.someExcl]⟩)
  obtain ⟨_, hcomp⟩ := touches_comparable conf.touches
  have hpair :=
    h.refOk.inv.pairs _
      (mem_heldAt (lt_of_cellAt h.refOk.inv.len via.cellAt) ⟨cell, via.cellAt, via.mem⟩) _ conf.mem
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true] at hpair
  rcases hpair with (h0 | ⟨l, hl, link⟩) | ⟨l, hl, link⟩
  · grind [conf.live, conf.someExcl, via.excl, Span.touches_comm x.span]
  · exact
      .inl
        (.inr
          ⟨⟨r.ghost.ctx.vars.length, l.target⟩, by
            simp [Ghost.pushed, h.refOk.inherits l hl link.holder], rfl, link.targetRoot, by
            simpa [h.sameSpan] using reachesVia_extend link.reaches via.exact.root via.exact.below,
            by grind [h.sameExcl, link.holderExcl, via.excl], by
            simpa [hexy] using link.targetExcl⟩)
  · have hacc :=
      h.refOk.access l hl (by grind [link.holder, conf.live]) (by grind [link.holder])
        link.targetRoot (overlap_via link.reaches via.exact hcomp.symm)
    grind [link.holderExcl, link.targetExcl, conf.someExcl, via.excl]

/-- A new reference pushed as `r.slot` conflicts with no live reference without a link. -/
private theorem NewRefPush.pairs {r : PushRef} (h : NewRefPush r) :
    ∀ b ∈ r.ghost.heldAt r.state,
      (r.ghost.pushed r.pushed).pairOk (r.ghost.liveAfter ++ [r.ghost.ctx.vars.length])
        (r.ghost.ctx.vars.length, r.slot) b := by
  rintro ⟨h', y⟩ hb
  have hlt' := mem_heldAt_lt hb
  by_cases hm : h' ∈ r.ghost.liveAfter
  · by_cases hconf :
      r.ref.span.touches y.span = true ∧ (r.ref.exclusive || r.ghost.exclusiveAt h' y) = true
    · cases h.refOk.made with
      | own o => exact False.elim (pairs_own h o ⟨hb, hm, hconf.1, hconf.2⟩)
      | via cell x v => exact pairs_via h ⟨cell, x, v⟩ ⟨hb, hm, hconf.1, hconf.2⟩
    · simp only [Ghost.pairOk, h.sameExcl, Ghost.exclusiveAt_pushed r.ghost r.pushed hlt' y,
        h.sameSpan]
      cases ht : r.ref.span.touches y.span <;> simp_all
  · simp [Ghost.pairOk, hm, Nat.ne_of_lt hlt']

/-! ## Pushing new references -/

/-- What pushing a value whose references are new references needs. This is proof-only
evidence. -/
private structure NewValue (g : Ghost) (st : State) (p : Pushed) : Prop where
  /-- each reference the value holds is a new reference rooted in scope -/
  news : ∀ x ∈ held p.v, ∃ n, NewRefPush ⟨g, st, n, p, x⟩ ∧ n.root < g.ctx.vars.length
  /-- the value's references are apart -/
  apart : heldApart (held p.v) = true
  /-- the value has the shape of its type -/
  shape : shapeOk p.ty p.v = true
  /-- the places the value points at are rooted at variables in scope -/
  scope : ∀ t ∈ p.targets, t.root ≤ g.ctx.vars.length

/-- Pushing a value whose references are new references keeps the invariant. -/
private theorem NewValue.push {g : Ghost} {st : State} {p : Pushed} (h : NewValue g st p)
    {L : List Nat} (hinv : g.Inv (g.liveAfter ++ L) st) :
    (g.pushed p).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push p.v) := by
  have lies :
    ∀ x ∈ held p.v,
      x.span.path.root < st.cells.length ∧ (st.cellAt x.span.path.root).all refFree = true := by
    intro x hx
    obtain ⟨n, hn, _⟩ := h.news x hx
    rw [hn.sameSpan]
    cases hn.refOk.made with
    | own o =>
      have hroot : n.span.path.root = g.base + n.root := o.root
      exact ⟨by grind [hinv.len], by simpa [hroot] using o.cellFree⟩
    | via _ _ v =>
      rw [v.exact.root]
      exact
        ⟨root_lt_of_down hinv.down (State.cellAt_mem v.cellAt) v.mem,
          (hinv.cells _ (State.cellAt_mem v.cellAt)).2 _ v.mem⟩
  exact
    Ghost.Inv.push
      ⟨hinv, fun _ hx _ =>
        List.mem_append_left _ ((List.mem_append.mp hx).resolve_right (by grind)),
        pointsBelow_of_held fun x hx => (lies x hx).1, h.apart, fun x hx => (lies x hx).2, h.shape,
        h.scope, fun x hx => (h.news x hx).choose_spec.1.covered, fun x hx =>
        (h.news x hx).choose_spec.1.pairs⟩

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
    grind [List.getElem?_eq_some_iff.mp hv, rootPath, level]
  | .field base _, _, h => rootPath_lt (p := base) (placeTy_field h).choose_spec.choose_spec.1
  | .index base _, _, h => by
    rcases placeTy_index h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> exact rootPath_lt (p := base) hb
  | .deref base, _, h => rootPath_lt (p := base) (placeTy_deref h).choose_spec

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
    ∀ x ∈ borrowTargets g.borrowCtx g.loans ex p, x.root ≤ g.ctx.vars.length := fun x hx =>
  (List.mem_cons.mp (by simpa only [borrowTargets, rootPath_borrowCtx] using hx)).elim
    (by grind [rootPath_lt hpt]) fun hx =>
    Nat.le_trans (heldBy_le (fun l hl => (hscope l hl).2) hx) (Nat.le_of_lt (rootPath_lt hpt))

/-- What the checker gives at a borrow of a place, exclusive when `ex` is set, with the
variables `L` live at it besides those live after it. This is proof-only evidence. -/
private structure BorrowAccess (g : Ghost) (L : List Nat) (ex : Bool) (p : Place)
    (targets : List Target) : Prop where
  /-- the place's variables are live -/
  live : ∀ x ∈ placeLevels g.ctx p, x ∈ L
  /-- the checker's access to the place succeeds -/
  access : access g.borrowCtx g.loans (g.liveAfter ++ L) ex p = .ok ()
  /-- `borrowTargets` for `p` is a subset of `targets` -/
  targetsSub : ∀ t ∈ borrowTargets g.borrowCtx g.loans ex p, t ∈ targets

/-- Ghost state, extra live levels, runtime state, exclusiveness, borrowed place, span, and
target list for constructing a `NewRefOk`. This is data. -/
private structure BorrowSite where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- additional live variable levels at the borrow -/
  extra : List Nat
  /-- runtime evaluation state -/
  state : State
  /-- whether the borrow is exclusive -/
  ex : Bool
  /-- borrowed place -/
  place : Place
  /-- runtime span of the created reference -/
  span : Span
  /-- target list recorded for the borrow -/
  targets : List Target

/-- A borrow of a place the checker accepts makes a new reference that `NewRefOk` holds of,
given the invariant and where it lies. -/
private theorem newRefOk_of_borrow {b : BorrowSite}
    (hinv : b.ghost.Inv (b.ghost.liveAfter ++ b.extra) b.state)
    (ba : BorrowAccess b.ghost b.extra b.ex b.place b.targets)
    (hmade :
      Made b.ghost b.state
        ⟨(rootPath b.ghost.ctx b.place).1, (rootPath b.ghost.ctx b.place).2, b.span, b.ex⟩) :
    NewRefOk b.ghost b.state
      ⟨(rootPath b.ghost.ctx b.place).1, (rootPath b.ghost.ctx b.place).2, b.span, b.ex⟩
      b.targets := by
  have hrp := rootPath_borrowCtx b.ghost b.place
  refine
    ⟨hinv.mono fun _ hx =>
        List.mem_append.mpr
          ((List.mem_append.mp hx).imp_right fun hx => by
            simpa [List.mem_singleton.mp hx] using ba.live _ (rootPath_mem_placeLevels _ b.place)),
      hmade, fun l hl hm hne hr hov => by
      simpa [hrp, List.mem_append_left b.extra hm, hne, hr, hov] using access_ok ba.access l hl,
      ba.targetsSub _ (by simp [borrowTargets, hrp]), fun l hl hh =>
      ba.targetsSub _
        (by
          simpa [borrowTargets, hrp, (hh : l.holder = (rootPath b.ghost.ctx b.place).1)] using
            Or.inr (mem_heldBy hl))⟩

/-- Passing `Check.expectWritable` proves `Check.placeWritable` returns `true`. -/
private theorem expectWritable_ok {c : Check.Ctx} {p : Place} {what : String}
    (h : Check.expectWritable c p what = .ok ()) : Check.placeWritable c p = .ok true := by
  obtain ⟨b, hb, h⟩ := bind_eq_ok (by simpa only [Check.expectWritable] using h)
  cases b <;> simp_all [throw_ne_ok]

/-- Passing a conditional writability guard yields writability when exclusive and continuation
success. -/
private theorem expectWritableIf_ok {α : Type} {c : Check.Ctx} {ex : Bool} {p : Place}
    {what : String} :
    ∀ {k : Unit → Except String α} {r : α},
      (if ex then Check.expectWritable c p what >>= k else k ()) = .ok r →
        (ex = true → Check.placeWritable c p = .ok true) ∧ k () = .ok r := by
  intro k r h
  cases ex
  · exact ⟨by simp, h⟩
  · obtain ⟨⟨⟩, hw, hk⟩ := bind_eq_ok h
    exact ⟨fun _ => expectWritable_ok hw, hk⟩

/-- A `throw` bound to any continuation is never equal to `.ok`. -/
private theorem throw_bind_ne {α : Type} {m : String} {k : Unit → Except String α} {r : α} :
    (throw m >>= k) ≠ .ok r := fun h => throw_ne_ok (bind_eq_ok h).choose_spec.1

/-- Borrowed place, result type, exclusiveness, result value, and span for a single-reference
borrow, slice, or pair-field read. This is data. -/
private structure SingleBorrow where
  /-- borrowed source place -/
  place : Place
  /-- static type of the produced reference or slice -/
  ty : Ty
  /-- whether the produced reference or slice is exclusive -/
  ex : Bool
  /-- runtime value produced -/
  val : Val
  /-- runtime span held by `val` -/
  span : Span

/-- Proof-only evidence that a single-reference borrow, slice, or pair-field read outcome
satisfies every condition needed for `Ghost.post`. -/
private structure SingleBorrowOk (g : Ghost) (e : Exp) (st : State) (b : SingleBorrow) : Prop where
  /-- the term type-checks to `some b.ty` -/
  typed : Check.typeOf g.ctx e = .ok (some b.ty)
  /-- the term borrow-checks to `borrowTargets` for `b.place` -/
  borrowed :
    borrowExp g.borrowCtx g.loans g.liveAfter e =
      .ok (borrowTargets g.borrowCtx g.loans b.ex b.place)
  /-- `b.place` is well-typed in `g.ctx` -/
  placeTyped : ∃ pt, Check.placeTy g.ctx b.place = .ok pt
  /-- the checker accepted accessing `b.place` -/
  access :
    BorrowAccess g (usedLevels g.ctx e) b.ex b.place
      (borrowTargets g.borrowCtx g.loans b.ex b.place)
  /-- the new reference lies at `b.span` as `Made` describes -/
  made : Made g st ⟨(rootPath g.ctx b.place).1, (rootPath g.ctx b.place).2, b.span, b.ex⟩
  /-- `b.val` holds only `b.span` -/
  heldSingle : held b.val = [⟨[], b.span⟩]
  /-- `b.val` has the shape of `b.ty` -/
  shape : shapeOk b.ty b.val = true
  /-- the root slot exclusiveness of `b.ty` matches `b.ex` -/
  excl : slotExclusive b.ty [] = b.ex

/-- Any single-reference borrow satisfying `SingleBorrowOk` satisfies `Ghost.post`. -/
private theorem single_post {g : Ghost} {e : Exp} {st : State} {b : SingleBorrow}
    (hgood : Good g e st) (ok : SingleBorrowOk g e st b) :
    g.post e ⟨.normal b.val, st.tick⟩ = true := by
  obtain ⟨_, hpt⟩ := ok.placeTyped
  have hnr :=
    newRefOk_of_borrow (b :=
      ⟨g, usedLevels g.ctx e, st, b.ex, b.place, b.span,
        borrowTargets g.borrowCtx g.loans b.ex b.place⟩)
      hgood.inv ok.access ok.made
  exact
    post_normal.mpr
      ⟨b.ty, _, ok.typed, ok.borrowed,
        .ofCells
          (NewValue.push (p := ⟨b.ty, .local, _, b.val⟩)
            ⟨fun x hx => by
              rw [ok.heldSingle, List.mem_singleton] at hx
              subst hx
              exact
                ⟨_, ⟨hnr, rfl, by simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, ok.excl]⟩,
                  rootPath_lt hpt⟩,
              by simp [ok.heldSingle, heldApart], ok.shape, borrowTargets_scope hgood.inv.scope hpt⟩
            hgood.inv)
          rfl⟩

/-- A borrow keeps the invariant. -/
public theorem borrow_keeps (ctx : Ctx) (ex : Bool) (p : Place) : Keeps ctx (.borrow ex p) := by
  refine keeps_one (fun _ _ => rfl) fun g st out _ hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok (by simpa only [Check.typeOf] using ht)
  obtain ⟨hw, ht'⟩ := expectWritableIf_ok ht'
  obtain ⟨hfree, rfl⟩ : Lower.Ty.holdsRef tp = false ∧ t = some (.ref ex tp) := by
    split at ht'
    · exact absurd ht' throw_bind_ne
    · exact ⟨by simpa using ‹¬Lower.Ty.holdsRef tp = true›, pure_eq_ok ht'⟩
  obtain ⟨⟨⟩, hacc, hb'⟩ :=
    bind_eq_ok (by simpa only [borrowExp, Ghost.usedLevels_borrowCtx] using hb)
  cases pure_eq_ok hb'
  obtain ⟨R, hres, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [Exp.eval] using hout)
  let s : InvState := ⟨g, _, st, ctx.width, hgood.inv⟩
  exact
    single_post (b := ⟨p, .ref ex tp, ex, .ref R, ⟨R, none⟩⟩) hgood
      { typed := ht
        borrowed := hb
        placeTyped := ⟨tp, hpt⟩
        access := ⟨fun _ h => h, accessPlace_access hacc, fun _ h => h⟩
        made := (resolve_made s ex none ⟨⟨tp, hpt, hfree⟩, hres, hw⟩).1
        heldSingle := rfl
        shape := by simp [shapeOk, hfree]
        excl := rfl }

/-- A sub-range `[start + l, start + h)` with `l ≤ h ≤ len` lies within `[start, start + len)`. -/
private theorem within_subslice {arr : Path} {start len l h : Nat} (hlh : l ≤ h) (hh : h ≤ len) :
    Within ⟨arr, some (start + l, h - l)⟩ ⟨arr, some (start, len)⟩ :=
  .whole rfl rfl (.inr ⟨start, len, start + l, h - l, rfl, rfl, by omega, by omega⟩)

/-- A slice keeps the invariant: a slice of an array is a new reference to the array's place,
and a slice of a slice lies inside the slice it is taken from. -/
public theorem slice_keeps (ctx : Ctx) (ex : Bool) (p : Place) (lo hi : Atom) :
    Keeps ctx (.slice ex p lo hi) := by
  refine keeps_one (fun _ _ => rfl) fun g st out _ hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tp, hpt, ht'⟩ :=
    bind_eq_ok (bind_unit_ok (bind_unit_ok (by simpa only [Check.typeOf] using ht)))
  obtain ⟨⟨⟩, hacc, hb'⟩ :=
    bind_eq_ok (by simpa only [borrowExp, Ghost.usedLevels_borrowCtx] using hb)
  have hb' := bind_unit_ok (bind_unit_ok hb')
  obtain rfl := pure_eq_ok hb'
  let s : InvState := ⟨g, _, st, ctx.width, hgood.inv⟩
  have hmk :
    ∀ {elem : Ty} {arr : Path} {st0 len0 : Nat},
      t = some (.slice ex elem) →
        Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, ⟨arr, some (st0, len0)⟩, ex⟩ →
        shapeOk (.slice ex elem) (.slice arr st0 len0) = true →
        g.post (.slice ex p lo hi) ⟨.normal (.slice arr st0 len0), st.tick⟩ = true :=
    fun {elem} {arr} {st0} {len0} htEq hmade hsh =>
    single_post (b := ⟨p, .slice ex elem, ex, .slice arr st0 len0, ⟨arr, some (st0, len0)⟩⟩) hgood
      { typed := ht.trans (congrArg Except.ok htEq)
        borrowed := hb
        placeTyped := ⟨tp, hpt⟩
        access := ⟨fun _ hx => by simp [usedLevels, hx], accessPlace_access hacc, fun _ h => h⟩
        made := hmade
        heldSingle := rfl
        shape := hsh
        excl := rfl }
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i path l h hres _ _
  split at ht'
  · have hfree := (place_ref_cases hgood.inv hpt).1.arr
    obtain ⟨hw, ht'⟩ := expectWritableIf_ok ht'
    split at hout <;> try contradiction
    · split at hout <;> cases hout
      exact
        hmk (pure_eq_ok ht') (resolve_made s ex (some (l, h - l)) ⟨⟨_, hpt, hfree⟩, hres, hw⟩).1
          (by simpa [shapeOk, Lower.Ty.holdsRef] using hfree)
    · exact
        absurd (refFree_of_shapeOk hfree ((resolve_placeAt s hpt hres).shape _ ‹_›))
          (by simp [refFree, pointsBelow])
  · rename_i ex' elem
    obtain ⟨hex', htEq⟩ : (ex = true → ex' = true) ∧ t = some (.slice ex elem) := by
      split at ht'
      · exact absurd ht' throw_bind_ne
      · exact ⟨fun h => by simp_all, pure_eq_ok ht'⟩
    split at hout <;> try contradiction
    · exact absurd ((resolve_placeAt s hpt hres).shape _ ‹_›) (by simp [shapeOk])
    · rename_i array start len hsl
      split at hout <;> cases hout
      obtain ⟨cell, sel, hrs⟩ := ref_slot (s := s) ⟨hpt, hres, ⟨_, hsl, rfl⟩⟩
      exact
        hmk htEq
          (hrs.1.copy (span := ⟨array, some (start + l, h - l)⟩)
            ⟨rfl, fun _ => touches_within (within_subslice (by omega) (by omega)), fun hexx => by
              simp [hrs.2, slotExclusive, hex' hexx]⟩)
          (by simp [shapeOk, (place_ref_cases hgood.inv hpt).1.slice])
  · exact absurd ht' throw_ne_ok

/-- A double borrow keeps the invariant: each of its two references is a new reference, and the
two do not touch. -/
public theorem borrow2_keeps (ctx : Ctx) (p q : Place) : Keeps ctx (.borrow2 p q) := by
  refine keeps_one (fun _ _ => rfl) fun g st out _ hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok (by simpa only [Check.typeOf] using ht)
  obtain ⟨tq, hqt, ht'⟩ := bind_eq_ok ht'
  obtain ⟨⟨⟩, hwp, ht'⟩ := bind_eq_ok ht'
  obtain ⟨⟨⟩, hwq, ht'⟩ := bind_eq_ok ht'
  obtain rfl : t = some (.pair (.ref true tp) (.ref true tq)) := by
    split at ht'
    · exact absurd ht' throw_bind_ne
    · exact pure_eq_ok ht'
  have hb' := hb
  simp only [borrowExp, placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl, hpt, hqt,
    Ghost.usedLevels_borrowCtx, bind, Except.bind] at hb'
  split at hb' <;> try exact absurd hb' throw_ne_ok
  have hrefs : Lower.Ty.holdsRef tp = false ∧ Lower.Ty.holdsRef tq = false := by simp_all
  obtain ⟨⟨⟩, haccp, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, haccq, hb'⟩ := bind_eq_ok hb'
  obtain rfl := pure_eq_ok hb'
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i pp qq hrp hrq
  split at hout <;> cases hout
  rename_i hdis
  let s : InvState := ⟨g, _, st, ctx.width, hgood.inv⟩
  let tgs := borrowTargets g.borrowCtx g.loans true p ++ borrowTargets g.borrowCtx g.loans true q
  let p0 : Pushed := ⟨.pair (.ref true tp) (.ref true tq), .local, tgs, .agg [.ref pp, .ref qq]⟩
  have hmkP :=
    newRefOk_of_borrow (b := ⟨g, usedLevels g.ctx (.borrow2 p q), st, true, p, ⟨pp, none⟩, tgs⟩)
      hgood.inv
      ⟨fun _ hx => by simp [usedLevels, hx], accessPlace_access haccp, fun _ =>
        List.mem_append_left _⟩
      (resolve_made s true none ⟨⟨tp, hpt, hrefs.1⟩, hrp, fun _ => expectWritable_ok hwp⟩).1
  have hmkQ :=
    newRefOk_of_borrow (b := ⟨g, usedLevels g.ctx (.borrow2 p q), st, true, q, ⟨qq, none⟩, tgs⟩)
      hgood.inv
      ⟨fun _ hx => by simp [usedLevels, hx], accessPlace_access haccq, fun _ =>
        List.mem_append_right _⟩
      (resolve_made s true none ⟨⟨tq, hqt, hrefs.2⟩, hrq, fun _ => expectWritable_ok hwq⟩).1
  have hexTop := Ghost.varTy_pushed_top g p0
  refine
    post_normal.mpr
      ⟨_, tgs, ht, hb,
        .ofCells
          (NewValue.push (p := p0)
            ⟨fun x hx => ?_, by grind [Path.disjoint, held, heldElems, heldApart, Span.touches], by
              simp [p0, shapeOk, refPair, hrefs.1, hrefs.2], fun _ hx =>
              (List.mem_append.mp hx).elim (borrowTargets_scope hgood.inv.scope hpt _)
                (borrowTargets_scope hgood.inv.scope hqt _)⟩
            hgood.inv)
          rfl⟩
  simp [p0, held, heldElems] at hx
  rcases hx with rfl | rfl
  · exact
      ⟨_, ⟨hmkP, rfl, by simp [Ghost.exclusiveAt, hexTop, p0, slotExclusive, fieldExclusive]⟩,
        rootPath_lt hpt⟩
  · exact
      ⟨_, ⟨hmkQ, rfl, by simp [Ghost.exclusiveAt, hexTop, p0, slotExclusive, fieldExclusive]⟩,
        rootPath_lt hqt⟩

/-! ## Reads -/

/-- Proof-only evidence that evaluating `.read (.var idx)` from a good visit yields `v`. -/
private structure ReadVarEval (ctx : Ctx) (g : Ghost) (st : State) (idx : Nat) (v : Val) :
    Prop where
  /-- the read starts at a good visit -/
  good : Good g (.read (.var idx)) st
  /-- variable `idx` is in scope -/
  inScope : idx < g.ctx.vars.length
  /-- resolving and reading variable `idx` yields `v` -/
  eval : ∃ path, (Place.var idx).resolve ctx.width st = some path ∧ st.get path = some v

/-- Reading a variable place reduces to `var_keeps` because `.read (.var idx)` and `.atom (.var idx)`
have identical checks and evaluation. -/
private theorem read_var_post {ctx : Ctx} {g : Ghost} {st : State} {idx : Nat} {v : Val}
    (hev : ReadVarEval ctx g st idx v) : g.post (.read (.var idx)) ⟨.normal v, st.tick⟩ = true := by
  obtain ⟨path, hres, hget⟩ := hev.eval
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
            ⟨by simpa [usedLevels, placeLevels, atomLevels] using hev.good.inv, by
              simpa [htyA] using hev.good.typed, by simpa [hbA] using hev.good.borrowed⟩)).2
      _ ?_
  let hs : InvState := ⟨g, _, st, ctx.width, hev.good.inv⟩
  rw [resolve_var hs hev.inScope hres, State.get_eq] at hget
  rw [cellAt_var hev.good.inv.len hev.inScope] at hget
  cases hc : st.cells[idx]? <;> simp_all [Exp.eval, Atom.eval, Val.get, Outcome.value]

/-- A read of a place keeps the invariant: a value without references holds none, a read of a
variable is a copy of it, and a read of a field of a pair is a new reference that copies the
pair's reference there. -/
public theorem read_keeps (ctx : Ctx) (p : Place) : Keeps ctx (.read p) := by
  refine keeps_one (fun _ _ => rfl) fun g st out _ hgood hout => ?_
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ty, rd⟩ := readChecked_ok hb
  have hpt : Check.placeTy g.ctx p = .ok ty := by
    simpa [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl] using rd.placeTy
  have htyR : Check.typeOf g.ctx (.read p) = .ok (some ty) := by
    simp [Check.typeOf, hpt, bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i path hres
  obtain ⟨v, hget, rfl⟩ := Option.map_eq_some_iff.mp hout
  let s : InvState := ⟨g, _, st, ctx.width, hgood.inv⟩
  have hplace := resolve_placeAt s hpt hres
  cases hr : Lower.Ty.holdsRef ty
  · obtain rfl : targets = [] := by simpa [hr] using rd.targets
    exact
      RefFreePost.post
        ⟨hgood.inv.tick, fun _ => List.mem_append_left _, ⟨ty, htyR, hr⟩, hb,
          refFree_of_shapeOk hr (hplace.shape v hget)⟩
  rcases (place_ref_cases hgood.inv hpt).2 hr with ⟨idx, rfl⟩ | ⟨pf, hpf⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hpt
    exact read_var_post ⟨hgood, (List.getElem?_eq_some_iff.mp hvar).1, ⟨path, hres, hget⟩⟩
  · obtain ⟨tyT, rfl⟩ : ∃ tyT, ty = .ref true tyT := by
      rcases hpf.selected with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨hyFree, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
    obtain ⟨cell, sel, hrs⟩ := ref_slot (s := s) ⟨hpt, hres, ⟨_, hget, rfl⟩⟩
    obtain rfl : targets = borrowTargets g.borrowCtx g.loans true p := by
      simpa [Lower.Ty.holdsRef, holdsExclusive, borrowTargets] using rd.targets
    exact
      single_post (b := ⟨p, .ref true tyT, true, .ref target, ⟨target, none⟩⟩) hgood
        { typed := htyR
          borrowed := hb
          placeTyped := ⟨_, hpt⟩
          access :=
            ⟨fun _ hx => by simpa [usedLevels] using hx, by
              simpa [Ghost.usedLevels_borrowCtx, holdsExclusive] using rd.access, fun _ h => h⟩
          made := hrs.1.copy ⟨rfl, fun _ h => h, by simp [hrs.2, slotExclusive]⟩
          heldSingle := rfl
          shape := by simp [shapeOk, hyFree]
          excl := rfl }

end Millipede.Borrow.NoAlias
