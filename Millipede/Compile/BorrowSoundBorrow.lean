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
private theorem MadeAbove.snoc {g : Ghost} {st : State} {n : NewRef} (h : MadeAbove g st n) :
    ∀ {step : Step} {sel : Nat} (run : Option (Nat × Nat)),
      stepMay step sel = true →
        MadeAbove g st
          ⟨n.root, n.steps ++ [step], ⟨⟨n.span.path.root, n.span.path.sel ++ [sel]⟩, run⟩,
            n.exclusive⟩ :=
  fun run hs =>
  ⟨match h.1 with
    | .own o => .own ⟨o.root, o.exact.snoc hs, o.cellFree⟩
    | .via cell x v =>
      let hsnoc := v.exact.snoc (h.2 cell x v.cellAt v.mem) hs
      .via cell x
        ⟨v.cellAt, v.mem, hsnoc,
          within_of_exactVia hsnoc (by simpa using Nat.lt_succ_of_lt (h.2 cell x v.cellAt v.mem))
            run,
          v.excl⟩,
    fun c x hc hx => by simpa using Nat.lt_succ_of_lt (h.2 c x hc hx)⟩

/-- A slot of the cell of the root variable `rp.1` that holds the reference or slice `x` and no
reference below it, and that the steps `rp.2` select. This is proof-only evidence. -/
private structure Slot (g : Ghost) (st : State) (rp : Nat × List Step) (cell : Val) (x : Held) :
    Prop where
  /-- the root variable's cell -/
  cellAt : st.cellAt (g.base + rp.1) = some cell
  /-- the cell holds `x` -/
  mem : x ∈ held cell
  /-- the cell holds no reference below `x`'s slot -/
  above : ∀ y ∈ held cell, y.sel.length ≤ x.sel.length
  /-- the steps select the slot -/
  steps : rp.2 = x.sel.map .field

/-- A new reference one step past a slot that holds a reference or slice lies through it, and
the references of the slot's cell lie above its steps. -/
private theorem Slot.made {g : Ghost} {st : State} {rp : Nat × List Step} {cell : Val} {x : Held}
    (h : Slot g st rp cell x) :
    ∀ {step : Step} {path : Path} {ex : Bool} {run : Option (Nat × Nat)},
      TailExact x path [step] →
        (path.root = x.span.path.root ∧ x.span.path.sel <+: path.sel) →
        (ex = true → g.exclusiveAt rp.1 x = true) →
        MadeAbove g st ⟨rp.1, rp.2 ++ [step], ⟨path, run⟩, ex⟩ :=
  fun htail ⟨hroot, hbelow⟩ hexcl =>
  have hexact : ExactVia x (rp.2 ++ [_]) _ :=
    ⟨hroot, hbelow, ⟨[_], by simpa [h.steps] using afterSlot_map [_] x.sel, htail⟩⟩
  ⟨.via cell x ⟨h.cellAt, h.mem, hexact, within_of_exactVia hexact (by simp [h.steps]) _, hexcl⟩,
    fun _ y hc hy => by
    cases h.cellAt.symm.trans hc
    grind [h.above y hy, h.steps]⟩

/-- A new reference that copies the reference or slice of a slot, or lies inside it, lies
through it. -/
private theorem Slot.copy {g : Ghost} {st : State} {rp : Nat × List Step} {cell : Val} {x : Held}
    (h : Slot g st rp cell x) :
    ∀ {span : Span} {ex : Bool},
      (span.path = x.span.path ∧ ∀ a : Span, a.touches span = true → a.touches x.span = true) →
        (ex = true → g.exclusiveAt rp.1 x = true) → Made g st ⟨rp.1, rp.2, span, ex⟩ :=
  fun ⟨hpath, hwithin⟩ hexcl =>
  .via cell x
    ⟨h.cellAt, h.mem,
      ⟨by rw [hpath], by simp [hpath],
        ⟨[], by simpa [h.steps] using afterSlot_map [] x.sel, .copy⟩⟩,
      hwithin, hexcl⟩

/-- Resolving a field projection yields the base path extended with the field index. -/
private theorem resolve_field {width : Width} {st : State} {base : Place} {k : Nat} {R : Path}
    (h : (Place.field base k).resolve width st = some R) :
    ∃ bp, base.resolve width st = some bp ∧ R = ⟨bp.root, bp.sel ++ [k]⟩ := by
  simp only [Place.resolve] at h
  split at h <;> cases h
  exact ⟨_, by assumption, rfl⟩

/-- A place whose value is a reference or slice is a slot of its root variable's cell, as only
a variable or a field of a pair of references holds one, exclusive as the place's type is. -/
private theorem ref_slot {g : Ghost} {live : List Nat} {st : State} {width : Width}
    (hinv : g.Inv live st) :
    ∀ {p : Place} {ty : Ty} {path : Path} {span : Span},
      Check.placeTy g.ctx p = .ok ty →
        p.resolve width st = some path →
        (∃ v, st.get path = some v ∧ held v = [⟨[], span⟩]) →
        ∃ cell sel,
          Slot g st (rootPath g.ctx p) cell ⟨sel, span⟩ ∧
            g.exclusiveAt (rootPath g.ctx p).1 ⟨sel, span⟩ = slotExclusive ty [] := by
  intro p ty path span hpt hres ⟨v, hget, hv⟩
  cases hr : Lower.Ty.holdsRef ty
  · exact
      absurd
        (held_of_refFree _ (refFree_of_shapeOk hr ((resolve_placeAt hinv hpt hres).shape v hget)))
        (by simp [hv])
  rcases (place_ref_cases hinv hpt).2 hr with ⟨idx, rfl⟩ | ⟨pf, hpf⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hpt
    obtain ⟨cell, hcell, -⟩ := hinv.varCell hvar
    rw [resolve_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1 hres, State.get_eq] at hget
    simp only [hcell, Option.bind_some, Val.get, Option.some.injEq] at hget
    subst hget
    exact
      ⟨cell, [], ⟨hcell, by simp [hv], by simp [hv], rfl⟩, by
        simp [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar]⟩
  · rw [hpf.isField] at hres ⊢
    obtain ⟨cell, hcell, hshape⟩ := hinv.varCell hpf.varAt
    rw [hpf.pairTy] at hshape
    obtain ⟨p0, q0, rfl⟩ := (shapeOk_pair hshape).2.2
    obtain ⟨bp', hbp', rfl⟩ := resolve_field hres
    rw [resolve_var hinv.len (List.getElem?_eq_some_iff.mp hpf.varAt).1 hbp', State.get_eq,
      hcell] at hget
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

/-- A dereference place lies one step past its slot for `resolve_made`. -/
private theorem resolve_made_deref {g : Ghost} {live : List Nat} {st : State} {width : Width}
    (hinv : g.Inv live st) :
    ∀ {ex : Bool} {run : Option (Nat × Nat)} {base : Place} {t : Ty} {R : Path},
      Check.placeTy g.ctx (.deref base) = .ok t →
        (Place.deref base).resolve width st = some R →
        (ex = true → Check.placeWritable g.ctx (.deref base) = .ok true) →
        MadeAbove g st
          ⟨(rootPath g.ctx (.deref base)).1, (rootPath g.ctx (.deref base)).2, ⟨R, run⟩, ex⟩ := by
  intro ex run base t R ht hres hw
  obtain ⟨exb, htb⟩ := placeTy_deref ht
  rcases hbp : base.resolve width st with _ | bp <;> simp only [Place.resolve, hbp] at hres
  · cases hres
  split at hres <;> cases hres
  obtain ⟨cell, sel, hrs⟩ := ref_slot hinv htb hbp ⟨_, ‹_›, rfl⟩
  exact
    hrs.1.made (.deref rfl ⟨by simp [stepsMatch], by simp⟩) ⟨rfl, List.prefix_refl _⟩ fun he => by
      simpa [hrs.2, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
        Except.pure] using hw he

/-- Where the path a place resolves to lies: `Made`, for every run, and the references of the
place's root variable lie above the place's steps. -/
private theorem resolve_made {g : Ghost} {live : List Nat} {st : State} {width : Width} {ex : Bool}
    (hinv : g.Inv live st) :
    ∀ {run : Option (Nat × Nat)} {p : Place} {t : Ty} {R : Path},
      (Check.placeTy g.ctx p = .ok t ∧ Lower.Ty.holdsRef t = false) →
        p.resolve width st = some R →
        (ex = true → Check.placeWritable g.ctx p = .ok true) →
        MadeAbove g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, ⟨R, run⟩, ex⟩
  | _, .var _, _, _, ⟨ht, hfree⟩, hres, _ => by
    obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp ht
    obtain ⟨cell, hcell, hshape⟩ := hinv.varCell hvar
    rw [resolve_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1 hres]
    have hc := refFree_of_shapeOk hfree hshape
    exact
      ⟨.own ⟨rfl, ⟨rfl, rfl⟩, by simp [rootPath, hcell, hc]⟩, fun _ _ h hx => by
        simp_all [rootPath, held_of_refFree]⟩
  | run, .field base k, _, _, ⟨ht, hfree⟩, hres, hw => by
    obtain ⟨fs, l, hfld⟩ := placeTy_field ht
    obtain ⟨bp, hbp, rfl⟩ := resolve_field hres
    have hbfree : Lower.Ty.holdsRef (.struct fs l) = false :=
      (place_ref_cases hinv hfld.1).1.struct.resolve_left fun ⟨a, b, rpt⟩ => by
        obtain ⟨rfl, rfl⟩ := refPair_eq rpt.isPair
        rcases pair_get hfld.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Lower.Ty.holdsRef] at hfree
    exact (resolve_made hinv (run := run) ⟨hfld.1, hbfree⟩ hbp hw).snoc run (by simp [stepMay])
  | run, .index base a, _, _, ⟨ht, _⟩, hres, hw => by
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
          (resolve_made hinv (run := run) ⟨htb, hbfree⟩ hbp fun he => by
                simpa [Check.placeWritable, htb, bind, Except.bind] using hw he).snoc
            run (hmay 0).2
      · exact
          absurd (refFree_of_shapeOk hbfree ((resolve_placeAt hinv htb hbp).shape _ ‹_›))
            (by simp [pointsBelow])
    · split at hres <;> try contradiction
      · exact absurd ((resolve_placeAt hinv htb hbp).shape _ ‹_›) (by simp [shapeOk])
      · rename_i array start len hsl
        split at hres <;> cases hres
        obtain ⟨cell, sel, hrs⟩ := ref_slot hinv htb hbp ⟨_, hsl, rfl⟩
        exact
          hrs.1.made (.index (sel := []) rfl ‹_› (by simp) (hmay start).1 ⟨rfl, rfl⟩)
            ⟨rfl, List.prefix_append _ _⟩ fun he => by
            simpa [hrs.2, slotExclusive, Check.placeWritable, htb, bind, Except.bind, pure,
              Except.pure] using hw he
  | _, .deref _, _, _, ⟨ht, _⟩, hres, hw => resolve_made_deref hinv ht hres hw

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

/-- Proof-only evidence that a new reference `n` pushed in `p` matches held slot `xn`. -/
private structure NewRefPush (g : Ghost) (st : State) (n : NewRef) (p : Pushed) (xn : Held) :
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
  rw [Ghost.covered_iff]
  cases h.refOk.made with
  | own o =>
    exact
      .inr
        ⟨⟨g.ctx.vars.length, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.refOk.own],
          rfl, by simp [Ghost.pushed, Ghost.pushVar, h.sameSpan, o.root], by
          simpa [h.sameSpan] using o.exact.1, by grind [h.sameExcl]⟩
  | via cell x v =>
    obtain ⟨t, ht⟩ := v.exact.below
    exact
      (Ghost.covered_iff.mp
            (h.refOk.inv.covered _
              (mem_heldAt (lt_of_cellAt h.refOk.inv.len v.cellAt) ⟨cell, v.cellAt, v.mem⟩))).imp
        (by grind [Ghost.pushed, Ghost.pushVar, h.sameSpan, v.exact.root]) fun ⟨l, hl, cover⟩ =>
        ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.refOk.inherits l hl cover.holder],
          rfl, by grind [Ghost.pushed, Ghost.pushVar, h.sameSpan, v.exact.root, cover.root], by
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
private theorem pairs_own {g : Ghost} {st : State} {n : NewRef} (own : OwnRef g st n) :
    ∀ {targets : List Target} {b : Nat × Held},
      NewRefOk g st n targets → ConflictingHeld g st n b → False := by
  intro targets ⟨h', y⟩ refOk conf
  obtain ⟨hroot, hcomp⟩ := touches_comparable conf.touches
  obtain ⟨l, hl, cover⟩ :=
    (Ghost.covered_iff.mp (refOk.inv.covered _ conf.mem)).resolve_left (by grind [own.root])
  have hne : h' ≠ n.root := fun he => by
    obtain ⟨_, -, hb⟩ := by simpa [he, Ghost.heldAt] using conf.mem
    have hcell := own.cellFree
    split at hb <;> simp_all [held_of_refFree]
  have hacc :=
    refOk.access l hl (by grind [cover.holder, conf.live]) (by grind [cover.holder])
      (by grind [cover.root, own.root]) (overlap_exact cover.steps own.exact hcomp.symm)
  grind [cover.exclusive, conf.someExcl]

/-- Conflict case of `NewRefPush.pairs` when the new reference lies through an existing reference
held by the root variable. -/
private theorem pairs_via {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {xn : Held}
    (h : NewRefPush g st n p xn) :
    ∀ {cell : Val} {x : Held} {b : Nat × Held},
      ViaRef g st n cell x →
        ConflictingHeld g st n b →
        (g.pushed p).pairOk (g.liveAfter ++ [g.ctx.vars.length]) (g.ctx.vars.length, xn) b =
          true := by
  intro cell x ⟨h', y⟩ via conf
  have hexy := Ghost.exclusiveAt_pushed g p (mem_heldAt_lt conf.mem) y
  have hyx : y.span.touches x.span = true :=
    via.within _ (by simpa [Span.touches_comm] using conf.touches)
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true]
  by_cases hsame : h' = n.root
  · have hyEq : y = x :=
      heldApart_eq (h.refOk.inv.cells cell (State.cellAt_mem via.cellAt)).1
        (held_of_mem_heldAt (by simpa [hsame] using conf.mem) via.cellAt) via.mem hyx
    exact
      .inl
        (.inr
          ⟨⟨g.ctx.vars.length, ⟨n.root, n.steps, n.exclusive⟩⟩, by simp [Ghost.pushed, h.refOk.own],
            rfl, hsame.symm, by simpa [h.sameSpan, hyEq] using reachesVia_of_exactVia via.exact, by
            grind [h.sameExcl], by grind [via.excl, conf.someExcl]⟩)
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
          ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.refOk.inherits l hl link.holder],
            rfl, link.targetRoot, by
            simpa [h.sameSpan] using reachesVia_extend link.reaches via.exact.root via.exact.below,
            by grind [h.sameExcl, link.holderExcl, via.excl], by
            simpa [hexy] using link.targetExcl⟩)
  · have hacc :=
      h.refOk.access l hl (by grind [link.holder, conf.live]) (by grind [link.holder])
        link.targetRoot (overlap_via link.reaches via.exact hcomp.symm)
    grind [link.holderExcl, link.targetExcl, conf.someExcl, via.excl]

/-- A new reference pushed as `xn` conflicts with no live reference without a link. -/
private theorem NewRefPush.pairs {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {xn : Held}
    (h : NewRefPush g st n p xn) :
    ∀ b ∈ g.heldAt st,
      (g.pushed p).pairOk (g.liveAfter ++ [g.ctx.vars.length]) (g.ctx.vars.length, xn) b := by
  rintro ⟨h', y⟩ hb
  have hlt' := mem_heldAt_lt hb
  by_cases hm : h' ∈ g.liveAfter
  · by_cases hconf : n.span.touches y.span = true ∧ (n.exclusive || g.exclusiveAt h' y) = true
    · cases h.refOk.made with
      | own o => exact False.elim (pairs_own o h.refOk ⟨hb, hm, hconf.1, hconf.2⟩)
      | via _ _ v => exact pairs_via h v ⟨hb, hm, hconf.1, hconf.2⟩
    · simp only [Ghost.pairOk, h.sameExcl, Ghost.exclusiveAt_pushed g p hlt' y, h.sameSpan]
      cases ht : n.span.touches y.span <;> simp_all
  · simp [Ghost.pairOk, hm, Nat.ne_of_lt hlt']

/-! ## Pushing new references -/

/-- What pushing a value whose references are new references needs. This is proof-only
evidence. -/
private structure NewValue (g : Ghost) (st : State) (p : Pushed) : Prop where
  /-- each reference the value holds is a new reference rooted in scope -/
  news : ∀ x ∈ held p.v, ∃ n, NewRefPush g st n p x ∧ n.root < g.ctx.vars.length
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
    | own o => exact ⟨by grind [o.root, hinv.len], by simpa [o.root] using o.cellFree⟩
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

/-- A borrow of a place the checker accepts makes a new reference that `NewRefOk` holds of,
given the invariant and where it lies. -/
private theorem newRefOk_of_borrow {g : Ghost} {L : List Nat} {st : State} {ex : Bool} {p : Place}
    (hinv : g.Inv (g.liveAfter ++ L) st) :
    ∀ {span : Span} {targets : List Target},
      BorrowAccess g L ex p targets →
        Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, span, ex⟩ →
        NewRefOk g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, span, ex⟩ targets := by
  intro span targets ba hmade
  have hrp := rootPath_borrowCtx g p
  refine
    ⟨hinv.mono fun _ hx =>
        List.mem_append.mpr
          ((List.mem_append.mp hx).imp_right fun hx => by
            simpa [List.mem_singleton.mp hx] using ba.live _ (rootPath_mem_placeLevels _ p)),
      hmade, fun l hl hm hne hr hov => by
      simpa [hrp, List.mem_append_left L hm, hne, hr, hov] using access_ok ba.access l hl,
      ba.targetsSub _ (by simp [borrowTargets, hrp]), fun l hl hh =>
      ba.targetsSub _
        (by
          simpa [borrowTargets, hrp, (hh : l.holder = (rootPath g.ctx p).1)] using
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

/-- Proof-only evidence that a single-reference borrow, slice, or pair-field read outcome
satisfies every condition needed for `Ghost.post`. -/
private structure SingleBorrowOk (g : Ghost) (e : Exp) (st : State) (p : Place) (ty : Ty)
    (ex : Bool) (val : Val) (span : Span) : Prop where
  /-- the term type-checks to `some ty` and borrow-checks to `borrowTargets` for `p` -/
  checked :
    Check.typeOf g.ctx e = .ok (some ty) ∧
      borrowExp g.borrowCtx g.loans g.liveAfter e = .ok (borrowTargets g.borrowCtx g.loans ex p)
  /-- `p` is well-typed in `g.ctx` and the checker accepted accessing `p` -/
  access :
    (∃ pt, Check.placeTy g.ctx p = .ok pt) ∧
      BorrowAccess g (usedLevels g.ctx e) ex p (borrowTargets g.borrowCtx g.loans ex p)
  /-- the new reference lies at `span` as `Made` describes and `val` holds only `span` -/
  made : Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, span, ex⟩ ∧ held val = [⟨[], span⟩]
  /-- `val` has the shape of `ty` and its root slot exclusiveness matches `ex` -/
  shapeExcl : shapeOk ty val = true ∧ slotExclusive ty [] = ex

/-- Any single-reference borrow satisfying `SingleBorrowOk` satisfies `Ghost.post`. -/
private theorem single_post {g : Ghost} {e : Exp} {st : State} (hgood : Good g e st) :
    ∀ {p : Place} {ty : Ty} {ex : Bool} {val : Val} {span : Span},
      SingleBorrowOk g e st p ty ex val span → g.post e ⟨.normal val, st.tick⟩ = true := by
  intro p ty ex val span ok
  obtain ⟨_, hpt⟩ := ok.access.1
  have hnr := newRefOk_of_borrow hgood.inv ok.access.2 ok.made.1
  exact
    post_normal.mpr
      ⟨ty, _, ok.checked.1, ok.checked.2,
        .ofCells
          (NewValue.push (p := ⟨ty, .local, _, val⟩)
            ⟨fun x hx => by
              rw [ok.made.2, List.mem_singleton] at hx
              subst hx
              exact
                ⟨_, ⟨hnr, rfl, by simp [Ghost.exclusiveAt, Ghost.varTy_pushed_top, ok.shapeExcl.2]⟩,
                  rootPath_lt hpt⟩,
              by simp [ok.made.2, heldApart], ok.shapeExcl.1,
              borrowTargets_scope hgood.inv.scope hpt⟩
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
  exact
    single_post hgood
      ⟨⟨ht, hb⟩, ⟨⟨tp, hpt⟩, ⟨fun _ h => h, accessPlace_access hacc, fun _ h => h⟩⟩,
        ⟨(resolve_made hgood.inv ⟨hpt, hfree⟩ hres hw).1, rfl⟩, ⟨by simp [shapeOk, hfree], rfl⟩⟩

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
  have hba :
    BorrowAccess g (usedLevels g.ctx (.slice ex p lo hi)) ex p
      (borrowTargets g.borrowCtx g.loans ex p) :=
    ⟨fun _ hx => by simp [usedLevels, hx], accessPlace_access hacc, fun _ h => h⟩
  simp only [Exp.eval] at hout
  split at hout <;> try contradiction
  rename_i path l h hres _ _
  split at ht'
  · have hfree := (place_ref_cases hgood.inv hpt).1.arr
    obtain ⟨hw, ht'⟩ := expectWritableIf_ok ht'
    obtain rfl := pure_eq_ok ht'
    split at hout <;> try contradiction
    · split at hout <;> cases hout
      exact
        single_post hgood
          ⟨⟨ht, hb⟩, ⟨⟨_, hpt⟩, hba⟩,
            ⟨(resolve_made hgood.inv ⟨hpt, hfree⟩ hres hw (run := some (l, h - l))).1, rfl⟩,
            ⟨by simpa [shapeOk, Lower.Ty.holdsRef] using hfree, rfl⟩⟩
    · exact
        absurd (refFree_of_shapeOk hfree ((resolve_placeAt hgood.inv hpt hres).shape _ ‹_›))
          (by simp [refFree, pointsBelow])
  · rename_i ex' elem
    obtain ⟨hex', rfl⟩ : (ex = true → ex' = true) ∧ t = some (.slice ex elem) := by
      split at ht'
      · exact absurd ht' throw_bind_ne
      · exact ⟨fun h => by simp_all, pure_eq_ok ht'⟩
    split at hout <;> try contradiction
    · exact absurd ((resolve_placeAt hgood.inv hpt hres).shape _ ‹_›) (by simp [shapeOk])
    · rename_i array start len hsl
      split at hout <;> cases hout
      obtain ⟨cell, sel, hrs⟩ := ref_slot hgood.inv hpt hres ⟨_, hsl, rfl⟩
      exact
        single_post hgood
          ⟨⟨ht, hb⟩, ⟨⟨_, hpt⟩, hba⟩,
            ⟨hrs.1.copy (span := ⟨array, some (start + l, h - l)⟩)
                ⟨rfl, fun _ =>
                  touches_within
                    (.whole rfl rfl (.inr ⟨start, len, _, _, rfl, rfl, by omega, by omega⟩))⟩
                fun hexx => by simp [hrs.2, slotExclusive, hex' hexx],
              rfl⟩,
            ⟨by simp [shapeOk, (place_ref_cases hgood.inv hpt).1.slice], rfl⟩⟩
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
  let tgs := borrowTargets g.borrowCtx g.loans true p ++ borrowTargets g.borrowCtx g.loans true q
  let p0 : Pushed := ⟨.pair (.ref true tp) (.ref true tq), .local, tgs, .agg [.ref pp, .ref qq]⟩
  have hmkP :=
    newRefOk_of_borrow hgood.inv (targets := tgs)
      ⟨fun _ hx => by simp [usedLevels, hx], accessPlace_access haccp, fun _ =>
        List.mem_append_left _⟩
      (resolve_made (ex := true) (run := none) hgood.inv ⟨hpt, hrefs.1⟩ hrp fun _ =>
          expectWritable_ok hwp).1
  have hmkQ :=
    newRefOk_of_borrow hgood.inv (targets := tgs)
      ⟨fun _ hx => by simp [usedLevels, hx], accessPlace_access haccq, fun _ =>
        List.mem_append_right _⟩
      (resolve_made (ex := true) (run := none) hgood.inv ⟨hqt, hrefs.2⟩ hrq fun _ =>
          expectWritable_ok hwq).1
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

/-- Reading a variable place reduces to `var_keeps` because `.read (.var idx)` and `.atom (.var idx)`
have identical checks and evaluation. -/
private theorem read_var_post {ctx : Ctx} {g : Ghost} {st : State} {idx : Nat}
    (hgood : Good g (.read (.var idx)) st) :
    ∀ {path : Path} {v : Val},
      idx < g.ctx.vars.length →
        (Place.var idx).resolve ctx.width st = some path →
        st.get path = some v → g.post (.read (.var idx)) ⟨.normal v, st.tick⟩ = true := by
  intro path v hidx hres hget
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
            ⟨by simpa [usedLevels, placeLevels, atomLevels] using hgood.inv, by
              simpa [htyA] using hgood.typed, by simpa [hbA] using hgood.borrowed⟩)).2
      _ ?_
  rw [resolve_var hgood.inv.len hidx hres, State.get_eq, cellAt_var hgood.inv.len hidx] at hget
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
  have hplace := resolve_placeAt hgood.inv hpt hres
  cases hr : Lower.Ty.holdsRef ty
  · obtain rfl : targets = [] := by simpa [hr] using rd.targets
    exact
      hgood.inv.tick.postRefFree (fun _ => List.mem_append_left _) ⟨htyR, hb⟩
        ⟨refFree_of_shapeOk hr (hplace.shape v hget), hr⟩
  rcases (place_ref_cases hgood.inv hpt).2 hr with ⟨idx, rfl⟩ | ⟨pf, hpf⟩
  · obtain ⟨var, hvar, rfl⟩ := placeTy_var.mp hpt
    exact read_var_post hgood (List.getElem?_eq_some_iff.mp hvar).1 hres hget
  · obtain ⟨tyT, rfl⟩ : ∃ tyT, ty = .ref true tyT := by
      rcases hpf.selected with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨hyFree, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
    obtain ⟨cell, sel, hrs⟩ := ref_slot hgood.inv hpt hres ⟨_, hget, rfl⟩
    obtain rfl : targets = borrowTargets g.borrowCtx g.loans true p := by
      simpa [Lower.Ty.holdsRef, holdsExclusive, borrowTargets] using rd.targets
    exact
      single_post hgood
        ⟨⟨htyR, hb⟩,
          ⟨⟨_, hpt⟩,
            ⟨fun _ hx => by simpa [usedLevels] using hx, by
              simpa [Ghost.usedLevels_borrowCtx, holdsExclusive] using rd.access, fun _ h => h⟩⟩,
          ⟨hrs.1.copy ⟨rfl, fun _ h => h⟩ (by simp [hrs.2, slotExclusive]), rfl⟩,
          ⟨by simp [shapeOk, hyFree], rfl⟩⟩

end Millipede.Borrow.NoAlias
