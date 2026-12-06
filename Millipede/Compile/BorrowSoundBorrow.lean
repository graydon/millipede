module

public import Millipede.Compile.BorrowSoundSteps2
public import Millipede.Compile.BorrowSoundCall

/-!
# Borrows keep the invariant

A borrow, a double borrow and a slice push a new reference whose loans are the place's root
variable at the place's steps and the loans of that variable. `resolve_made` proves where the
new reference lies, `Made`: in the root variable's own cell, which then holds no reference, at
the path the steps give exactly, or through a reference or slice the root variable holds, at a
path the steps after its slot give exactly, inside it. `NewRefOk.covered` and `NewRefOk.pairs`
prove from it and from the checker's access to the place that the new reference is covered and
linked to every live reference it touches: a reference into the root's cell is covered by a loan
whose steps overlap the place's, and a reference that touches one reached through the root
variable touches the root's reference, to which the invariant links it. `borrow_keeps`,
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

theorem rootPath_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) :
    ∀ p, rootPath c p = rootPath c' p
  | .var idx => by simp [rootPath, level_congr h]
  | .field base _ | .index base _ | .deref base => by simp [rootPath, rootPath_congr h base]

theorem afterSlot_append :
    ∀ {sel : List Nat} {steps : List Step} {a : Step} {t more : List Step},
      afterSlot sel steps = some (a :: t) → afterSlot sel (steps ++ more) = some (a :: t ++ more)
  | [], _, _, _, _, h => by simp only [afterSlot, Option.some.injEq] at h ⊢; rw [h]
  | _ :: _, [], _, _, _, h => by simp [afterSlot] at h
  | k :: sel, .field j :: steps, a, t, more, h => by
    simp only [afterSlot] at h ⊢
    split at h
    · rename_i hkj
      simp only [List.cons_append, afterSlot, hkj, ↓reduceIte]
      exact afterSlot_append h
    · cases h
  | _ :: _, .index _ :: _, _, _, _, h | _ :: _, .deref :: _, _, _, _, h => by simp [afterSlot] at h

/-- One more step after a path reached through a reference reaches the path one selector
longer. -/
theorem ExactVia.snoc {x : Held} {steps : List Step} {p : Path} (h : ExactVia x steps p)
    (hnc : afterSlot x.sel steps ≠ some []) {s : Step} {j : Nat} (hs : stepMay s j = true) :
    ExactVia x (steps ++ [s]) ⟨p.root, p.sel ++ [j]⟩ := by
  obtain ⟨t, ht, hte⟩ := h.tail
  have hdrop : (p.sel ++ [j]).drop x.span.path.sel.length =
      p.sel.drop x.span.path.sel.length ++ [j] :=
    List.drop_append_of_le_length (List.IsPrefix.length_le h.below)
  refine ⟨h.root, h.below.trans (List.prefix_append _ _), ?_⟩
  cases hte with
  | copy => exact absurd ht hnc
  | deref hrun hexact =>
    exact ⟨_, afterSlot_append ht, .deref hrun (by rw [hdrop]; exact hexact.snoc hs)⟩
  | index hrun hlt hd hmay hexact =>
    refine ⟨_, afterSlot_append ht, .index hrun hlt (by rw [hdrop, hd]; rfl) hmay
      (hexact.snoc hs)⟩

/-- A path reached through a reference by a dereference or an index lies inside the
reference. -/
theorem within_of_exactVia {x : Held} {steps : List Step} {p : Path} (h : ExactVia x steps p)
    (hnc : afterSlot x.sel steps ≠ some []) (run : Option (Nat × Nat)) :
    Within ⟨p, run⟩ x.span := by
  obtain ⟨t, ht, hte⟩ := h.tail
  have hsel := drop_prefix h.below
  cases hte with
  | copy => exact absurd ht hnc
  | deref hrun _ =>
    cases hd : p.sel.drop x.span.path.sel.length with
    | nil => exact .whole h.root (by rw [← hsel, hd]; simp) (.inl hrun)
    | cons j u => exact .below j u h.root (by rw [← hsel, hd]) (by simp [Span.hasElem, hrun])
  | index hrun hlt hd _ _ =>
    exact .below _ _ h.root (by rw [← hsel, hd]) (by simp [Span.hasElem, hrun]; omega)

theorem placeTy_var_lt {c : Check.Ctx} {idx : Nat} {t : Ty}
    (h : Check.placeTy c (.var idx) = .ok t) : idx < c.vars.length := by
  simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at h
  cases hv : c.vars[idx]? with
  | none => simp [hv, bind, Except.bind] at h
  | some _ => exact (List.getElem?_eq_some_iff.mp hv).1

theorem Ghost.varTy_of_placeTy {g : Ghost} {idx : Nat} {t : Ty}
    (h : Check.placeTy g.ctx (.var idx) = .ok t) : g.varTy (level g.ctx idx) = some t := by
  simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at h
  cases hv : g.ctx.vars[idx]? with
  | none => simp [hv, bind, Except.bind] at h
  | some var =>
    simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    rw [Ghost.varTy_level hv, h]

theorem afterSlot_snoc_ne :
    ∀ {sel : List Nat} {steps : List Step} (s : Step), afterSlot sel steps ≠ some [] →
      afterSlot sel (steps ++ [s]) ≠ some []
  | [], steps, s, h => by simp [afterSlot] at h ⊢
  | _ :: _, [], _, h => by simp [afterSlot] at h
  | k :: sel, .field j :: steps, s, h => by
    simp only [List.cons_append, afterSlot] at h ⊢
    split at h
    · rename_i hkj; simp only [hkj, ↓reduceIte]; exact afterSlot_snoc_ne s h
    · rename_i hkj; simp [hkj]
  | _ :: _, .index _ :: _, _, _ | _ :: _, .deref :: _, _, _ => by simp [afterSlot]

/-- A place the checks accept, of a type without references, and the path it resolves to. This
is proof-only evidence. -/
structure PlaceOk (g : Ghost) (st : State) (width : Width) (p : Place) (R : Path) : Prop where
  /-- the place has a type without references -/
  ty : ∃ t, Check.placeTy g.ctx p = .ok t ∧ Lower.Ty.holdsRef t = false
  /-- the place resolves to the path -/
  resolved : p.resolve width st = some R

/-- Where the path a place resolves to lies: `Made`, for every run, and when the place's root
variable holds references the place's steps go past every slot that holds one. -/
theorem resolve_made {g : Ghost} {live : List Nat} {st : State} {width : Width} {ex : Bool}
    (hinv : g.Inv live st) (run : Option (Nat × Nat)) :
    ∀ {p : Place} {R : Path}, PlaceOk g st width p R →
      (ex = true → Check.placeWritable g.ctx p = .ok true) →
      Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, ⟨R, run⟩, ex⟩ ∧
        ∀ cell x, st.cellAt (g.base + (rootPath g.ctx p).1) = some cell → x ∈ held cell →
          afterSlot x.sel (rootPath g.ctx p).2 ≠ some []
  | .var idx, R, ⟨⟨t, ht, hfree⟩, hres⟩, _ => by
    -- a variable of a type without references holds none
    have hplace := resolve_placeAt hinv ht hres
    have hidx := placeTy_var_lt ht
    simp only [Place.resolve] at hres
    split at hres
    · rename_i hlt
      cases hres
      have hroot : st.cells.length - 1 - idx = g.base + level g.ctx idx := by
        rw [hinv.len]; unfold level; omega
      have hcell := hplace.cell hfree
      simp only [hroot] at hcell
      refine ⟨.own (by simp [rootPath, hroot]) ⟨by simp [rootPath, stepsMatch], by simp [rootPath]⟩
        (by simpa [rootPath] using hcell), fun cell x hc hx => ?_⟩
      simp only [rootPath] at hc
      have : refFree cell = true := by rw [hc] at hcell; simpa using hcell
      simp [held_of_refFree _ this] at hx
    · cases hres
  | .field base k, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    -- a field of a place of a structure without references
    have ht' := ht
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht'
    obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
    simp only [Place.resolve] at hres
    split at hres
    · rename_i bp hbp
      cases hres
      split at ht'
      · rename_i fs l
        split at ht'
        · rename_i t' hk
          have hty := (place_ref_cases hinv htb).1
          have hbfree : Lower.Ty.holdsRef (.struct fs l) = false := by
            rcases hty.struct with ⟨a, b, hpair, _, _⟩ | h
            · obtain ⟨rfl, rfl⟩ := refPair_eq hpair
              rcases pair_get hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                cases pure_eq_ok ht' <;> simp [Lower.Ty.holdsRef] at hfree
            · exact h
          obtain ⟨hm, hnc⟩ := resolve_made hinv run ⟨⟨_, htb, hbfree⟩, hbp⟩ hw
          refine ⟨?_, fun cell x hc hx => ?_⟩
          · cases hm with
            | own hroot hexact hcell =>
              exact .own (by simpa [rootPath] using hroot)
                (by simpa [rootPath] using hexact.snoc (s := .field k) (j := k) (by simp [stepMay]))
                (by simpa [rootPath] using hcell)
            | via cell x hc hx hexact _ hex =>
              have hnc' := hnc cell x hc hx
              refine .via cell x (by simpa [rootPath] using hc) hx ?_ ?_ (by simpa [rootPath] using hex)
              · simpa [rootPath] using hexact.snoc hnc' (s := .field k) (j := k) (by simp [stepMay])
              · have := within_of_exactVia (hexact.snoc hnc' (s := .field k) (j := k)
                  (by simp [stepMay])) (afterSlot_snoc_ne _ hnc') run
                simpa [rootPath] using this
          · simpa [rootPath] using afterSlot_snoc_ne (.field k) (hnc cell x
              (by simpa [rootPath] using hc) hx)
        · exact absurd ht' throw_ne_ok
      · exact absurd ht' throw_ne_ok
    · cases hres
  | .index base a, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    have ht' := ht
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht'
    have ht' := expectAtom_bind ht'
    obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
    have hplace : ∀ {path}, base.resolve width st = some path → PlaceAt st tb path :=
      fun h => resolve_placeAt hinv htb h
    simp only [Place.resolve] at hres
    split at hres
    · rename_i bp i hbp hi
      have hmay : stepMay (.index a) i = true := by
        cases a with
        | lit s j =>
          have : j = i := by
            simp only [Atom.evalScalar, Atom.eval] at hi
            by_cases hj : j < s.size width <;> simp [hj] at hi
            exact hi.2
          simp [stepMay, this]
        | _ => simp [stepMay]
      split at ht'
      · -- an element of an array without references
        rename_i elem n
        have hbfree := (place_ref_cases hinv htb).1.arr
        split at hres
        · rename_i elems helems
          split at hres
          · cases hres
            have hw' : ex = true → Check.placeWritable g.ctx base = .ok true := by
              intro he
              have := hw he
              simp only [Check.placeWritable, htb, bind, Except.bind] at this
              exact this
            obtain ⟨hm, hnc⟩ := resolve_made hinv run ⟨⟨_, htb, hbfree⟩, hbp⟩ hw'
            refine ⟨?_, fun cell x hc hx => ?_⟩
            · cases hm with
              | own hroot hexact hcell =>
                exact .own (by simpa [rootPath] using hroot)
                  (by simpa [rootPath] using hexact.snoc hmay) (by simpa [rootPath] using hcell)
              | via cell x hc hx hexact _ hex =>
                have hnc' := hnc cell x hc hx
                refine .via cell x (by simpa [rootPath] using hc) hx ?_ ?_
                  (by simpa [rootPath] using hex)
                · simpa [rootPath] using hexact.snoc hnc' hmay
                · have := within_of_exactVia (hexact.snoc hnc' hmay) (afterSlot_snoc_ne _ hnc') run
                  simpa [rootPath] using this
            · simpa [rootPath] using afterSlot_snoc_ne (.index a) (hnc cell x
                (by simpa [rootPath] using hc) hx)
          · cases hres
        · rename_i array start len hsl
          have := refFree_of_shapeOk hbfree ((hplace hbp).shape _ hsl)
          simp [refFree, pointsBelow] at this
        · cases hres
      · -- an element of a slice, which only a variable holds
        rename_i exs elem
        rcases (place_ref_cases hinv htb).2 (by simp [Lower.Ty.holdsRef]) with
          ⟨s, rfl⟩ | ⟨s, k, var, a', b', rfl, hvar, hvty⟩
        · split at hres
          · rename_i elems helems
            obtain ⟨_, _, _, _, h⟩ := shapeOk_slice ((hplace hbp).shape _ helems)
            cases h
          · rename_i array start len hsl
            split at hres
            · cases hres
              rename_i hlt
              -- the slice variable's cell
              simp only [Place.resolve] at hbp
              split at hbp
              · rename_i hsv
                cases hbp
                have hs := placeTy_var_lt htb
                have hroot : st.cells.length - 1 - s = g.base + level g.ctx s := by
                  rw [hinv.len]; unfold level; omega
                have hcell : st.cellAt (g.base + level g.ctx s) = some (.slice array start len) := by
                  rw [← hroot]; simpa [State.get_eq, Val.get] using hsl
                let x : Held := ⟨[], ⟨array, some (start, len)⟩⟩
                have hx : x ∈ held (.slice array start len) := by simp [x, held]
                have hexact : ExactVia x [.index a] ⟨array.root, array.sel ++ [start + i]⟩ :=
                  ⟨rfl, List.prefix_append _ _, ⟨_, rfl, .index (sel := []) rfl hlt (by simp [x])
                    (by cases a <;> simp_all [indexMay, stepMay]) ⟨rfl, rfl⟩⟩⟩
                refine ⟨.via _ x (by simpa [rootPath] using hcell) hx (by simpa [rootPath] using hexact)
                  (by simpa [rootPath] using within_of_exactVia hexact (by simp [x, afterSlot]) run)
                  fun he => ?_, fun cell y hc hy => ?_⟩
                · have := hw he
                  simp only [Check.placeWritable, htb, bind, Except.bind, pure, Except.pure,
                    Except.ok.injEq] at this
                  simp only [rootPath, Ghost.exclusiveAt, Ghost.varTy_of_placeTy htb]
                  simp [x, slotExclusive, this]
                · simp only [rootPath, hcell, Option.some.injEq] at hc
                  subst hc
                  simp only [held, List.mem_singleton] at hy
                  subst hy
                  simp [rootPath, afterSlot]
              · cases hbp
            · cases hres
          · cases hres
        · -- a field of a pair is a reference, not a slice
          simp only [Check.placeWritable.placeTy, Check.Ctx.var, hvar, hvty, bind,
            Except.bind, pure, Except.pure] at htb
          split at htb
          · rename_i t'' hk'
            rcases pair_get hk' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases htb
          · exact absurd htb throw_ne_ok
      · exact absurd ht' throw_ne_ok
    · cases hres
  | .deref base, R, ⟨⟨t, ht, hfree⟩, hres⟩, hw => by
    -- a dereference lands through a reference that a variable or a field of a pair holds
    have ht' := ht
    simp only [Check.placeTy, Check.placeWritable.placeTy] at ht'
    obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
    split at ht'
    · rename_i exb target
      have hwex : ex = true → exb = true := by
        intro he
        have := hw he
        simp only [Check.placeWritable, htb, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at this
        exact this
      simp only [Place.resolve] at hres
      split at hres
      · rename_i bp hbp
        split at hres
        · rename_i tp htp
          simp only [Option.some.injEq] at hres
          subst hres
          have hlen := hinv.len
          rcases (place_ref_cases hinv htb).2 (by simp [Lower.Ty.holdsRef]) with
            ⟨r, rfl⟩ | ⟨r, k, var, a, b, rfl, hvar, hvty⟩
          · -- the reference is a variable's
            have hr := placeTy_var_lt htb
            simp only [Place.resolve] at hbp
            split at hbp
            · cases hbp
              have hroot : st.cells.length - 1 - r = g.base + level g.ctx r := by
                rw [hlen]; unfold level; omega
              have hcell : st.cellAt (g.base + level g.ctx r) = some (.ref tp) := by
                rw [← hroot]; simpa [State.get_eq, Val.get] using htp
              let x : Held := ⟨[], ⟨tp, none⟩⟩
              have hexact : ExactVia x [.deref] tp :=
                ⟨rfl, List.prefix_refl _, ⟨_, rfl, .deref rfl ⟨by simp [stepsMatch], by simp [x]⟩⟩⟩
              refine ⟨.via _ x (by simpa [rootPath] using hcell) (by simp [x, held])
                (by simpa [rootPath] using hexact)
                (by simpa [rootPath] using within_of_exactVia hexact (by simp [x, afterSlot]) run)
                fun he => ?_, fun cell y hc hy => ?_⟩
              · simp only [rootPath, Ghost.exclusiveAt, Ghost.varTy_of_placeTy htb]
                simp [x, slotExclusive, hwex he]
              · simp only [rootPath, hcell, Option.some.injEq] at hc
                subst hc
                simp only [held, List.mem_singleton] at hy
                subst hy
                simp [rootPath, afterSlot]
            · cases hbp
          · -- the reference is a field of a pair
            have hr := (List.getElem?_eq_some_iff.mp hvar).1
            have hroot : st.cells.length - 1 - r = g.base + level g.ctx r := by
              rw [hlen]; unfold level; omega
            have hk : k = 0 ∨ k = 1 := by
              simp only [Check.placeWritable.placeTy, Check.Ctx.var, hvar, hvty, bind,
                Except.bind, pure, Except.pure] at htb
              split at htb
              · rename_i t'' hk'
                rcases pair_get hk' with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
              · exact absurd htb throw_ne_ok
            simp only [Place.resolve] at hbp
            split at hbp
            · rename_i bp' hbp'
              split at hbp'
              · cases hbp'
                cases hbp
                obtain ⟨cell, hcell⟩ : ∃ cell, st.cellAt (g.base + level g.ctx r) = some cell := by
                  rw [← hroot]; simp only [State.get_eq] at htp
                  cases hc : st.cellAt (st.cells.length - 1 - r) with
                  | none => simp [hc] at htp
                  | some cell => exact ⟨cell, rfl⟩
                have hget : cell.get [k] = some (.ref tp) := by
                  rw [State.get_eq] at htp
                  simp only [hroot, hcell, Option.bind_some] at htp
                  exact htp
                obtain ⟨_, _, p0, q0, rfl⟩ := shapeOk_pair
                  (hinv.shapes _ _ cell (by rw [Ghost.varTy_level hvar, hvty]) hcell)
                let x : Held := ⟨[k], ⟨tp, none⟩⟩
                have hx : x ∈ held (.agg [.ref p0, .ref q0]) := by
                  rcases hk with rfl | rfl <;> simp [Val.get] at hget <;> subst hget <;>
                    simp [x, held, heldElems]
                have hexact : ExactVia x [.field k, .deref] tp :=
                  ⟨rfl, List.prefix_refl _, ⟨[.deref], by simp [x, afterSlot],
                    .deref rfl ⟨by simp [stepsMatch], by simp [x]⟩⟩⟩
                refine ⟨.via _ x (by simpa [rootPath] using hcell) hx
                  (by simpa [rootPath] using hexact)
                  (by simpa [rootPath] using
                    within_of_exactVia hexact (by simp [x, afterSlot]) run)
                  fun _ => ?_, fun cell y hc hy => ?_⟩
                · simp only [rootPath, Ghost.exclusiveAt, Ghost.varTy_level hvar, hvty]
                  rcases hk with rfl | rfl <;> simp [x, slotExclusive, fieldExclusive]
                · simp only [rootPath, hcell, Option.some.injEq] at hc
                  subst hc
                  simp only [held, heldElems, List.mem_append, List.mem_map, List.mem_singleton]
                    at hy
                  rcases hy with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | hy <;> simp_all [rootPath, afterSlot]
              · cases hbp'
            · cases hbp
        · cases hres
      · cases hres
    · exact absurd ht' throw_ne_ok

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

theorem Ghost.Inv.lt_of_cellAt {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st)
    {r : Nat} {c : Val} (hc : st.cellAt (g.base + r) = some c) : r < g.ctx.vars.length := by
  have := h.len
  unfold State.cellAt at hc
  split at hc
  · omega
  · cases hc

theorem mem_heldAt_cell {g : Ghost} {st : State} {h : Nat} {x : Held}
    (hx : (h, x) ∈ g.heldAt st) : ∃ v, st.cellAt (g.base + h) = some v ∧ x ∈ held v := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨h', _, hx⟩ := hx
  split at hx
  · rename_i w hw
    simp only [List.mem_map, Prod.mk.injEq] at hx
    obtain ⟨y, hy, rfl, rfl⟩ := hx
    exact ⟨w, hw, hy⟩
  · simp at hx

theorem Comparable.symm {a b : List Nat} (h : Comparable a b) : Comparable b a := Or.symm h

/-- A new reference is covered by its own loan on the place, or by the loan that covers the
reference it is made through. -/
theorem NewRefOk.covered {g : Ghost} {st : State} {n : NewRef} {p : Pushed}
    (h : NewRefOk g st n p.targets) {xn : Held} (hs : xn.span = n.span)
    (hex : (g.pushed p).exclusiveAt g.ctx.vars.length xn = n.exclusive) :
    (g.pushed p).covered g.ctx.vars.length xn = true := by
  have hb : (g.pushed p).base = g.base := rfl
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, hb, hex, hs]
  have hown : (⟨g.ctx.vars.length, ⟨n.root, n.steps, n.exclusive⟩⟩ : Loan) ∈
      (g.pushed p).loans := by
    simp only [Ghost.pushed, List.mem_append, List.mem_map]
    exact .inl ⟨_, h.own, rfl⟩
  cases h.made with
  | own hroot hexact _ =>
    exact .inr ⟨_, hown, ⟨⟨⟨rfl, hroot.symm⟩, hexact.1⟩, by cases n.exclusive <;> simp⟩⟩
  | via cell x hc hx hexact hw hexx =>
    have hcov := h.inv.covered _ (mem_heldAt (h.inv.lt_of_cellAt hc) hc hx)
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcov
    obtain ⟨t, ht⟩ := hw.prefix
    rcases hcov with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, hsteps⟩, hexl⟩⟩
    · exact .inl (by rw [hw.root]; exact h1)
    · refine .inr ⟨⟨g.ctx.vars.length, l.target⟩, by simp [Ghost.pushed, h.inherits l hl hh],
        ⟨⟨⟨rfl, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [hroot, hw.root]
      · rw [← ht]; exact stepsMatch_append t hsteps
      · cases hne : n.exclusive
        · simp
        · rw [hexx hne] at hexl; simpa using hexl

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
  intro b hb
  obtain ⟨h', y⟩ := b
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
  have hinh : ∀ l ∈ g.loans, l.holder = n.root →
      (⟨g.ctx.vars.length, l.target⟩ : Loan) ∈ (g.pushed p).loans := by
    intro l hl hh
    simp only [Ghost.pushed, List.mem_append, List.mem_map]
    exact .inl ⟨_, h.inherits l hl hh, rfl⟩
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
        intro he
        subst he
        obtain ⟨c, hc, hyc⟩ := mem_heldAt_cell hb
        rw [hc] at hcell
        rw [held_of_refFree _ (by simpa using hcell)] at hyc
        cases hyc
      obtain ⟨h1, h2⟩ := h.access l hl (hh ▸ hm) (hh ▸ hne) (by omega)
        (overlap_exact hsteps hexact hcomp')
      rw [h1] at hexl
      simp_all
  | via cell x hc hx hexact hw hexx =>
    have hyx : y.span.touches x.span = true :=
      touches_within hw (by rw [Span.touches_comm]; exact htouch)
    have hcellMem : cell ∈ st.cells := by
      unfold State.cellAt at hc
      split at hc
      · exact List.mem_of_getElem? hc
      · cases hc
    by_cases hsame : h' = n.root
    · -- the root variable itself: the new reference's own loan links them
      subst hsame
      have hxy := heldApart_eq (h.inv.cells cell hcellMem).1 (held_of_mem_heldAt hb hc) hx hyx
      subst hxy
      have hown : (⟨g.ctx.vars.length, ⟨n.root, n.steps, n.exclusive⟩⟩ : Loan) ∈
          (g.pushed p).loans := by
        simp only [Ghost.pushed, List.mem_append, List.mem_map]
        exact .inl ⟨_, h.own, rfl⟩
      refine .inl (.inr ?_)
      simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      refine ⟨_, hown, ⟨⟨⟨⟨rfl, rfl⟩, by rw [hs]; exact reachesVia_of_exactVia hexact⟩, ?_⟩, ?_⟩⟩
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
        refine ⟨_, hinh l hl hh, ⟨⟨⟨⟨rfl, hr⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · rw [hs]; exact reachesVia_extend hreach hw.root hw.prefix
        · rw [hex]
          cases hne : n.exclusive
          · simp
          · rw [hexx hne] at he1; simpa using he1
        · rw [hexy]; exact he2
      · -- a link of the other holder to the root is refused by the checker's access
        exfalso
        simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨l, hl, ⟨⟨⟨⟨hh, hr⟩, hreach⟩, he1⟩, he2⟩⟩ := hl
        obtain ⟨h1, h2⟩ := h.access l hl (hh ▸ hm) (hh ▸ hsame) hr
          (overlap_via hreach hexact hcomp')
        rw [h1] at he1
        simp_all

/-! ## The borrows -/

theorem rootPath_lt {c : Check.Ctx} : ∀ {p : Place} {t : Ty}, Check.placeTy c p = .ok t →
    (rootPath c p).1 < c.vars.length
  | .var _, _, h => by simp only [rootPath, level]; have := placeTy_var_lt h; omega
  | .field base _, _, h | .deref base, _, h => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at h
    obtain ⟨_, hb, _⟩ := bind_eq_ok h
    simpa [rootPath] using rootPath_lt hb
  | .index base _, _, h => by
    simp only [Check.placeTy, Check.placeWritable.placeTy] at h
    obtain ⟨_, hb, _⟩ := bind_eq_ok (expectAtom_bind h)
    simpa [rootPath] using rootPath_lt hb

theorem rootPath_mem_placeLevels (c : Check.Ctx) :
    ∀ p : Place, (rootPath c p).1 ∈ placeLevels c p
  | .var _ => by simp [rootPath, placeLevels]
  | .field base _ | .deref base => by simpa [rootPath, placeLevels] using rootPath_mem_placeLevels c base
  | .index base _ => by simp [rootPath, placeLevels, rootPath_mem_placeLevels c base]

/-- What the checker gives at a borrow of a place, exclusive when `ex` is set, with the
variables `L` live at it besides those live after it. This is proof-only evidence. -/
structure BorrowFacts (g : Ghost) (L : List Nat) (ex : Bool) (p : Place) (targets : List Target) :
    Prop where
  /-- the place's variables are live -/
  live : ∀ x ∈ placeLevels g.ctx p, x ∈ L
  /-- the checker's access to the place -/
  access : access g.borrowCtx g.loans (g.liveAfter ++ L) ex p = .ok ()
  /-- the places the new reference points at -/
  targets : ∀ t ∈ borrowTargets g.borrowCtx g.loans ex p, t ∈ targets

/-- A borrow of a place the checker accepts makes a new reference that `NewRefOk` holds of,
given where it lies. -/
theorem BorrowFacts.newRefOk {g : Ghost} {L : List Nat} {st : State} {ex : Bool} {p : Place}
    {X : Span} {targets : List Target} (h : BorrowFacts g L ex p targets)
    (hinv : g.Inv (g.liveAfter ++ L) st)
    (hm : g.Inv (g.liveAfter ++ [(rootPath g.ctx p).1]) st →
      Made g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩) :
    NewRefOk g st ⟨(rootPath g.ctx p).1, (rootPath g.ctx p).2, X, ex⟩ targets := by
  have hrp : rootPath g.borrowCtx p = rootPath g.ctx p :=
    rootPath_congr (c := g.borrowCtx) (c' := g.ctx) rfl p
  have hinv' : g.Inv (g.liveAfter ++ [(rootPath g.ctx p).1]) st := hinv.mono (by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact .inl hx
    · exact .inr (h.live _ (rootPath_mem_placeLevels _ p)))
  refine ⟨hinv', hm hinv', fun l hl hm hne hr hov => ?_,
    h.targets _ (by simp [borrowTargets, hrp]), fun l hl hh => h.targets _ ?_⟩
  · exact access_refuses h.access hl (List.mem_append_left _ hm) (by rw [hrp]; exact hne)
      (by rw [hrp]; exact hr) (by rw [hrp]; exact hov)
  · simp only [borrowTargets, hrp, List.mem_cons]
    have hh : l.holder = (rootPath g.ctx p).1 := hh
    exact .inr (hh ▸ mem_heldBy hl)

/-- Where a new reference lies is below its cell, in a cell without references. -/
theorem Made.lies {g : Ghost} {live : List Nat} {st : State} {n : NewRef} (hm : Made g st n)
    (hinv : g.Inv live st) (hr : n.root < g.ctx.vars.length) :
    n.span.path.root < st.cells.length ∧ (st.cellAt n.span.path.root).all refFree = true := by
  cases hm with
  | own hroot _ hcell => exact ⟨by rw [hroot, hinv.len]; omega, by rw [hroot]; exact hcell⟩
  | via cell x hc hx hexact _ _ =>
    have hmem : cell ∈ st.cells := by
      unfold State.cellAt at hc
      split at hc
      · exact List.mem_of_getElem? hc
      · cases hc
    rw [hexact.root]
    exact ⟨root_lt_of_down hinv.down hmem hx, (hinv.cells cell hmem).2 x hx⟩

theorem accessPlace_access {c : Check.Ctx} {loans : List Loan} {live : List Nat} {w : Bool}
    {p : Place} (h : accessPlace c loans live w p = .ok ()) : access c loans live w p = .ok () := by
  unfold accessPlace at h
  obtain ⟨⟨⟩, h, _⟩ := bind_eq_ok h
  exact h

theorem expectWritable_ok {c : Check.Ctx} {p : Place} {what : String}
    (h : Check.expectWritable c p what = .ok ()) : Check.placeWritable c p = .ok true := by
  unfold Check.expectWritable at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · exact absurd h throw_ne_ok
  · exact hb

/-- A new reference or slice value, pushed as a variable of a reference or slice type. This is
proof-only evidence. -/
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

/-- The exclusiveness of the reference of a new variable of a reference or slice type. -/
theorem Ghost.exclusiveAt_top {g : Ghost} {p : Pushed} {x : Held} (hx : x.sel = [])
    (hby : p.ty.isByRef = true) :
    (g.pushed p).exclusiveAt g.ctx.vars.length x = p.ty.isExclusive := by
  unfold Ghost.exclusiveAt
  rw [Ghost.varTy_pushed_top]
  show slotExclusive p.ty x.sel = _
  rw [hx]
  cases h : p.ty <;> simp_all [Ty.isByRef, Ty.isExclusive, slotExclusive]

/-- Pushing a new reference or slice that `NewRefOk` holds of keeps the invariant. -/
theorem NewRefOk.push {g : Ghost} {st : State} {n : NewRef} {p : Pushed} {L : List Nat}
    (h : NewRefOk g st n p.targets) (hinv : g.Inv (g.liveAfter ++ L) st) (hv : RefValue g n p) :
    (g.pushed p).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push p.v) := by
  have hlies := h.made.lies hinv hv.root
  have hex := (Ghost.exclusiveAt_top (g := g) (p := p) (x := ⟨[], n.span⟩) rfl hv.ty.1).trans
    hv.ty.2
  refine Ghost.Inv.push
    { old := hinv
      liveSub := fun x hx hlt => by
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with hx | hx
        · exact .inl hx
        · omega
      down := pointsBelow_of_held fun x hx => by
        rw [hv.held, List.mem_singleton] at hx; subst hx; exact hlies.1
      apart := by simp [hv.held, heldApart]
      pointsAt := fun x hx => by rw [hv.held, List.mem_singleton] at hx; subst hx; exact hlies.2
      shape := hv.shape
      scope := hv.scope
      covered := fun x hx => by
        rw [hv.held, List.mem_singleton] at hx; subst hx; exact h.covered rfl hex
      pairs := fun x hx => by
        rw [hv.held, List.mem_singleton] at hx; subst hx; exact h.pairs rfl hex }

/-- The places a borrow points at are rooted at variables in scope. -/
theorem borrowTargets_scope {g : Ghost} {live : List Nat} {st : State} (hinv : g.Inv live st)
    {ex : Bool} {p : Place} {t : Ty} (hpt : Check.placeTy g.ctx p = .ok t) :
    ∀ x ∈ borrowTargets g.borrowCtx g.loans ex p, x.root ≤ g.ctx.vars.length := by
  intro x hx
  have hrp : rootPath g.borrowCtx p = rootPath g.ctx p :=
    rootPath_congr (c := g.borrowCtx) (c' := g.ctx) rfl p
  simp only [borrowTargets, hrp, List.mem_cons] at hx
  have hlt := rootPath_lt hpt
  rcases hx with rfl | hx
  · exact Nat.le_of_lt hlt
  · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) hx) (Nat.le_of_lt hlt)

theorem throw_bind_ne {α : Type} {m : String} {k : Unit → Except String α} {r : α} :
    (throw m >>= k) ≠ .ok r := fun h => by
  obtain ⟨_, h, _⟩ := bind_eq_ok h; exact throw_ne_ok h

/-- A borrow keeps the invariant. -/
theorem borrow_keeps (ctx : Ctx) (ex : Bool) (p : Place) : Keeps ctx (.borrow ex p) := by
  intro g st _ hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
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
  simp only [borrowExp] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  rw [Ghost.usedLevels_borrowCtx] at hacc
  simp only [Exp.eval, Option.map_eq_some_iff] at hout
  obtain ⟨R, hres, rfl⟩ := hout
  refine post_normal.mpr ⟨.ref ex tp, _, by rw [ht, htp], hb, ?_⟩
  -- the new reference is covered and linked
  have hN := BorrowFacts.newRefOk (X := ⟨R, none⟩)
    ⟨fun x hx => by simpa [usedLevels] using hx, accessPlace_access hacc, fun _ h => h⟩
    hgood.inv fun hi => (resolve_made (width := ctx.width) hi none ⟨⟨tp, hpt, hfree⟩, hres⟩ hw).1
  exact Ghost.Inv.ofCells (st := st.push (.ref R)) (hN.push (p := ⟨.ref ex tp, .local, _, .ref R⟩)
    hgood.inv ⟨by simp [held], by simp [shapeOk, hfree], ⟨rfl, rfl⟩, rootPath_lt hpt,
      borrowTargets_scope hgood.inv hpt⟩) rfl

/-- A slice keeps the invariant: a slice of an array is a new reference to the array's place,
and a slice of a slice lies inside the slice it is taken from. -/
theorem slice_keeps (ctx : Ctx) (ex : Bool) (p : Place) (lo hi : Atom) :
    Keeps ctx (.slice ex p lo hi) := by
  intro g st _ hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨tp, hpt, ht'⟩ := bind_eq_ok (expectAtom_bind (expectAtom_bind ht'))
  have hb' := hb
  simp only [borrowExp] at hb'
  obtain ⟨⟨⟩, hacc, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, _, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, _, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  rw [Ghost.usedLevels_borrowCtx] at hacc
  have hlive : ∀ x ∈ placeLevels g.ctx p, x ∈ usedLevels g.ctx (.slice ex p lo hi) := by
    intro x hx; simp [usedLevels, hx]
  have hscope := borrowTargets_scope (ex := ex) hgood.inv hpt
  have hplace := fun {path} (h : p.resolve ctx.width st = some path) =>
    resolve_placeAt hgood.inv hpt h
  simp only [Exp.eval] at hout
  split at hout
  case h_2 => cases hout
  rename_i path l h hres _ _
  split at ht'
  · -- a slice of an array
    rename_i elem n
    have hfree := (place_ref_cases hgood.inv hpt).1.arr
    have he : Lower.Ty.holdsRef elem = false := by simpa [Lower.Ty.holdsRef] using hfree
    obtain ⟨hw, htp⟩ : (ex = true → Check.placeWritable g.ctx p = .ok true) ∧
        t = some (.slice ex elem) := by
      split at ht'
      · obtain ⟨⟨⟩, hwr, ht'⟩ := bind_eq_ok ht'
        exact ⟨fun _ => expectWritable_ok hwr, pure_eq_ok ht'⟩
      · rename_i hne
        exact ⟨fun h => absurd h hne, pure_eq_ok ht'⟩
    split at hout
    · rename_i elems helems
      split at hout
      case isFalse => cases hout
      cases hout
      refine post_normal.mpr ⟨.slice ex elem, _, by rw [ht, htp], hb, ?_⟩
      have hN := BorrowFacts.newRefOk (X := ⟨path, some (l, h - l)⟩)
        ⟨hlive, accessPlace_access hacc, fun _ h => h⟩ hgood.inv
        fun hi => (resolve_made (width := ctx.width) hi _ ⟨⟨_, hpt, hfree⟩, hres⟩ hw).1
      exact Ghost.Inv.ofCells (st := st.push _) (hN.push
        (p := ⟨.slice ex elem, .local, _, .slice path l (h - l)⟩) hgood.inv
        ⟨by simp [held], by simp [shapeOk, he], ⟨rfl, rfl⟩, rootPath_lt hpt, hscope⟩) rfl
    · rename_i array start len hsl
      have := refFree_of_shapeOk hfree ((hplace hres).shape _ hsl)
      simp [refFree, pointsBelow] at this
    · cases hout
  · -- a slice of a slice, which only a variable holds
    rename_i ex' elem
    have he := (place_ref_cases hgood.inv hpt).1.slice
    obtain ⟨hex', htp⟩ : (ex = true → ex' = true) ∧ t = some (.slice ex elem) := by
      split at ht'
      · exact absurd ht' throw_bind_ne
      · rename_i hn
        exact ⟨fun h => by simpa [h] using hn, pure_eq_ok ht'⟩
    rcases (place_ref_cases hgood.inv hpt).2 (by simp [Lower.Ty.holdsRef]) with
      ⟨s, rfl⟩ | ⟨s, k, var, a, b, rfl, hvar, hvty⟩
    · split at hout
      · rename_i elems helems
        obtain ⟨_, _, _, _, h⟩ := shapeOk_slice ((hplace hres).shape _ helems)
        cases h
      · rename_i array start len hsl
        split at hout
        case isFalse => cases hout
        rename_i hlh
        cases hout
        refine post_normal.mpr ⟨.slice ex elem, _, by rw [ht, htp], hb, ?_⟩
        -- the new slice lies inside the slice the variable holds
        have hs := placeTy_var_lt hpt
        simp only [Place.resolve] at hres
        split at hres
        case isFalse => cases hres
        cases hres
        have hroot : st.cells.length - 1 - s = g.base + level g.ctx s := by
          rw [hgood.inv.len]; unfold level; omega
        have hcell : st.cellAt (g.base + level g.ctx s) = some (.slice array start len) := by
          rw [← hroot]; simpa [State.get_eq, Val.get] using hsl
        let x : Held := ⟨[], ⟨array, some (start, len)⟩⟩
        have hm : Made g st ⟨level g.ctx s, [], ⟨array, some (start + l, h - l)⟩, ex⟩ :=
          .via _ x hcell (by simp [x, held])
            ⟨rfl, List.prefix_refl _, ⟨[], rfl, .copy rfl⟩⟩
            (.whole rfl rfl (.inr ⟨start, len, start + l, h - l, rfl, rfl, by omega, by omega⟩))
            fun hexx => by
              simp only [Ghost.exclusiveAt, Ghost.varTy_of_placeTy hpt]
              simp [x, slotExclusive, hex' hexx]
        have hN := BorrowFacts.newRefOk (X := ⟨array, some (start + l, h - l)⟩)
          (p := .var s) ⟨hlive, accessPlace_access hacc, fun _ h => h⟩ hgood.inv
          (fun _ => by simpa [rootPath] using hm)
        exact Ghost.Inv.ofCells (st := st.push _) (hN.push
          (p := ⟨.slice ex elem, .local, _, .slice array (start + l) (h - l)⟩) hgood.inv
          ⟨by simp [held], by simp [shapeOk, he], ⟨rfl, rfl⟩, rootPath_lt hpt, hscope⟩) rfl
      · cases hout
    · -- a field of a pair is a reference, not a slice
      simp only [Check.placeWritable.placeTy, Check.Ctx.var, hvar, hvty, bind, Except.bind, pure,
        Except.pure] at hpt
      split at hpt
      · rename_i t'' hk'
        rcases pair_get hk' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpt
      · exact absurd hpt throw_ne_ok
  · exact absurd ht' throw_ne_ok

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
  intro g st _ hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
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
  simp only [borrowExp] at hb'
  obtain ⟨tp', hpt', hb'⟩ := bind_eq_ok hb'
  obtain ⟨tq', hqt', hb'⟩ := bind_eq_ok hb'
  rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl, hpt] at hpt'
  rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl, hqt] at hqt'
  cases hpt'
  cases hqt'
  split at hb'
  · exact absurd hb' throw_bind_ne
  rename_i hrefs
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hrefs
  obtain ⟨⟨⟩, haccp, hb'⟩ := bind_eq_ok hb'
  obtain ⟨⟨⟩, haccq, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  rw [Ghost.usedLevels_borrowCtx] at haccp haccq
  simp only [Exp.eval] at hout
  split at hout
  case h_2 => cases hout
  rename_i pp qq hrp hrq
  split at hout
  case isFalse => cases hout
  rename_i hdis
  cases hout
  refine post_normal.mpr ⟨_, _, by rw [ht, htp], hb, ?_⟩
  -- each of the two references is a new reference
  have hN1 := BorrowFacts.newRefOk (X := ⟨pp, none⟩) (p := p)
    (targets := borrowTargets g.borrowCtx g.loans true p ++ borrowTargets g.borrowCtx g.loans true q)
    ⟨fun x hx => by simp [usedLevels, hx], accessPlace_access haccp,
      fun _ h => List.mem_append_left _ h⟩ hgood.inv
    fun hi => (resolve_made (width := ctx.width) hi none ⟨⟨_, hpt, hrefs.1⟩, hrp⟩
      fun _ => expectWritable_ok hwp).1
  have hN2 := BorrowFacts.newRefOk (X := ⟨qq, none⟩) (p := q)
    (targets := borrowTargets g.borrowCtx g.loans true p ++ borrowTargets g.borrowCtx g.loans true q)
    ⟨fun x hx => by simp [usedLevels, hx], accessPlace_access haccq,
      fun _ h => List.mem_append_right _ h⟩ hgood.inv
    fun hi => (resolve_made (width := ctx.width) hi none ⟨⟨_, hqt, hrefs.2⟩, hrq⟩
      fun _ => expectWritable_ok hwq).1
  have hl1 := hN1.made.lies hgood.inv (rootPath_lt hpt)
  have hl2 := hN2.made.lies hgood.inv (rootPath_lt hqt)
  let P : Pushed := ⟨.pair (.ref true tp) (.ref true tq), .local,
    borrowTargets g.borrowCtx g.loans true p ++ borrowTargets g.borrowCtx g.loans true q,
    .agg [.ref pp, .ref qq]⟩
  have hheld : held P.v = [⟨[0], ⟨pp, none⟩⟩, ⟨[1], ⟨qq, none⟩⟩] := by
    simp [P, held, heldElems]
  have hex : ∀ k, k = 0 ∨ k = 1 → ∀ X : Span,
      (g.pushed P).exclusiveAt g.ctx.vars.length ⟨[k], X⟩ = true := by
    intro k hk X
    unfold Ghost.exclusiveAt
    rw [Ghost.varTy_pushed_top]
    rcases hk with rfl | rfl <;> rfl
  refine Ghost.Inv.ofCells (st := st.push P.v) (Ghost.Inv.push (p := P)
    { old := hgood.inv
      liveSub := fun x hx hlt => by
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with hx | hx
        · exact .inl hx
        · omega
      down := pointsBelow_of_held fun x hx => by
        rw [hheld] at hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl1.1
        · exact hl2.1
      apart := by simp [hheld, heldApart, touches_of_disjoint hdis]
      pointsAt := fun x hx => by
        rw [hheld] at hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl1.2
        · exact hl2.2
      shape := by simp [P, shapeOk, refPair, hrefs.1, hrefs.2]
      scope := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact borrowTargets_scope hgood.inv hpt x hx
        · exact borrowTargets_scope hgood.inv hqt x hx
      covered := fun x hx => by
        rw [hheld] at hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hN1.covered rfl (hex 0 (.inl rfl) _)
        · exact hN2.covered rfl (hex 1 (.inr rfl) _)
      pairs := fun x hx => by
        rw [hheld] at hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact hN1.pairs rfl (hex 0 (.inl rfl) _)
        · exact hN2.pairs rfl (hex 1 (.inr rfl) _) }) rfl

/-! ## Reads -/

/-- A read of a place keeps the invariant. -/
theorem read_keeps (ctx : Ctx) (p : Place) : Keeps ctx (.read p) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ty, hpt, hacc, htargets⟩ := readChecked_ok hb
  have hpt' : Check.placeTy g.ctx p = .ok ty := by
    rw [← placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl p]; exact hpt
  have htyR : Check.typeOf g.ctx (.read p) = .ok (some ty) := by
    simp [Check.typeOf, hpt', bind, Except.bind, pure, Except.pure]
  simp only [Exp.eval] at hout
  split at hout
  · rename_i path hres
    simp only [Option.map_eq_some_iff] at hout
    obtain ⟨v, hget, rfl⟩ := hout
    have hinv := hgood.inv.tick
    have hplace := resolve_placeAt hgood.inv hpt' hres
    refine post_normal.mpr ⟨ty, targets, htyR, hb, ?_⟩
    cases hr : Lower.Ty.holdsRef ty
    · -- a value of a type without references
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at htargets
      subst htargets
      have hv := refFree_of_shapeOk hr (hplace.shape v hget)
      have := hinv.pushRefFree hv hr .local (g.liveAfter ++ [g.ctx.vars.length]) (by
        intro x hx hlt
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with hx | hx
        · exact .inl hx
        · omega)
      exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
    · rcases (place_ref_cases hgood.inv hpt').2 hr with ⟨idx, rfl⟩ | ⟨idx, k, var, a, b, rfl, hvar, hvty⟩
      · -- a read of a variable is a copy of it
        have hsame : usedLevels g.ctx (.read (.var idx)) = usedLevels g.ctx (.atom (.var idx)) := by
          simp [usedLevels, placeLevels, atomLevels]
        have hbA : borrowExp g.borrowCtx g.loans g.liveAfter (.atom (.var idx)) =
            borrowExp g.borrowCtx g.loans g.liveAfter (.read (.var idx)) := by
          simp [borrowExp, usedLevels, placeLevels, atomLevels]
        have htyA : Check.typeOf g.ctx (.atom (.var idx)) = Check.typeOf g.ctx (.read (.var idx)) := by
          simp [Check.typeOf, Check.atomTy, Check.placeTy, Check.placeWritable.placeTy]
        have hgoodA : CVisit.good ⟨⟨.atom (.var idx), st⟩, g⟩ = true := by
          refine good_iff.mpr ⟨by rw [← hsame]; exact hgood.inv, ?_, ?_⟩
          · rw [htyA]; exact hgood.typed
          · rw [hbA]; exact hgood.borrowed
        have hevA : (Exp.atom (.var idx)).eval ctx st = some ⟨.normal v, st.tick⟩ := by
          simp only [Place.resolve] at hres
          split at hres
          · rename_i hlt
            cases hres
            have hv : st.cells[idx]? = some v := by
              rw [State.get_eq] at hget
              have hc : st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
                unfold State.cellAt
                rw [ite_eq_left (by omega)]
                congr 1
                omega
              rw [hc] at hget
              cases hw : st.cells[idx]? with
              | none => simp [hw] at hget
              | some w =>
                simp only [hw, Option.bind_some, Val.get, Option.some.injEq] at hget
                rw [hget]
            simp [Exp.eval, Atom.eval, hv, Outcome.value]
          · cases hres
        have := (var_keeps ctx idx g st (fun s hs => by simp [Exp.callees] at hs) hgoodA).2 _ hevA
        rw [post_congr _ htyA hbA] at this
        obtain ⟨ty', tgs', h1, h2, h3⟩ := post_normal.mp this
        rw [htyR] at h1
        cases h1
        rw [hb] at h2
        cases h2
        exact h3
      · -- a read of a field of a pair copies one of its references
        have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
        have hk : (TyList.cons (.ref true a) (.cons (.ref true b) .nil)).get? k = some ty := by
          have h := hpt'
          simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hvar, hvty, bind,
            Except.bind, pure, Except.pure] at h
          split at h
          · rename_i t' ht'; cases h; exact ht'
          · exact absurd h throw_ne_ok
        have hslot := pair_get hk
        obtain ⟨tyT, hyT, hyFree⟩ : ∃ tyT, ty = .ref true tyT ∧ Lower.Ty.holdsRef tyT = false := by
          rcases hslot with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact ⟨a, rfl, (TyOk.of_shapeOk (hplace.shape v hget)).ref⟩
          · exact ⟨b, rfl, (TyOk.of_shapeOk (hplace.shape v hget)).ref⟩
        subst hyT
        obtain ⟨_, target, rfl⟩ := shapeOk_ref (hplace.shape _ hget)
        -- the field's path in the pair's cell
        have hlen : st.cells.length = g.base + g.ctx.vars.length := hinv.len
        have hres' : path = ⟨st.cells.length - 1 - idx, [k]⟩ := by
          simp only [Place.resolve] at hres
          split at hres
          · rename_i bp hbp
            split at hbp
            · cases hbp; cases hres; rfl
            · cases hbp
          · cases hres
        subst hres'
        have hcell : st.tick.cellAt (g.base + level g.ctx idx) = st.cells[idx]? :=
          cellAt_var hlen hidx
        cases hc : st.cells[idx]? with
        | none => have := List.getElem?_eq_none_iff.mp hc; rw [hlen] at this; omega
        | some cell =>
          rw [hc] at hcell
          have hget' : cell.get [k] = some (.ref target) := by
            rw [State.get_eq] at hget
            have hroot : st.cells.length - 1 - idx = g.base + level g.ctx idx := by
              rw [hlen]; unfold level; omega
            simp only [hroot] at hget
            rw [show st.cellAt (g.base + level g.ctx idx) = some cell from hcell] at hget
            simpa using hget
          have htg : targets = ⟨level g.ctx idx, [.field k], true⟩ ::
              heldBy g.loans (level g.ctx idx) := by
            rw [htargets]
            simp [Lower.Ty.holdsRef, holdsExclusive, rootPath, level, Ghost.borrowCtx]
          have hused : usedLevels g.ctx (.read (.field (.var idx) k)) = [level g.ctx idx] := by
            simp [usedLevels, placeLevels]
          have hN : NewRefOk g st.tick ⟨level g.ctx idx, [.field k], ⟨target, none⟩, true⟩
              targets := by
            refine ⟨by rw [← hused]; exact hinv, ?_, fun l hl hlive hne hroot hov => ?_,
              by simp [htg], fun l hl hh => by
                have hh : l.holder = level g.ctx idx := hh
                rw [htg]; exact List.mem_cons_of_mem _ (hh ▸ mem_heldBy hl)⟩
            · -- the read copies the pair's reference at the field
              obtain ⟨_, _, p0, q0, rfl⟩ := shapeOk_pair
                (hinv.shapes _ _ cell (by rw [Ghost.varTy_level hvar, hvty]) hcell)
              refine .via _ ⟨[k], ⟨target, none⟩⟩ hcell ?_
                ⟨rfl, List.prefix_refl _, ⟨[], by simp [afterSlot], .copy rfl⟩⟩
                (.whole rfl rfl (.inl rfl)) fun _ => ?_
              · rcases hslot with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.get] at hget' <;>
                  subst hget' <;> simp [held, heldElems]
              · simp only [Ghost.exclusiveAt, Ghost.varTy_level hvar, hvty]
                rcases hslot with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            · have := access_refuses hacc hl (by simp [hlive]) (by simpa [rootPath, level,
                Ghost.borrowCtx] using hne) (by simpa [rootPath, level, Ghost.borrowCtx] using hroot)
                (by simpa [rootPath] using hov)
              simp [holdsExclusive] at this
          have hlt : level g.ctx idx < g.ctx.vars.length := by unfold level; omega
          exact hN.push (p := ⟨.ref true tyT, .local, targets, .ref target⟩) hinv
            ⟨by simp [held], by simp [shapeOk, hyFree], ⟨rfl, rfl⟩, hlt, fun x hx => by
              rw [htg] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact Nat.le_of_lt hlt
              · exact Nat.le_trans (heldBy_le (fun l hl => (hinv.scope l hl).2) hx)
                  (Nat.le_of_lt hlt)⟩
  · simp at hout

end Millipede.Borrow.NoAlias
