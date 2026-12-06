module

public import Millipede.Compile.BorrowSoundPlace

/-!
# Calls and assignments keep the invariant

A call writes back the final values of its exclusive arguments and gives a result, and none of
these holds a reference: a function of the program gives back none by the premise
`CallsRefFree`, and an extern call's values are decoded from bytes, which hold none because
`encode_refFree` proves that a value with an encoding holds no reference. The places written are
those the exclusive arguments' references name, which lie in cells without references, so the
writes keep every cell's references as they were. `call_keeps` proves that a call keeps the
invariant from these facts.

An assignment writes a value of a type without references, which holds none by the invariant.
`Ghost.Inv.setRefFree` proves that writing such a value anywhere keeps the invariant, because
it only removes references from the cell it writes, and `assign_keeps` proves that an
assignment keeps the invariant when its right side does.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Encoded values hold no reference -/

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, _, x, hx => by simp at hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mapM_some_mem hys x hx

mutual
/-- A value with an encoding holds no reference, because no reference or slice type has an
encoding. -/
theorem encode_refFree (width : Width) :
    ∀ (ty : Ty) (v : Val) (bytes : List UInt8), ty.encode width v = some bytes → refFree v = true
  | .unit, v, _, h => by cases v <;> simp [Ty.encode] at h; rfl
  | .scalar _, v, _, h => by cases v <;> simp [Ty.encode] at h; rfl
  | .arr elem _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    rename_i elems
    obtain ⟨_, chunks, hchunks, _⟩ := h
    show allPointBelow 0 elems = true
    refine allPointBelow_of_forall fun x hx => ?_
    obtain ⟨c, hc⟩ := mapM_some_mem hchunks x hx
    exact encode_refFree width elem x c hc
  | .struct fields _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    rename_i elems
    obtain ⟨enc, henc, _⟩ := h
    exact encodeFields_refFree width fields elems 0 enc henc
  | .enum payloads _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    rename_i tag payload
    obtain ⟨_, enc, henc, _⟩ := h
    exact encodeAt_refFree width payloads tag payload enc henc
  | .ref _ _, _, _, h => by simp [Ty.encode] at h
  | .slice _ _, _, _, h => by simp [Ty.encode] at h
  | .slots elem _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    rename_i cells
    obtain ⟨_, chunks, hchunks, _⟩ := h
    show allPointBelow 0 cells = true
    refine allPointBelow_of_forall fun x hx => ?_
    obtain ⟨c, hc⟩ := mapM_some_mem hchunks x hx
    unfold Layout.slotCellBytes at hc
    split at hc
    · rfl
    · rename_i payload
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨b, hb, _⟩ := hc
      show pointsBelow 0 payload = true
      exact encode_refFree width elem payload b hb
    · simp at hc
/-- The values of a structure's fields with an encoding hold no reference. -/
theorem encodeFields_refFree (width : Width) :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      fields.encodeFields width vs offset = some bytes → allPointBelow 0 vs = true
  | .nil, vs, _, _, h => by cases vs <;> simp [TyList.encodeFields] at h; rfl
  | .cons _ _, [], _, _, h => by simp [TyList.encodeFields] at h
  | .cons t ts, v :: rest, offset, _, h => by
    simp only [TyList.encodeFields] at h
    split at h
    · rename_i here later hhere hlater
      simp only [allPointBelow, Bool.and_eq_true]
      exact ⟨encode_refFree width t v here hhere,
        encodeFields_refFree width ts rest _ later hlater⟩
    · simp at h
/-- The payload of an enum with an encoding holds no reference. -/
theorem encodeAt_refFree (width : Width) :
    ∀ (payloads : TyList) (tag : Nat) (v : Val) (bytes : List UInt8),
      payloads.encodeAt width tag v = some bytes → refFree v = true
  | .nil, _, _, _, h => by simp [TyList.encodeAt] at h
  | .cons t _, 0, v, bytes, h => encode_refFree width t v bytes h
  | .cons _ ts, k + 1, v, bytes, h => encodeAt_refFree width ts k v bytes h
end

theorem ofBytes_refFree {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (h : ty.ofBytes? width bytes = some v) : refFree v = true := by
  unfold Ty.ofBytes? at h
  split at h
  · split at h
    · rename_i hb
      cases h
      exact encode_refFree width ty _ bytes hb
    · cases h
  · cases h

/-! ## Writing a value without references into a cell without references -/

theorem set_refFree : ∀ {cell : Val} {sel : List Nat} {new c : Val}, refFree cell = true →
    refFree new = true → cell.set sel new = some c → refFree c = true
  | _, [], _, _, _, hn, h => by simp [Val.set] at h; subst h; exact hn
  | .agg elems, k :: rest, new, c, hc, hn, h => by
    simp only [Val.set] at h
    split at h
    · rename_i elem helem
      split at h
      · rename_i elem' hset
        cases h
        have hall := allPointBelow_iff.mp hc
        have helem' : refFree elem' = true := set_refFree (hall elem (List.mem_of_getElem? helem)) hn hset
        show allPointBelow 0 (elems.set k elem') = true
        refine allPointBelow_iff.mpr fun v hv => ?_
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · exact hall v hv
        · exact helem'
      · cases h
    · cases h
  | .unit, _ :: _, _, _, _, _, h | .scalar .., _ :: _, _, _, _, _, h
  | .enum .., _ :: _, _, _, _, _, h | .ref _, _ :: _, _, _, _, _, h
  | .slice .., _ :: _, _, _, _, _, h => by simp [Val.set] at h

theorem heldElems_set_sublist {elem elem' : Val} (hsub : (held elem').Sublist (held elem)) :
    ∀ (elems : List Val) (k j : Nat), elems[k]? = some elem →
      (heldElems j (elems.set k elem')).Sublist (heldElems j elems)
  | [], _, _, h => by simp at h
  | e :: es, 0, j, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, heldElems]
    exact (hsub.map _).append (List.Sublist.refl _)
  | e :: es, k + 1, j, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, heldElems]
    exact (List.Sublist.refl _).append (heldElems_set_sublist hsub es k (j + 1) h)

/-- Writing a value without references keeps only references the cell held. -/
theorem held_set_sublist {new : Val} (hnew : refFree new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val}, cell.set sel new = some c →
      (held c).Sublist (held cell)
  | _, [], _, h => by
    simp [Val.set] at h; subst h; rw [held_of_refFree _ hnew]; exact List.nil_sublist _
  | .agg elems, k :: rest, c, h => by
    simp only [Val.set] at h
    split at h
    · rename_i elem helem
      split at h
      · rename_i elem' hset
        cases h
        exact heldElems_set_sublist (held_set_sublist hnew hset) elems k 0 helem
      · cases h
    · cases h
  | .unit, _ :: _, _, h | .scalar .., _ :: _, _, h | .enum .., _ :: _, _, h
  | .ref _, _ :: _, _, h | .slice .., _ :: _, _, h => by simp [Val.set] at h

theorem heldApart_sublist {l l' : List Held} (hsub : l'.Sublist l) (h : heldApart l = true) :
    heldApart l' = true := by
  induction hsub with
  | slnil => rfl
  | cons a _ ih =>
    simp only [heldApart, Bool.and_eq_true] at h
    exact ih h.2
  | cons_cons a hs ih =>
    simp only [heldApart, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨fun y hy => h.1 y (hs.subset hy), ih h.2⟩

mutual
theorem pointsBelow_of_held {lvl : Nat} :
    ∀ {v : Val}, (∀ x ∈ held v, x.span.path.root < lvl) → pointsBelow lvl v = true
  | .unit, _ | .scalar .., _ => rfl
  | .agg elems, h => allPointBelow_of_heldElems 0 h
  | .enum _ payload, h => pointsBelow_of_held (v := payload) h
  | .ref target, h => by simpa [pointsBelow, held] using h
  | .slice array _ _, h => by simpa [pointsBelow, held] using h
theorem allPointBelow_of_heldElems {lvl : Nat} :
    ∀ (k : Nat) {vs : List Val}, (∀ x ∈ heldElems k vs, x.span.path.root < lvl) →
      allPointBelow lvl vs = true
  | _, [], _ => rfl
  | k, v :: vs, h => by
    simp only [heldElems, List.mem_append, List.mem_map] at h
    simp only [allPointBelow, Bool.and_eq_true]
    exact ⟨pointsBelow_of_held fun x hx => h ⟨k :: x.sel, x.span⟩ (.inl ⟨x, hx, rfl⟩),
      allPointBelow_of_heldElems (k + 1) fun x hx => h x (.inr hx)⟩
end

/-- Setting a path changes only its root's cell. -/
theorem State.cellAt_set {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st') :
    ∃ cell cell', st.cellAt path.root = some cell ∧ cell.set path.sel v = some cell' ∧
      st'.cells.length = st.cells.length ∧ (∀ w ∈ st'.cells, w ∈ st.cells ∨ w = cell') ∧
      ∀ lvl, st'.cellAt lvl = if lvl = path.root then some cell' else st.cellAt lvl := by
  unfold State.set at h
  split at h
  · rename_i cell hcell
    split at h
    · rename_i cell' hset
      cases h
      have hlt : path.root < st.cells.length := by
        unfold State.cellAt at hcell; split at hcell <;> simp_all
      refine ⟨cell, cell', hcell, hset, by simp, fun w hw => List.mem_or_eq_of_mem_set hw,
        fun lvl => ?_⟩
      by_cases hl : lvl = path.root
      · subst hl
        simp only [State.cellAt, List.length_set, hlt, ↓reduceIte]
        rw [List.getElem?_set_self (by omega)]
      · simp only [hl, ↓reduceIte]
        unfold State.cellAt
        simp only [List.length_set]
        split
        · rw [List.getElem?_set_ne (by omega)]
        · rfl
    · cases h
  · cases h

/-- Writing a value without references at a path keeps the invariant, because it only removes
references from the cell it writes. -/
theorem Ghost.Inv.setRefFree {g : Ghost} {live : List Nat} {st st' : State} {path : Path}
    {v : Val} (h : g.Inv live st) (hcell : (st.cellAt path.root).all refFree = true)
    (hv : refFree v = true) (hset : st.set path v = some st') : g.Inv live st' := by
  obtain ⟨cell, cell', hc, hcs, hlen, hmem, hat⟩ := State.cellAt_set hset
  have hsub : (held cell').Sublist (held cell) := held_set_sublist hv hcs
  have hcellMem : cell ∈ st.cells := by
    unfold State.cellAt at hc
    split at hc
    · exact List.mem_of_getElem? hc
    · cases hc
  have hfreeAt : ∀ lvl, (st.cellAt lvl).all refFree = true →
      (st'.cellAt lvl).all refFree = true := by
    intro lvl hl
    rw [hat]
    by_cases heq : lvl = path.root
    · rw [ite_eq_left heq]
      rw [heq, hc] at hl
      simpa using set_refFree (by simpa using hl) hv hcs
    · rw [ite_eq_right heq]; exact hl
  have hheld : ∀ a ∈ g.heldAt st', a ∈ g.heldAt st := by
    intro a ha
    simp only [Ghost.heldAt, List.mem_flatMap] at ha ⊢
    obtain ⟨h', hh', ha⟩ := ha
    refine ⟨h', hh', ?_⟩
    rw [hat] at ha
    by_cases heq : g.base + h' = path.root
    · rw [ite_eq_left heq] at ha
      rw [heq, hc]
      simp only [List.mem_map] at ha ⊢
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨x, hsub.subset hx, rfl⟩
    · rwa [ite_eq_right heq] at ha
  refine ⟨by rw [hlen]; exact h.len, ?_, fun lvl hl => hfreeAt lvl (h.targets lvl hl), ?_, ?_,
    h.scope, fun a ha => h.covered a (hheld a ha),
    fun a ha b hb => h.pairs a (hheld a ha) b (hheld b hb)⟩
  · have hd := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl
    rw [hat]
    by_cases heq : lvl = path.root
    · rw [ite_eq_left heq]
      have := hd lvl (by omega)
      rw [heq, hc] at this
      rw [heq]
      exact pointsBelow_of_held fun x hx => held_root_lt cell this x (hsub.subset hx)
    · rw [ite_eq_right heq]
      exact hd lvl (by omega)
  · intro w hw
    rcases hmem w hw with hw | rfl
    · obtain ⟨ha, hp⟩ := h.cells w hw
      exact ⟨ha, fun x hx => hfreeAt _ (hp x hx)⟩
    · obtain ⟨ha, hp⟩ := h.cells cell hcellMem
      exact ⟨heldApart_sublist hsub ha, fun x hx => hfreeAt _ (hp x (hsub.subset hx))⟩
  · intro hv' t w ht hw
    rw [hat] at hw
    by_cases heq : g.base + hv' = path.root
    · -- the written cell held no reference, so its variable's type holds none
      rw [ite_eq_left heq] at hw
      cases hw
      have hfree : refFree cell = true := by simpa [hc] using hcell
      have := h.shapes hv' t cell ht (by rw [heq, hc])
      exact shapeOk_of_refFree (holdsRef_of_shapeOk this hfree) (set_refFree hfree hv hcs)
    · rw [ite_eq_right heq] at hw
      exact h.shapes hv' t w ht hw

/-! ## Writing back a call's final values -/

/-- What writing back a call's final values needs. This is proof-only evidence. -/
structure WriteOk (g : Ghost) (live : List Nat) (st : State) (vals finals : List Val) : Prop where
  /-- the invariant before the writes -/
  inv : g.Inv live st
  /-- the references the arguments hold point at cells without references -/
  pointsAt : ∀ v ∈ vals, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true
  /-- the final values hold no reference -/
  finals : ∀ f ∈ finals, refFree f = true

theorem WriteOk.set {g : Ghost} {live : List Nat} {st st' : State} {vals finals : List Val}
    (h : WriteOk g live st vals finals) {path : Path} {v : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (hv : refFree v = true)
    (hset : st.set path v = some st') : WriteOk g live st' vals finals := by
  obtain ⟨cell, cell', hc, hcs, -, -, hat⟩ := State.cellAt_set hset
  have hfree' : refFree cell' = true := set_refFree (by simpa [hc] using hcell) hv hcs
  refine ⟨h.inv.setRefFree hcell hv hset, fun w hw x hx => ?_, h.finals⟩
  rw [hat]
  split
  · simp [hfree']
  · exact h.pointsAt w hw x hx

/-- Writing back one final value keeps the invariant. -/
theorem WriteOk.writeArg {g : Ghost} {live : List Nat} {st st' : State} {vals finals : List Val}
    (h : WriteOk g live st vals finals) {v final : Val} (hv : v ∈ vals) (hf : final ∈ finals)
    (hw : st.writeArg v final = some st') : WriteOk g live st' vals finals := by
  unfold State.writeArg at hw
  split at hw
  · exact h.set (h.pointsAt _ hv ⟨[], ⟨_, none⟩⟩ (by simp [held])) (h.finals _ hf) hw
  · rename_i array start len new
    split at hw
    · rename_i elems hget
      split at hw
      · have hcell := h.pointsAt _ hv ⟨[], ⟨array, some (start, len)⟩⟩ (by simp [held])
        refine h.set hcell ?_ hw
        have helems : refFree (.agg elems) = true := by
          unfold State.get at hget
          split at hget
          · rename_i cell hc
            exact get_refFree (by simpa [hc] using hcell) hget
          · cases hget
        have hnew : refFree (.agg new) = true := h.finals _ hf
        have hall := allPointBelow_iff.mp helems
        have hnew' := allPointBelow_iff.mp hnew
        show allPointBelow 0 (elems.take start ++ new ++ elems.drop (start + len)) = true
        refine allPointBelow_iff.mpr fun w hw => ?_
        simp only [List.mem_append] at hw
        rcases hw with (hw | hw) | hw
        · exact hall w (List.mem_of_mem_take hw)
        · exact hnew' w hw
        · exact hall w (List.mem_of_mem_drop hw)
      · cases hw
    · cases hw
  · cases hw

/-- Writing back a call's final values keeps the invariant. -/
theorem WriteOk.writeBack {g : Ghost} {live : List Nat} {vals finals : List Val} :
    ∀ {tys : List Ty} {vs fs : List Val} {st st' : State}, WriteOk g live st vals finals →
      (∀ v ∈ vs, v ∈ vals) → (∀ f ∈ fs, f ∈ finals) → st.writeBack tys vs fs = some st' →
      g.Inv live st'
  | [], [], [], _, _, h, _, _, hw => by simp [State.writeBack] at hw; subst hw; exact h.inv
  | [], [], _ :: _, _, _, _, _, _, hw => by simp [State.writeBack] at hw
  | ty :: tys, v :: vs, fs, st, st', h, hvs, hfs, hw => by
    simp only [State.writeBack] at hw
    split at hw
    · split at hw
      · rename_i final rest
        split at hw
        · rename_i st1 h1
          have h' := h.writeArg (hvs v (by simp)) (hfs final (by simp)) h1
          exact h'.writeBack (fun w hw => hvs w (by simp [hw]))
            (fun f hf => hfs f (by simp [hf])) hw
        · cases hw
      · cases hw
    · exact h.writeBack (fun w hw => hvs w (by simp [hw])) hfs hw
  | [], _ :: _, _, _, _, _, _, _, hw | _ :: _, [], _, _, _, _, _, _, hw => by
    simp [State.writeBack] at hw

/-! ## What a call gives back -/

theorem externFinals_refFree {width : Width} :
    ∀ {params : List ExternParam} {out : List UInt8} {ef : ExternFinals},
      externFinals width params out = some ef → ∀ f ∈ ef.finals, refFree f = true
  | [], _, ef, h => by simp [externFinals] at h; subst h; simp
  | param :: params, out, ef, h => by
    simp only [externFinals] at h
    split at h
    · split at h
      · rename_i final later hf hl
        cases h
        intro f hf'
        simp only [List.mem_cons] at hf'
        rcases hf' with rfl | hf'
        · exact ofBytes_refFree hf
        · exact externFinals_refFree hl f hf'
      · cases h
    · exact externFinals_refFree h

/-- An extern call gives back values without references, because they are decoded from
bytes. -/
theorem callExtern_refFree {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
  -- whatever the parameters, the values come from `externFinals` and `externResult`
  have inner : ∀ (params : List ExternParam) (answer : ExternAnswer) (w : World),
      (match externFinals ctx.width params answer.bytesOut with
        | some written =>
          match externResult ctx.width sig.result answer written.rest with
          | some result => some { result, finals := written.finals, world := w }
          | none => none
        | none => none) = some r →
      refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
    intro params answer w h
    split at h
    · rename_i written hw
      split at h
      · rename_i result hr
        cases h
        refine ⟨?_, externFinals_refFree hw⟩
        unfold externResult at hr
        dsimp only at hr
        split at hr
        · exact ofBytes_refFree hr
        · exact ofBytes_refFree hr
      · cases h
    · cases h
  unfold Ctx.callExtern at h
  cases name <;> dsimp only at h <;> split at h <;> (try split at h) <;>
    first | exact inner _ _ _ h | cases h

/-- A call gives back values without references: a function of the program by `CallsRefFree`,
and an extern call because its values are decoded from bytes. -/
theorem call_refFree {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {passed : List Val} {world : World} {r : CallResult}
    (hcalls : CallsRefFree ctx (.call callee sig args)) (hpassed : ∀ v ∈ passed, refFree v = true)
    (h : ctx.call callee sig passed world = some r) :
    refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
  unfold Ctx.call at h
  split at h
  · rename_i sym
    exact hcalls sym (by simp [Exp.callees]) passed world r hpassed h
  · exact callExtern_refFree h
  · exact callExtern_refFree h

theorem typeOf_call_result {c : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {t : Option Ty} (h : Check.typeOf c (.call callee sig args) = .ok t) : t = some sig.result := by
  simp only [Check.typeOf] at h
  repeat' split at h
  all_goals
    first
    | (obtain ⟨_, h, _⟩ := bind_eq_ok h; exact absurd h throw_ne_ok)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h
       first
       | exact pure_eq_ok h
       | (obtain ⟨_, _, h⟩ := bind_eq_ok h; exact pure_eq_ok h)
       | (obtain ⟨_, h, _⟩ := bind_eq_ok h; exact absurd h throw_ne_ok)
       | exact absurd h throw_ne_ok)
    | exact absurd h throw_ne_ok

/-- The result of a call the types accept holds no reference, because its signature has a word
convention. -/
theorem typeOf_call_free {c : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    (h : ∃ t, Check.typeOf c (.call callee sig args) = .ok t) :
    Lower.Ty.holdsRef sig.result = false := by
  obtain ⟨t, h⟩ := h
  simp only [Check.typeOf] at h
  split at h
  · exact absurd h throw_ne_ok
  · rename_i conv hconv
    simp only [Lower.Convention.ofSig, bind, Except.bind, pure, Except.pure] at hconv
    split at hconv
    · cases hconv
    · split at hconv
      · cases hconv
      · rename_i res hres
        unfold Lower.ResultClass.ofTy at hres
        split at hres
        · cases hres
        · simpa using ‹¬Lower.Ty.holdsRef sig.result = true›

theorem borrowExp_call_nil {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    {callee : Callee} {sig : Sig} {args : List Atom} {t : List Target}
    (h : borrowExp c loans live (.call callee sig args) = .ok t) : t = [] := by
  simp only [borrowExp] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact pure_eq_ok h

/-- The references an argument holds point at cells without references. -/
theorem args_pointAt {g : Ghost} {live : List Nat} {st : State} {width : Width}
    {args : List Atom} {vals : List Val} (h : g.Inv live st)
    (hvals : args.mapM (Atom.eval width st.cells) = some vals) :
    ∀ v ∈ vals, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true := by
  intro v hv x hx
  obtain ⟨a, _, ha⟩ := mem_of_mapM hvals v hv
  cases a with
  | var idx => exact (h.cells v (List.mem_of_getElem? ha)).2 x hx
  | lit ty value =>
    simp only [Atom.eval] at ha
    split at ha <;> cases ha
    simp [held] at hx
  | unit =>
    simp only [Atom.eval] at ha
    cases ha
    simp [held] at hx

/-- Whether a parameter type passes the signature check's rule about references: a reference or
a slice to values without references, or a type without references. -/
def paramTyOk : Ty → Bool
  | .ref _ t | .slice _ t => !Lower.Ty.holdsRef t
  | t@.unit | t@(.scalar _) | t@(.arr ..) | t@(.struct ..) | t@(.enum ..) | t@(.slots ..) =>
    !Lower.Ty.holdsRef t

/-- A parameter type with a word convention passes the rule about references. -/
theorem paramTyOk_of_class {width : Width} {index : Nat} {ty : Ty} {c : Lower.ParamClass}
    (h : Lower.ParamClass.ofTy width index ty = .ok c) : paramTyOk ty = true := by
  unfold Lower.ParamClass.ofTy at h
  split at h
  · rfl
  · rfl
  · split at h
    · cases h
    · rename_i hr; simp only [paramTyOk]; simpa using hr
  · split at h
    · cases h
    · rename_i hr; simp only [paramTyOk]; simpa using hr
  · split at h
    · cases h
    · rename_i hr
      cases ty <;> simp_all [paramTyOk]

/-- Every parameter type of a signature with a word convention passes the rule about
references. -/
theorem paramTyOk_of_classes {width : Width} :
    ∀ {index : Nat} {tys : List Ty} {cs : List Lower.ParamClass},
      Lower.paramClasses width index tys = .ok cs → ∀ ty ∈ tys, paramTyOk ty = true
  | _, [], _, _, ty, hty => by simp at hty
  | index, t :: ts, cs, h, ty, hty => by
    simp only [Lower.paramClasses] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨cs', hcs, _⟩ := bind_eq_ok h
    rcases List.mem_cons.mp hty with rfl | hty
    · exact paramTyOk_of_class hc
    · exact paramTyOk_of_classes hcs ty hty

/-- An atom's value has the shape of its type. -/
theorem shapeOk_atom {g : Ghost} {live : List Nat} {st : State} {width : Width} {a : Atom}
    {t : Ty} {v : Val} (hinv : g.Inv live st) (hty : Check.atomTy g.ctx a = .ok t)
    (hv : a.eval width st.cells = some v) : shapeOk t v = true := by
  cases a with
  | var x =>
    obtain ⟨var, hvar, rfl⟩ := atomTy_var hty
    have hx : x < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
    exact hinv.shapes _ _ v (Ghost.varTy_level hvar) (by rw [cellAt_var hinv.len hx]; exact hv)
  | lit s n =>
    simp only [Check.atomTy] at hty
    simp only [Atom.eval] at hv
    split at hty <;> split at hv <;> cases hty <;> cases hv
    rfl
  | unit => cases hty; cases hv; rfl

theorem mapM_getElem? {f : Atom → Option Val} :
    ∀ {args : List Atom} {vals : List Val}, args.mapM f = some vals →
      ∀ (i : Nat) (v : Val), vals[i]? = some v → ∃ a, args[i]? = some a ∧ f a = some v
  | [], vals, h, i, v, hv => by simp at h; subst h; simp at hv
  | a :: args, vals, h, i, v, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    cases i with
    | zero => simp at hv; subst hv; exact ⟨a, rfl, hw⟩
    | succ i => exact mapM_getElem? hws i v (by simpa using hv)

theorem passArgs_getElem? {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val}, st.passArgs tys vals = some passed →
      ∀ w ∈ passed, ∃ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty ∧ vals[i]? = some v ∧
        st.passArg ty v = some w
  | [], [], passed, h, w, hw => by simp [State.passArgs] at h; subst h; simp at hw
  | ty :: tys, v :: vs, passed, h, w, hw => by
    simp only [State.passArgs] at h
    split at h
    · rename_i here later hh hl
      cases h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨0, ty, v, rfl, rfl, hh⟩
      · obtain ⟨i, t, u, h1, h2, h3⟩ := passArgs_getElem? hl w hw
        exact ⟨i + 1, t, u, by simpa using h1, by simpa using h2, h3⟩
    · cases h
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [State.passArgs] at h

/-- What a call passes, at a good visit of it: a reference for each reference parameter, and
values without references, because the arguments have the shapes of their types, a reference
or slice points into a cell without references, and a parameter of any other type holds
none. -/
theorem Good.callArgs {g : Ghost} {callee : Callee} {sig : Sig} {args : List Atom} {st : State}
    (h : Good g (.call callee sig args) st) (width : Width) :
    ∀ vals, args.mapM (Atom.eval width st.cells) = some vals →
      (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val), sig.params[i]? = some (.ref ex target) →
        vals[i]? = some v → ∃ path, v = .ref path) ∧
      ∀ passed, st.passArgs sig.params vals = some passed → ∀ v ∈ passed, refFree v = true := by
  intro vals hvals
  obtain ⟨t, ht⟩ := h.typed
  obtain ⟨_, htys⟩ := checkArgs_ok (typeOf_call_ok ht)
  have hok : ∀ ty ∈ sig.params, paramTyOk ty = true := by
    simp only [Check.typeOf] at ht
    split at ht
    · exact absurd ht throw_ne_ok
    · rename_i conv hconv
      simp only [Lower.Convention.ofSig, bind, Except.bind] at hconv
      split at hconv
      · cases hconv
      · rename_i cs hcs
        exact paramTyOk_of_classes hcs
  -- each value has the shape of its parameter's type
  have hshape : ∀ (i : Nat) (ty : Ty) (v : Val), sig.params[i]? = some ty → vals[i]? = some v →
      shapeOk ty v = true := by
    intro i ty v hty hv
    obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
    exact shapeOk_atom h.inv (htys (ty, a) (List.mem_iff_getElem?.mpr
      ⟨i, List.getElem?_zip_eq_some.mpr ⟨hty, ha⟩⟩)) hav
  have hpoint := args_pointAt h.inv hvals
  refine ⟨fun i ex target v hty hv => (shapeOk_ref (hshape i _ v hty hv)).2, ?_⟩
  intro passed hp w hw
  obtain ⟨i, ty, v, hty, hv, hpass⟩ := passArgs_getElem? hp w hw
  have hvmem : v ∈ vals := List.mem_of_getElem? hv
  unfold State.passArg at hpass
  split at hpass
  · -- the value at the place a reference names
    rename_i path _
    have := hpoint _ hvmem ⟨[], ⟨path, none⟩⟩ (by simp [held])
    rw [State.get_eq] at hpass
    cases hc : st.cellAt path.root with
    | none => simp [hc] at hpass
    | some c =>
      simp only [hc, Option.bind_some] at hpass
      rw [hc] at this
      exact get_refFree (by simpa using this) hpass
  · -- the elements of a slice
    rename_i array start len _
    have := hpoint _ hvmem ⟨[], ⟨array, some (start, len)⟩⟩ (by simp [held])
    split at hpass
    · rename_i elems helems
      cases hpass
      rw [State.get_eq] at helems
      cases hc : st.cellAt array.root with
      | none => simp [hc] at helems
      | some c =>
        simp only [hc, Option.bind_some] at helems
        rw [hc] at this
        have hall := allPointBelow_iff.mp (get_refFree (by simpa using this) helems)
        exact allPointBelow_iff.mpr fun u hu =>
          hall u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
    · cases hpass
  · cases hpass
  · -- a value of a type without references
    rename_i u _ _ hby
    simp only [Option.some.injEq] at hpass
    subst hpass
    have hs := hshape i ty u hty hv
    have hfree : Lower.Ty.holdsRef ty = false := by
      have := hok ty (List.mem_of_getElem? hty)
      cases ty <;> simp_all [paramTyOk, Ty.isByRef]
    exact refFree_of_shapeOk hfree hs

/-- A call keeps the invariant: it writes back final values without references into cells
without references and gives a result without references. -/
theorem call_keeps (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom) :
    Keeps ctx (.call callee sig args) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => by
    simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood,
    fun out hout => ?_⟩
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := typeOf_call_result ht
  subst ht'
  have hb' := borrowExp_call_nil hb
  subst hb'
  simp only [Exp.eval] at hout
  split at hout
  · rename_i vals hvals
    split at hout
    · rename_i passed hpassed
      split at hout
      · rename_i r hr
        simp only [Option.map_eq_some_iff] at hout
        obtain ⟨st', hwb, rfl⟩ := hout
        obtain ⟨hres, hfin⟩ := call_refFree hcalls
          ((hgood.callArgs ctx.width vals hvals).2 passed hpassed) hr
        have hinv : g.Inv (g.liveAfter ++ usedLevels g.ctx (.call callee sig args)) st' :=
          WriteOk.writeBack ⟨hgood.inv, args_pointAt hgood.inv hvals, hfin⟩
            (fun _ h => h) (fun _ h => h) hwb
        have hinv' : g.Inv (g.liveAfter ++ usedLevels g.ctx (.call callee sig args))
            { st' with world := r.world, steps := st.steps + 1 } := hinv.ofCells rfl
        refine post_normal.mpr ⟨sig.result, [], ht, hb, ?_⟩
        have := hinv'.pushRefFree hres (typeOf_call_free hgood.typed) .local
          (g.liveAfter ++ [g.ctx.vars.length]) (by
            intro x hx hlt
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact List.mem_append_left _ hx
            · omega)
        exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
      · simp at hout
    · simp at hout
  · simp at hout

/-! ## Assignments -/

theorem typeOf_assign {c : Check.Ctx} {p : Place} {rhs : Exp} {tt : Option Ty}
    (h : Check.typeOf c (.assign p rhs) = .ok tt) :
    ∃ t tr, Check.placeTy c p = .ok t ∧ Lower.Ty.holdsRef t = false ∧
      Check.typeOf c rhs = .ok tr ∧ ∀ r, tr = some r → r = t ∧ tt = some .unit := by
  simp only [Check.typeOf] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, h, _⟩ := bind_eq_ok h
    exact absurd h throw_ne_ok
  · rename_i hr
    split at h
    · obtain ⟨_, h, _⟩ := bind_eq_ok h
      exact absurd h throw_ne_ok
    · obtain ⟨tr, htr, h⟩ := bind_eq_ok h
      refine ⟨t, tr, ht, by simpa using hr, htr, fun r hr' => ?_⟩
      subst hr'
      simp only at h
      by_cases heq : (r == t) = true
      · simp only [heq, ↓reduceIte] at h
        exact ⟨eq_of_beq heq, by simpa [pure, Except.pure] using h.symm⟩
      · simp only [heq] at h
        obtain ⟨_, h, _⟩ := bind_eq_ok h
        exact absurd h throw_ne_ok

theorem borrowExp_assign {c : Check.Ctx} {loans : List Loan} {live : List Nat} {p : Place}
    {rhs : Exp} {t : List Target} (h : borrowExp c loans live (.assign p rhs) = .ok t) :
    t = [] ∧ ∃ tr, borrowExp c loans (live ++ placeLevels c p) rhs = .ok tr := by
  simp only [borrowExp] at h
  obtain ⟨tr, htr, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact ⟨pure_eq_ok h, tr, htr⟩

/-- An assignment keeps the invariant when its right side does: the right side's value is of a
type without references, so it holds none, and writing it only removes references. -/
theorem assign_keeps (ctx : Ctx) (p : Place) (rhs : Exp) (hkr : Keeps ctx rhs) :
    Keeps ctx (.assign p rhs) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  have hcr : CallsRefFree ctx rhs :=
    callsRefFree_of_sub (fun s hs => by simpa [Exp.callees] using hs) hcalls
  obtain ⟨tt, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨t, tr, hpt, hfree, htr, hsame⟩ := typeOf_assign ht
  obtain ⟨rfl, xr, hxr⟩ := borrowExp_assign hb
  -- the right side runs with the variables of the place live after it
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ placeLevels g.ctx p }
  have hgoodR : CVisit.good ⟨⟨rhs, st.tick⟩, ga⟩ = true := by
    refine good_iff.mpr ⟨(hgood.inv.tick.mono ?_).withLive _, ⟨tr, htr⟩, ⟨xr, ?_⟩⟩
    · intro x hx
      simp only [ga, usedLevels, List.mem_append] at hx ⊢
      rcases hx with (h | h) | h <;> simp [h]
    · show borrowExp g.borrowCtx g.loans (g.liveAfter ++ placeLevels g.ctx p) rhs = _
      rw [placeLevels_congr (c := g.borrowCtx) (c' := g.ctx) rfl] at hxr
      exact hxr
  obtain ⟨hvis, hpost⟩ := hkr ga st.tick hcr hgoodR
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · exact hvis cv hcv
  · simp only [Exp.eval] at hout
    split at hout
    · rename_i v st' hev
      obtain ⟨ty, tgs, htyR, _, hinv⟩ := post_normal.mp (hpost _ hev)
      obtain ⟨rfl, rfl⟩ := hsame ty (by rw [htr] at htyR; cases htyR; rfl)
      -- the value holds no reference, because its type holds none
      have hlen' : st'.cells.length = g.base + g.ctx.vars.length := by
        have := hinv.len
        simp [State.push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, ga] at this
        omega
      have hc : (st'.push v).cellAt (g.base + g.ctx.vars.length) = some v := by
        simp [cellAt_push, hlen']
      have hv : refFree v = true :=
        refFree_of_shapeOk hfree (hinv.shapes g.ctx.vars.length ty v
          (Ghost.varTy_value_top ga ty tgs) hc)
      have hpop : ga.Inv (ga.liveAfter ++ [g.ctx.vars.length]) st' :=
        Ghost.inv_pop (g := ga) (ty := ty) (binder := .local)
          (extra := tgs.map (⟨g.ctx.vars.length, ·⟩)) (by simp; intros; rfl)
          (fun l hl => (hgood.inv.scope l hl).1) hinv
      have hst' : g.Inv g.liveAfter st' :=
        (hpop.mono (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))).ofWithLive
      split at hout
      · rename_i path _
        simp only [Option.map_eq_some_iff] at hout
        obtain ⟨st'', hset, rfl⟩ := hout
        -- the assigned place lies in a cell without references, because its type holds none
        have hcell := (resolve_placeAt hst' hpt ‹_›).cell hfree
        have hinv'' := hst'.setRefFree hcell hv hset
        refine post_normal.mpr ⟨.unit, [], ht, hb, ?_⟩
        have := hinv''.pushRefFree (v := .unit) rfl (ty := .unit) rfl .local
          (g.liveAfter ++ [g.ctx.vars.length]) (by
            intro x hx hlt
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hx
            · omega)
        exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
      · simp at hout
    · rename_i sig st' hne hev
      cases hout
      have hnorm : ∀ v, sig ≠ .normal v := fun v h => hne v (by subst h; rfl)
      have := hpost _ hev
      rw [post_exit hnorm] at this ⊢
      exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono (fun x hx => by
        simp only [ga, List.mem_append]; exact .inl hx)).ofWithLive
    · simp at hout

end Millipede.Borrow.NoAlias
