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
theorem encode_refFree (width : Width) :
    ∀ (ty : Ty) (v : Val) (bytes : List UInt8), ty.encode width v = some bytes → refFree v = true
  | .unit, v, _, h | .scalar _, v, _, h => by cases v <;> simp [Ty.encode] at h; rfl
  | .arr elem _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    obtain ⟨_, chunks, hchunks, _⟩ := h
    refine allPointBelow_of_forall fun x hx => ?_
    obtain ⟨c, hc⟩ := mapM_some_mem hchunks x hx
    exact encode_refFree width elem x c hc
  | .struct fields _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    obtain ⟨enc, henc, _⟩ := h
    exact encodeFields_refFree width fields _ 0 enc henc
  | .enum payloads _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    obtain ⟨_, enc, henc, _⟩ := h
    exact (encodeAt_refFree width payloads _ _ enc henc :)
  | .ref _ _, _, _, h | .slice _ _, _, _, h => by simp [Ty.encode] at h
  | .slots elem _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    obtain ⟨_, chunks, hchunks, _⟩ := h
    refine allPointBelow_of_forall fun x hx => ?_
    obtain ⟨c, hc⟩ := mapM_some_mem hchunks x hx
    unfold Layout.slotCellBytes at hc
    split at hc <;> (try simp only [Option.map_eq_some_iff, reduceCtorEq] at hc)
    · rfl
    · exact (encode_refFree width elem _ _ hc.choose_spec.1 :)
theorem encodeFields_refFree (width : Width) :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      fields.encodeFields width vs offset = some bytes → allPointBelow 0 vs = true
  | .nil, vs, _, _, h => by cases vs <;> simp [TyList.encodeFields] at h; rfl
  | .cons _ _, [], _, _, h => by simp [TyList.encodeFields] at h
  | .cons t ts, v :: rest, offset, _, h => by
    simp only [TyList.encodeFields] at h
    split at h <;> (try simp only [reduceCtorEq] at h)
    simp only [allPointBelow, Bool.and_eq_true]
    exact ⟨encode_refFree width t v _ ‹_›, encodeFields_refFree width ts rest _ _ ‹_›⟩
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
  split at h <;> (try split at h) <;> cases h
  exact encode_refFree width ty _ bytes ‹_›

theorem externFinals_refFree {width : Width} :
    ∀ {params : List ExternParam} {out : List UInt8} {ef : ExternFinals},
      externFinals width params out = some ef → ∀ f ∈ ef.finals, refFree f = true
  | [], _, ef, h => by simp [externFinals] at h; subst h; simp
  | param :: params, out, ef, h => by
    simp only [externFinals] at h
    split at h
    · split at h <;> cases h
      exact List.forall_mem_cons.mpr ⟨ofBytes_refFree ‹_›, externFinals_refFree ‹_›⟩
    · exact externFinals_refFree h

theorem callExtern_refFree {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
  unfold Ctx.callExtern at h
  cases name <;> dsimp only at h <;> repeat' split at h
  all_goals try cases h
  all_goals refine ⟨?_, externFinals_refFree ‹_›⟩
  all_goals
    have hr := ‹externResult _ _ _ _ = some _›
    simp only [externResult] at hr
    split at hr <;> exact ofBytes_refFree hr

theorem heldElems_set_sublist {elem elem' : Val} (hsub : (held elem').Sublist (held elem)) :
    ∀ (elems : List Val) (k j : Nat), elems[k]? = some elem →
      (heldElems j (elems.set k elem')).Sublist (heldElems j elems)
  | [], _, _, h => by simp at h
  | e :: es, 0, j, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact (hsub.map _).append (List.Sublist.refl _)
  | e :: es, k + 1, j, h =>
    (List.Sublist.refl _).append (heldElems_set_sublist hsub es k (j + 1) (by simpa using h))

/-- Writing a value without references keeps only references the cell held. -/
theorem held_set_sublist {new : Val} (hnew : refFree new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val}, cell.set sel new = some c →
      (held c).Sublist (held cell)
  | _, [], _, h => by simp_all [Val.set, held_of_refFree]
  | .agg elems, k :: rest, c, h => by
    simp only [Val.set] at h
    split at h <;> (try split at h) <;> cases h
    exact heldElems_set_sublist (held_set_sublist hnew ‹_›) elems k 0 ‹_›
  | .unit, _ :: _, _, h | .scalar .., _ :: _, _, h | .enum .., _ :: _, _, h
  | .ref _, _ :: _, _, h | .slice .., _ :: _, _, h => by simp [Val.set] at h

theorem heldApart_sublist {l l' : List Held} (hsub : l'.Sublist l) (h : heldApart l = true) :
    heldApart l' = true := by
  induction hsub with
  | slnil => rfl
  | cons a _ ih => simp_all [heldApart]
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

/-- Writing a value without references into a cell without references leaves none. -/
theorem set_refFree {cell new c : Val} {sel : List Nat} (hc : refFree cell = true)
    (hn : refFree new = true) (h : cell.set sel new = some c) : refFree c = true :=
  pointsBelow_of_held fun x hx => by
    simpa [held_of_refFree _ hc] using (held_set_sublist hn h).subset hx

/-- How writing a value without references into a cell without references changes the store:
each cell keeps its value, or held no reference and still holds none, and keeps only references
it held. This is proof-only evidence. -/
structure SetFree (st st' : State) : Prop where
  /-- the store keeps its size -/
  len : st'.cells.length = st.cells.length
  /-- each cell keeps its value, or held no reference and holds none, and keeps only references
  it held -/
  cell : ∀ lvl w', st'.cellAt lvl = some w' → ∃ w, st.cellAt lvl = some w ∧
    (held w').Sublist (held w) ∧ (w' = w ∨ refFree w = true ∧ refFree w' = true)

theorem State.setFree {st st' : State} {path : Path} {v : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (hv : refFree v = true)
    (h : st.set path v = some st') : SetFree st st' := by
  unfold State.set at h
  split at h <;> (try split at h) <;> cases h
  rename_i cell hc _ cell' hset
  have hlt : path.root < st.cells.length := by unfold State.cellAt at hc; split at hc <;> simp_all
  refine ⟨by simp, fun lvl w' hw' => ?_⟩
  by_cases hl : lvl = path.root
  · subst hl
    simp only [State.cellAt, List.length_set, hlt, ↓reduceIte] at hw'
    rw [List.getElem?_set_self (by omega)] at hw'
    cases hw'
    rw [hc] at hcell ⊢
    exact ⟨cell, rfl, held_set_sublist hv hset, .inr ⟨by simpa using hcell,
      set_refFree (by simpa using hcell) hv hset⟩⟩
  · refine ⟨w', ?_, List.Sublist.refl _, .inl rfl⟩
    unfold State.cellAt at hw' ⊢
    simp only [List.length_set] at hw'
    split at hw' <;> try cases hw'
    rw [List.getElem?_set_ne (by omega)] at hw'
    simp [*]

theorem SetFree.freeAt {st st' : State} (h : SetFree st st') {lvl : Nat}
    (hl : (st.cellAt lvl).all refFree = true) : (st'.cellAt lvl).all refFree = true := by
  cases hw' : st'.cellAt lvl with
  | none => rfl
  | some w' =>
    obtain ⟨w, hw, -, hfree⟩ := h.cell lvl w' hw'
    rcases hfree with rfl | ⟨-, hfree⟩ <;> simp_all

/-- Writing a value without references at a path keeps the invariant, because it only removes
references from the cell it writes. -/
theorem Ghost.Inv.setRefFree {g : Ghost} {live : List Nat} {st st' : State} {path : Path}
    {v : Val} (h : g.Inv live st) (hcell : (st.cellAt path.root).all refFree = true)
    (hv : refFree v = true) (hset : st.set path v = some st') : g.Inv live st' := by
  have hs := State.setFree hcell hv hset
  -- the variables hold only references they held
  have hheld : ∀ a ∈ g.heldAt st', a ∈ g.heldAt st := by
    intro a ha
    simp only [Ghost.heldAt, List.mem_flatMap] at ha ⊢
    obtain ⟨h', hh', ha⟩ := ha
    refine ⟨h', hh', ?_⟩
    split at ha
    · obtain ⟨w, hw, hsub, -⟩ := hs.cell _ _ ‹_›
      simp only [hw, List.mem_map] at ha ⊢
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨x, hsub.subset hx, rfl⟩
    · simp at ha
  refine ⟨hs.len ▸ h.len, ?_, fun lvl hl => hs.freeAt (h.targets lvl hl), fun w' hw' => ?_,
    fun hv' t w' ht hw' => ?_, h.scope, fun a ha => h.covered a (hheld a ha),
    fun a ha b hb => h.pairs a (hheld a ha) b (hheld b hb)⟩
  · have hd := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl
    cases hw' : st'.cellAt lvl with
    | none => rfl
    | some w' =>
      obtain ⟨w, hw, hsub, -⟩ := hs.cell _ _ hw'
      have := hd lvl (by have := hs.len; omega)
      rw [hw] at this
      exact pointsBelow_of_held fun x hx => held_root_lt w this x (hsub.subset hx)
  · obtain ⟨lvl, -, hc⟩ := State.mem_cells hw'
    obtain ⟨w, hw, hsub, -⟩ := hs.cell _ _ hc
    obtain ⟨ha, hp⟩ := h.cells w (State.cellAt_mem hw)
    exact ⟨heldApart_sublist hsub ha, fun x hx => hs.freeAt (hp x (hsub.subset hx))⟩
  · -- a written cell held no reference, so its variable's type holds none
    obtain ⟨w, hw, -, hfree⟩ := hs.cell _ _ hw'
    have := h.shapes hv' t w ht hw
    rcases hfree with rfl | ⟨hfree, hfree'⟩
    · exact this
    · exact shapeOk_of_refFree (holdsRef_of_shapeOk this hfree) hfree'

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
    (hset : st.set path v = some st') : WriteOk g live st' vals finals :=
  ⟨h.inv.setRefFree hcell hv hset,
    fun w hw x hx => (State.setFree hcell hv hset).freeAt (h.pointsAt w hw x hx), h.finals⟩

/-- Writing back one final value keeps the invariant. -/
theorem WriteOk.writeArg {g : Ghost} {live : List Nat} {st st' : State} {vals finals : List Val}
    (h : WriteOk g live st vals finals) {v final : Val} (hv : v ∈ vals) (hf : final ∈ finals)
    (hw : st.writeArg v final = some st') : WriteOk g live st' vals finals := by
  unfold State.writeArg at hw
  split at hw
  · exact h.set (h.pointsAt _ hv _ (List.Mem.head _)) (h.finals _ hf) hw
  · split at hw <;> (try split at hw) <;> try cases hw
    -- the slice's array gets new elements without references among its old ones
    have hcell := h.pointsAt _ hv _ (List.Mem.head _)
    refine h.set hcell ?_ hw
    refine allPointBelow_iff.mpr fun w hw => ?_
    have hall := State.get_refFree hcell ‹_›
    replace hall := allPointBelow_iff.mp hall
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · exact hall w (List.mem_of_mem_take hw)
    · exact allPointBelow_iff.mp (h.finals _ hf) w hw
    · exact hall w (List.mem_of_mem_drop hw)
  · cases hw

/-- Writing back a call's final values keeps the invariant. -/
theorem WriteOk.writeBack {g : Ghost} {live : List Nat} {vals finals : List Val} :
    ∀ {tys : List Ty} {vs fs : List Val} {st st' : State}, WriteOk g live st vals finals →
      (∀ v ∈ vs, v ∈ vals) → (∀ f ∈ fs, f ∈ finals) → st.writeBack tys vs fs = some st' →
      g.Inv live st'
  | [], [], [], _, _, h, _, _, hw => by simp [State.writeBack] at hw; subst hw; exact h.inv
  | ty :: tys, v :: vs, fs, st, st', h, hvs, hfs, hw => by
    simp only [State.writeBack] at hw
    split at hw
    · split at hw <;> (try split at hw) <;> try cases hw
      exact (h.writeArg (hvs v (.head _)) (hfs _ (.head _)) ‹_›).writeBack
        (fun w hw => hvs w (by simp [hw])) (fun f hf => hfs f (by simp [hf])) hw
    · exact h.writeBack (fun w hw => hvs w (by simp [hw])) hfs hw
  | [], [], _ :: _, _, _, _, _, _, hw | [], _ :: _, _, _, _, _, _, _, hw
  | _ :: _, [], _, _, _, _, _, _, hw => by simp [State.writeBack] at hw

/-! ## What a call gives back -/

/-- A call gives back values without references: a function of the program by `CallsRefFree`,
and an extern call because its values are decoded from bytes. -/
theorem call_refFree {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {passed : List Val} {world : World} {r : CallResult}
    (hcalls : CallsRefFree ctx (.call callee sig args)) (hpassed : ∀ v ∈ passed, refFree v = true)
    (h : ctx.call callee sig passed world = some r) :
    refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
  unfold Ctx.call at h
  split at h
  · exact hcalls _ (by simp [Exp.callees]) passed world r hpassed h
  all_goals exact callExtern_refFree h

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

/-- A call the types accept has a signature with a word convention. -/
theorem typeOf_call_conv {c : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {t : Option Ty} (h : Check.typeOf c (.call callee sig args) = .ok t) :
    ∃ conv, Lower.Convention.ofSig c.width sig = .ok conv := by
  simp only [Check.typeOf] at h
  split at h
  · exact absurd h throw_ne_ok
  · exact ⟨_, ‹_›⟩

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
  | _ => simp only [Atom.eval] at ha; (try split at ha) <;> cases ha <;> simp [held] at hx

/-- Whether a parameter type passes the signature check's rule about references: a reference or
a slice to values without references, or a type without references. -/
def paramTyOk : Ty → Bool
  | .ref _ t | .slice _ t => !Lower.Ty.holdsRef t
  | t@.unit | t@(.scalar _) | t@(.arr ..) | t@(.struct ..) | t@(.enum ..) | t@(.slots ..) =>
    !Lower.Ty.holdsRef t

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
    · unfold Lower.ParamClass.ofTy at hc
      split at hc <;> (try split at hc) <;> (try cases hc) <;>
        first | rfl | (simp_all [paramTyOk]; done) | (cases ty <;> simp_all [paramTyOk])
    · exact paramTyOk_of_classes hcs ty hty

/-- A signature with a word convention has parameter types that pass the rule about references
and a result without references. -/
theorem ofSig_ok {width : Width} {sig : Sig} {conv : Lower.Convention}
    (h : Lower.Convention.ofSig width sig = .ok conv) :
    (∀ ty ∈ sig.params, paramTyOk ty = true) ∧ Lower.Ty.holdsRef sig.result = false := by
  simp only [Lower.Convention.ofSig, bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  refine ⟨paramTyOk_of_classes ‹_›, ?_⟩
  rename_i hres
  unfold Lower.ResultClass.ofTy at hres
  split at hres <;> simp_all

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
    split at h <;> cases h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨0, ty, v, rfl, rfl, ‹_›⟩
    · obtain ⟨i, t, u, h1, h2, h3⟩ := passArgs_getElem? ‹_› w hw
      exact ⟨i + 1, t, u, by simpa using h1, by simpa using h2, h3⟩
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
  -- each value has the shape of its parameter's type
  have hshape : ∀ (i : Nat) (ty : Ty) (v : Val), sig.params[i]? = some ty → vals[i]? = some v →
      shapeOk ty v = true := by
    intro i ty v hty hv
    obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
    exact shapeOk_atom h.inv (htys (ty, a) (List.mem_iff_getElem?.mpr
      ⟨i, List.getElem?_zip_eq_some.mpr ⟨hty, ha⟩⟩)) hav
  refine ⟨fun i ex target v hty hv => (shapeOk_ref (hshape i _ v hty hv)).2, ?_⟩
  intro passed hp w hw
  obtain ⟨i, ty, v, hty, hv, hpass⟩ := passArgs_getElem? hp w hw
  have hpoint := args_pointAt h.inv hvals v (List.mem_of_getElem? hv)
  unfold State.passArg at hpass
  split at hpass
  · -- the value at the place a reference names
    exact State.get_refFree (hpoint _ (List.Mem.head _)) hpass
  · -- the elements of a slice
    split at hpass <;> cases hpass
    have hall := State.get_refFree (hpoint _ (List.Mem.head _)) ‹_›
    exact allPointBelow_iff.mpr fun u hu =>
      allPointBelow_iff.mp hall u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  · cases hpass
  · -- a value of a type without references
    cases hpass
    have := (ofSig_ok (typeOf_call_conv ht).choose_spec).1 ty (List.mem_of_getElem? hty)
    exact refFree_of_shapeOk (by cases ty <;> simp_all [paramTyOk, Ty.isByRef])
      (hshape i ty _ hty hv)

/-- The levels live after a value is pushed, below the value's own, are those live before. -/
theorem mem_live_push {live : List Nat} {n x : Nat} (hx : x ∈ live ++ [n]) (hlt : x < n) :
    x ∈ live := by
  simp only [List.mem_append, List.mem_singleton] at hx
  exact hx.resolve_right (by omega)

/-- A call keeps the invariant: it writes back final values without references into cells
without references and gives a result without references. -/
theorem call_keeps (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom) :
    Keeps ctx (.call callee sig args) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain rfl := typeOf_call_result ht
  obtain rfl := borrowExp_call_nil hb
  simp only [Exp.eval] at hout
  split at hout <;> try simp at hout
  rename_i vals hvals
  split at hout <;> try simp at hout
  rename_i passed hpassed
  split at hout <;> try simp at hout
  rename_i r hr
  obtain ⟨st', hwb, rfl⟩ := hout
  obtain ⟨hres, hfin⟩ := call_refFree hcalls
    ((hgood.callArgs ctx.width vals hvals).2 passed hpassed) hr
  have hinv := WriteOk.writeBack ⟨hgood.inv, args_pointAt hgood.inv hvals, hfin⟩
    (fun _ h => h) (fun _ h => h) hwb
  refine post_normal.mpr ⟨sig.result, [], ht, hb, ?_⟩
  have := (hinv.ofCells (st' := { st' with world := r.world, steps := st.steps + 1 })
    rfl).pushRefFree hres (ofSig_ok (typeOf_call_conv ht).choose_spec).2 .local
    (g.liveAfter ++ [g.ctx.vars.length]) fun x hx hlt => List.mem_append_left _ (mem_live_push hx hlt)
  exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl

/-! ## Assignments -/

theorem typeOf_assign {c : Check.Ctx} {p : Place} {rhs : Exp} {tt : Option Ty}
    (h : Check.typeOf c (.assign p rhs) = .ok tt) :
    ∃ t tr, Check.placeTy c p = .ok t ∧ Lower.Ty.holdsRef t = false ∧
      Check.typeOf c rhs = .ok tr ∧ ∀ r, tr = some r → r = t ∧ tt = some .unit := by
  simp only [Check.typeOf] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  split at h
  · exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok
  split at h
  · exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok
  rename_i hr _
  obtain ⟨tr, htr, h⟩ := bind_eq_ok h
  refine ⟨t, tr, ht, by simpa using hr, htr, fun r hr' => ?_⟩
  subst hr'
  simp only at h
  by_cases heq : (r == t) = true
  · simp only [heq, ↓reduceIte] at h
    exact ⟨eq_of_beq heq, by simpa [pure, Except.pure] using h.symm⟩
  · simp only [heq] at h
    exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok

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
  have hgoodR : CVisit.good ⟨⟨rhs, st.tick⟩, ga⟩ = true :=
    good_iff.mpr ⟨(hgood.inv.tick.mono fun x hx => by simp_all [ga, usedLevels]).withLive _,
      ⟨tr, htr⟩, ⟨xr, by rwa [placeLevels_congr (c := g.borrowCtx) (c' := g.ctx) rfl] at hxr⟩⟩
  obtain ⟨hvis, hpost⟩ := hkr ga st.tick hcr hgoodR
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · exact hvis cv hcv
  simp only [Exp.eval] at hout
  split at hout
  · rename_i v st' hev
    obtain ⟨ty, tgs, htyR, _, hinv⟩ := post_normal.mp (hpost _ hev)
    obtain ⟨rfl, rfl⟩ := hsame ty (by rw [htr] at htyR; cases htyR; rfl)
    -- the value holds no reference, because its type holds none
    have hlen' : st'.cells.length = g.base + g.ctx.vars.length := by
      have := hinv.len
      simp [State.push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, ga] at this
      omega
    have hv : refFree v = true := refFree_of_shapeOk hfree (hinv.shapes g.ctx.vars.length ty v
      (Ghost.varTy_value_top ga ty tgs)
      (by simp [cellAt_push, hlen', Ghost.value, Ghost.pushed, Ghost.pushVar, ga]))
    have hst' : g.Inv g.liveAfter st' :=
      ((Ghost.inv_pop (g := ga) (ty := ty) (binder := .local)
        (extra := tgs.map (⟨g.ctx.vars.length, ·⟩)) (by simp; intros; rfl)
        (fun l hl => (hgood.inv.scope l hl).1) hinv).mono
        (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))).ofWithLive
    split at hout <;> try simp at hout
    obtain ⟨st'', hset, rfl⟩ := hout
    -- the assigned place lies in a cell without references, because its type holds none
    have := (hst'.setRefFree ((resolve_placeAt hst' hpt ‹_›).cell hfree) hv hset).pushRefFree
      (v := .unit) rfl (ty := .unit) rfl .local (g.liveAfter ++ [g.ctx.vars.length])
      fun x hx hlt => mem_live_push hx hlt
    exact post_normal.mpr ⟨.unit, [], ht, hb,
      Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl⟩
  · rename_i sig st' hne hev
    cases hout
    have hnorm : ∀ v, sig ≠ .normal v := fun v h => hne v (by subst h; rfl)
    have := hpost _ hev
    rw [post_exit hnorm] at this ⊢
    exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono (fun x hx => by
      simp only [ga, List.mem_append]; exact .inl hx)).ofWithLive
  · simp at hout

end Millipede.Borrow.NoAlias
