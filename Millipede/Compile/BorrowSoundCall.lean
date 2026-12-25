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

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Encoded values hold no reference -/

/-- The values a map over a list succeeds on hold no reference when every value it succeeds on
holds none. -/
private theorem allPointBelow_of_mapM {α : Type} {f : Val → Option α}
    (hf : ∀ v c, f v = some c → refFree v = true) :
    ∀ {vs : List Val} {out : List α}, vs.mapM f = some out → allPointBelow 0 vs = true
  | [], _, _ => rfl
  | v :: vs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, _, hcs, _⟩ := h
    exact Bool.and_eq_true _ _ |>.mpr ⟨hf v c hc, allPointBelow_of_mapM hf hcs⟩

mutual
public theorem encode_refFree (width : Width) :
    ∀ (ty : Ty) (v : Val) (bytes : List UInt8), ty.encode width v = some bytes → refFree v = true
  | .unit, v, _, h | .scalar _, v, _, h => by
    cases v <;> simp [Ty.encode] at h; rfl
  | .arr elem _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    exact allPointBelow_of_mapM (encode_refFree width elem) h.2.choose_spec.1
  | .struct fields _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    exact encodeFields_refFree width fields _ 0 _ h.choose_spec.1
  | .enum payloads _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    exact (encodeAt_refFree width payloads _ _ _ h.2.choose_spec.1 :)
  | .ref _ _, _, _, h | .slice _ _, _, _, h => by simp [Ty.encode] at h
  | .slots elem _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    refine allPointBelow_of_mapM (fun x c hc => ?_) h.2.choose_spec.1
    unfold Layout.slotCellBytes at hc; split at hc
    · rfl
    · exact (encode_refFree width elem _ _ (Option.map_eq_some_iff.mp hc).choose_spec.1 :)
    · cases hc
private theorem encodeFields_refFree (width : Width) :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      fields.encodeFields width vs offset = some bytes → allPointBelow 0 vs = true
  | .nil, vs, _, _, h => by
    cases vs <;> simp [TyList.encodeFields] at h; rfl
  | .cons _ _, [], _, _, h => by simp [TyList.encodeFields] at h
  | .cons t ts, v :: rest, offset, _, h => by
    simp only [TyList.encodeFields] at h; split at h <;> (try simp only [reduceCtorEq] at h)
    exact
      Bool.and_eq_true _ _ |>.mpr
        ⟨encode_refFree width t v _ ‹_›, encodeFields_refFree width ts rest _ _ ‹_›⟩
private theorem encodeAt_refFree (width : Width) :
    ∀ (payloads : TyList) (tag : Nat) (v : Val) (bytes : List UInt8),
      payloads.encodeAt width tag v = some bytes → refFree v = true
  | .nil, _, _, _, h => by simp [TyList.encodeAt] at h
  | .cons t _, 0, v, bytes, h => encode_refFree width t v bytes h
  | .cons _ ts, k + 1, v, bytes, h => encodeAt_refFree width ts k v bytes h
end

private theorem ofBytes_refFree {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (h : ty.ofBytes? width bytes = some v) : refFree v = true := by
  unfold Ty.ofBytes? at h; split at h <;> (try split at h) <;> cases h;
  exact encode_refFree width ty _ bytes ‹_›

private theorem externFinals_refFree {width : Width} :
    ∀ {params : List ExternParam} {out : List UInt8} {ef : ExternFinals},
      externFinals width params out = some ef → ∀ f ∈ ef.finals, refFree f = true
  | [], _, _, h => by
    simp [externFinals] at h; subst h; simp
  | _ :: _, _, _, h => by
    simp only [externFinals] at h; split at h
    · split at h <;> cases h;
      exact List.forall_mem_cons.mpr ⟨ofBytes_refFree ‹_›, externFinals_refFree ‹_›⟩
    · exact externFinals_refFree h

public theorem callExtern_refFree {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
  unfold Ctx.callExtern at h; cases name <;> dsimp only at h <;> repeat' split at h
  all_goals try cases h
  all_goals
    refine ⟨?_, externFinals_refFree ‹_›⟩
    have hr := ‹externResult _ _ _ _ = some _›
    simp only [externResult] at hr; split at hr <;> exact ofBytes_refFree hr

private theorem heldElems_set_sublist {elem elem' : Val} (hsub : (held elem').Sublist (held elem)) :
    ∀ (elems : List Val) (k j : Nat),
      elems[k]? = some elem → (heldElems j (elems.set k elem')).Sublist (heldElems j elems)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => Option.some.inj h ▸ (hsub.map _).append (.refl _)
  | _ :: es, k + 1, j, h =>
    (List.Sublist.refl _).append (heldElems_set_sublist hsub es k (j + 1) (by simpa using h))

/-- Writing a value without references keeps only references the cell held. -/
public theorem held_set_sublist {new : Val} (hnew : refFree new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val},
      cell.set sel new = some c → (held c).Sublist (held cell)
  | _, [], _, h => by simp_all [Val.set, held_of_refFree]
  | .agg elems, k :: _, _, h => by
    simp only [Val.set] at h; split at h <;> (try split at h) <;> cases h
    exact heldElems_set_sublist (held_set_sublist hnew ‹_›) elems k 0 ‹_›
  | .unit, _ :: _, _, h | .scalar .., _ :: _, _, h | .enum .., _ :: _, _, h | .ref _, _ :: _, _, h |
    .slice .., _ :: _, _, h => by simp [Val.set] at h

private theorem heldApart_sublist {l l' : List Held} (hsub : l'.Sublist l) (h : heldApart l = true) :
    heldApart l' = true := by
  induction hsub with
  | slnil => rfl
  | cons _ _ ih => simp_all [heldApart]
  | cons_cons _ hs ih =>
    simp_all [heldApart]; exact fun x hx => h.1 x (hs.subset hx)

/-- How writing a value without references into a cell without references changes the store:
each cell keeps its value, or held no reference and still holds none, and keeps only references
it held. This is proof-only evidence. -/
private structure SetFree (st st' : State) : Prop where
  /-- the store keeps its size -/
  len : st'.cells.length = st.cells.length
  /-- each cell keeps its value, or held no reference and holds none, and keeps only references
  it held -/
  cell :
    ∀ lvl w',
      st'.cellAt lvl = some w' →
        ∃ w,
          st.cellAt lvl = some w ∧
            (held w').Sublist (held w) ∧ (w' = w ∨ refFree w = true ∧ refFree w' = true)

private theorem State.setFree {st st' : State} {path : Path} {v : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (hv : refFree v = true)
    (h : st.set path v = some st') : SetFree st st' := by
  unfold State.set at h; split at h <;> (try split at h) <;> cases h
  rename_i cell hc _ cell' hset
  have hlt : path.root < st.cells.length := by
    unfold State.cellAt at hc; split at hc <;> simp_all
  refine ⟨by simp, fun lvl w' hw' => ?_⟩; by_cases hl : lvl = path.root
  · subst hl; simp only [State.cellAt, List.length_set, hlt, ite_true] at hw'
    rw [List.getElem?_set_self (by omega)] at hw'; cases hw'; rw [hc] at hcell ⊢
    have hfree : refFree cell = true := by simpa using hcell
    exact
      ⟨cell, rfl, held_set_sublist hv hset,
        .inr
          ⟨hfree,
            pointsBelow_of_held fun x hx => by
              simpa [held_of_refFree _ hfree] using (held_set_sublist hv hset).subset hx⟩⟩
  · refine ⟨w', ?_, List.Sublist.refl _, .inl rfl⟩
    simp only [State.cellAt, List.length_set] at hw' ⊢; split at hw'
    · rw [List.getElem?_set_ne (by omega)] at hw'; simp [‹lvl < st.cells.length›, hw']
    · cases hw'

private theorem SetFree.freeAt {st st' : State} (h : SetFree st st') {lvl : Nat}
    (hl : (st.cellAt lvl).all refFree = true) : (st'.cellAt lvl).all refFree = true := by
  rcases hw' : st'.cellAt lvl with _ | w'; · rfl
  obtain ⟨_, _, _, hfree⟩ := h.cell lvl w' hw'; rcases hfree with rfl | ⟨-, hf⟩ <;> simp_all

/-- Writing a value without references at a path keeps the invariant, because it only removes
references from the cell it writes. -/
private theorem Ghost.Inv.setRefFree {g : Ghost} {live : List Nat} {st st' : State} {path : Path} {v : Val}
    (h : g.Inv live st) (hcell : (st.cellAt path.root).all refFree = true) (hv : refFree v = true)
    (hset : st.set path v = some st') : g.Inv live st' := by
  have hs := State.setFree hcell hv hset
  have hheld : ∀ a ∈ g.heldAt st', a ∈ g.heldAt st := fun ⟨h', x⟩ ha => by
    simp only [Ghost.heldAt, List.mem_flatMap] at ha ⊢
    obtain ⟨_, hh', ha⟩ := ha; split at ha <;> simp only [List.mem_map, List.not_mem_nil] at ha
    obtain ⟨w, hw, hsub, -⟩ := hs.cell _ _ ‹_›; obtain ⟨y, hy, e⟩ := ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact
      ⟨_, hh', by
        simp only [hw, List.mem_map]; exact ⟨y, hsub.subset hy, rfl⟩⟩
  refine
    ⟨hs.len ▸ h.len, ?_, fun lvl hl => hs.freeAt (h.targets lvl hl), fun w' hw' => ?_,
      fun hv' t w' ht hw' => ?_, h.scope, fun a ha => h.covered a (hheld a ha), fun a ha b hb =>
      h.pairs a (hheld a ha) b (hheld b hb)⟩
  · have hd := h.down; simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl; rcases hw' : st'.cellAt lvl with _ | w'; · rfl
    obtain ⟨w, hw, hsub, -⟩ := hs.cell _ _ hw'
    exact
      pointsBelow_of_held fun x hx =>
        held_root_lt w (by simpa [hw] using hd lvl (hs.len ▸ hl)) x (hsub.subset hx)
  · obtain ⟨_, -, hc⟩ := State.mem_cells hw'; obtain ⟨w, hw, hsub, -⟩ := hs.cell _ _ hc
    obtain ⟨ha, hp⟩ := h.cells w (State.cellAt_mem hw)
    exact ⟨heldApart_sublist hsub ha, fun x hx => hs.freeAt (hp x (hsub.subset hx))⟩
  · obtain ⟨w, hw, -, hfree⟩ := hs.cell _ _ hw'; have := h.shapes hv' t w ht hw
    exact hfree.elim (· ▸ this) fun hf => shapeOk_of_refFree (holdsRef_of_shapeOk this hf.1) hf.2

/-! ## Writing back a call's final values -/

/-- What writing back a call's final values needs. This is proof-only evidence. -/
public structure WriteOk (g : Ghost) (live : List Nat) (st : State) (vals finals : List Val) : Prop where
  /-- the invariant before the writes -/
  inv : g.Inv live st
  /-- the references the arguments hold point at cells without references -/
  pointsAt : ∀ v ∈ vals, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true
  /-- the final values hold no reference -/
  finals : ∀ f ∈ finals, refFree f = true

public theorem WriteOk.set {g : Ghost} {live : List Nat} {st st' : State} {vals finals : List Val}
    (h : WriteOk g live st vals finals) {path : Path} {v : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (hv : refFree v = true)
    (hset : st.set path v = some st') : WriteOk g live st' vals finals :=
  ⟨h.inv.setRefFree hcell hv hset, fun w hw x hx =>
    (State.setFree hcell hv hset).freeAt (h.pointsAt w hw x hx), h.finals⟩

/-- Writing back one final value keeps the invariant. -/
public theorem WriteOk.writeArg {g : Ghost} {live : List Nat} {st st' : State} {vals finals : List Val}
    (h : WriteOk g live st vals finals) {v final : Val} (hv : v ∈ vals) (hf : final ∈ finals)
    (hw : st.writeArg v final = some st') : WriteOk g live st' vals finals := by
  unfold State.writeArg at hw; split at hw
  · exact h.set (h.pointsAt _ hv _ (List.Mem.head _)) (h.finals _ hf) hw
  · split at hw <;> (try split at hw) <;> try cases hw
    have hcell := h.pointsAt _ hv _ (List.Mem.head _); refine h.set hcell ?_ hw
    have hall := State.get_refFree hcell ‹_›; have hnew := h.finals _ hf
    simp only [refFree, pointsBelow, allPointBelow_iff, List.mem_append] at hall hnew ⊢
    rintro x ((hx | hx) | hx)
    · exact hall x (List.mem_of_mem_take hx)
    · exact hnew x hx
    · exact hall x (List.mem_of_mem_drop hx)
  · cases hw

/-- Writing back a call's final values keeps the invariant. -/
public theorem WriteOk.writeBack {g : Ghost} {live : List Nat} {vals finals : List Val} :
    ∀ {tys : List Ty} {vs fs : List Val} {st st' : State},
      WriteOk g live st vals finals →
        (∀ v ∈ vs, v ∈ vals) →
        (∀ f ∈ fs, f ∈ finals) → st.writeBack tys vs fs = some st' → g.Inv live st'
  | [], [], [], _, _, h, _, _, hw => by
    simp [State.writeBack] at hw; subst hw; exact h.inv
  | _ :: _, v :: _, _, _, _, h, hvs, hfs, hw => by
    simp only [State.writeBack] at hw; split at hw
    · split at hw <;> (try split at hw) <;> try cases hw
      exact
        (h.writeArg (hvs v (.head _)) (hfs _ (.head _)) ‹_›).writeBack
          (fun _ hw => hvs _ (.tail _ hw)) (fun _ hf => hfs _ (.tail _ hf)) hw
    · exact h.writeBack (fun _ hw => hvs _ (.tail _ hw)) hfs hw
  | [], [], _ :: _, _, _, _, _, _, hw | [], _ :: _, _, _, _, _, _, _, hw | _ :: _, [], _, _, _, _,
    _, _, hw => by simp [State.writeBack] at hw

/-! ## What a call gives back -/

/-- A call the types accept has its signature's result type, and its signature has a word
convention. -/
private theorem typeOf_call {c : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf c (.call callee sig args) = .ok t) :
    t = some sig.result ∧ ∃ conv, Lower.Convention.ofSig c.width sig = .ok conv := by
  simp only [Check.typeOf] at h; split at h; · exact absurd h throw_ne_ok
  refine ⟨?_, _, ‹_›⟩
  cases callee <;> dsimp only at h <;>
    repeat'
      first
      | exact pure_eq_ok (bind_unit_ok h)
      | exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok
      | split at h

/-- The references an argument holds point at cells without references. -/
private theorem args_pointAt {g : Ghost} {live : List Nat} {st : State} {width : Width} {args : List Atom}
    {vals : List Val} (h : g.Inv live st)
    (hvals : args.mapM (Atom.eval width st.cells) = some vals) :
    ∀ v ∈ vals, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true := by
  intro v hv x hx; obtain ⟨a, _, ha⟩ := mem_of_mapM hvals v hv;
  cases a with
  | var _ => exact (h.cells v (List.mem_of_getElem? ha)).2 x hx
  | _ =>
    simp only [Atom.eval] at ha; (try split at ha) <;> cases ha <;> simp [held] at hx

/-- Whether a parameter type passes the signature check's rule about references: a reference or
a slice to values without references, or a type without references. -/
@[expose] public def paramTyOk : Ty → Bool
  | .ref _ t | .slice _ t => !Lower.Ty.holdsRef t
  | t@.unit | t@(.scalar _) | t@(.arr ..) | t@(.struct ..) | t@(.enum ..) | t@(.slots ..) =>
    !Lower.Ty.holdsRef t

/-- Every parameter type of a signature with a word convention passes the rule about
references. -/
private theorem paramTyOk_of_classes {width : Width} :
    ∀ {index : Nat} {tys : List Ty} {cs : List Lower.ParamClass},
      Lower.paramClasses width index tys = .ok cs → ∀ ty ∈ tys, paramTyOk ty = true
  | _, [], _, _, _, hty => by cases hty
  | _, t :: _, _, h, ty, hty => by
    simp only [Lower.paramClasses] at h
    obtain ⟨_, hc, h⟩ := bind_eq_ok h; obtain ⟨_, hcs, _⟩ := bind_eq_ok h
    rcases List.mem_cons.mp hty with rfl | hty
    · cases ty <;> simp only [Lower.ParamClass.ofTy] at hc <;> (try split at hc) <;>
        (try split at hc) <;>
        cases hc <;>
        first
        | rfl
        | simp_all [paramTyOk]
    · exact paramTyOk_of_classes hcs ty hty

/-- A signature with a word convention has parameter types that pass the rule about references
and a result without references. -/
public theorem ofSig_ok {width : Width} {sig : Sig} {conv : Lower.Convention}
    (h : Lower.Convention.ofSig width sig = .ok conv) :
    (∀ ty ∈ sig.params, paramTyOk ty = true) ∧ Lower.Ty.holdsRef sig.result = false := by
  simp only [Lower.Convention.ofSig, bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  refine ⟨paramTyOk_of_classes ‹_›, ?_⟩
  rename_i hres; unfold Lower.ResultClass.ofTy at hres; split at hres <;> simp_all

/-- An atom's value has the shape of its type. -/
public theorem shapeOk_atom {g : Ghost} {live : List Nat} {st : State} {width : Width} {a : Atom} {t : Ty}
    {v : Val} (hinv : g.Inv live st) (hty : Check.atomTy g.ctx a = .ok t)
    (hv : a.eval width st.cells = some v) : shapeOk t v = true := by
  cases a with
  | var _ =>
    obtain ⟨_, hvar, rfl⟩ := atomTy_var hty;
    exact
      hinv.shapes _ _ v (Ghost.varTy_level hvar)
        (by rwa [cellAt_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1])
  | _ =>
    simp only [Check.atomTy, Atom.eval] at hty hv
    (try split at hty) <;> (try split at hv) <;> cases hty <;> cases hv <;> rfl

public theorem mapM_getElem? {f : Atom → Option Val} :
    ∀ {args : List Atom} {vals : List Val},
      args.mapM f = some vals →
        ∀ (i : Nat) (v : Val), vals[i]? = some v → ∃ a, args[i]? = some a ∧ f a = some v
  | [], _, h, _, _, hv => by
    cases h; cases hv
  | a :: _, _, h, i, v, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, hw, _, hws, rfl⟩ := h
    rcases i with _ | i
    · exact ⟨a, rfl, Option.some.inj hv ▸ hw⟩
    · exact mapM_getElem? hws i v hv

public theorem passArgs_getElem? {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed →
        ∀ w ∈ passed,
          ∃ (i : Nat) (ty : Ty) (v : Val),
            tys[i]? = some ty ∧ vals[i]? = some v ∧ st.passArg ty v = some w
  | [], [], _, h, _, hw => by
    cases h; cases hw
  | ty :: _, v :: _, _, h, w, hw => by
    simp only [State.passArgs] at h; split at h <;> cases h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨0, ty, v, rfl, rfl, ‹_›⟩
    · obtain ⟨i, t, u, h1, h2, h3⟩ := passArgs_getElem? ‹_› w hw; exact ⟨i + 1, t, u, h1, h2, h3⟩
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [State.passArgs] at h

/-- What a call passes, at a good visit of it: a reference for each reference parameter, a
slice for each slice parameter, and values without references, because the arguments have the shapes of their types, a reference
or slice points into a cell without references, and a parameter of any other type holds
none. -/
public theorem Good.callArgs {g : Ghost} {callee : Callee} {sig : Sig} {args : List Atom} {st : State}
    (h : Good g (.call callee sig args) st) (width : Width) :
    ∀ vals,
      args.mapM (Atom.eval width st.cells) = some vals →
        (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val),
            sig.params[i]? = some (.ref ex target) → vals[i]? = some v → ∃ path, v = .ref path) ∧
          (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val),
            sig.params[i]? = some (.slice ex target) →
              vals[i]? = some v → ∃ array start len, v = .slice array start len) ∧
          ∀ passed, st.passArgs sig.params vals = some passed → ∀ v ∈ passed, refFree v = true := by
  intro vals hvals; obtain ⟨t, ht⟩ := h.typed; obtain ⟨_, htys⟩ := checkArgs_ok (typeOf_call_ok ht)
  have hshape : ∀ {i ty v}, sig.params[i]? = some ty → vals[i]? = some v → shapeOk ty v = true :=
    fun {i ty v} hty hv => by
    obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
    exact
      shapeOk_atom h.inv
        (htys (ty, a) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hty, ha⟩⟩)) hav
  refine
    ⟨fun _ _ _ _ hty hv => (shapeOk_ref (hshape hty hv)).2, fun _ _ _ _ hty hv =>
      (shapeOk_slice (hshape hty hv)).2, fun _ hp w hw => ?_⟩
  obtain ⟨i, ty, v, hty, hv, hpass⟩ := passArgs_getElem? hp w hw
  have hpoint := args_pointAt h.inv hvals v (List.mem_of_getElem? hv)
  unfold State.passArg at hpass; split at hpass
  · exact State.get_refFree (hpoint _ (List.Mem.head _)) hpass
  · split at hpass <;> cases hpass; have hall := State.get_refFree (hpoint _ (List.Mem.head _)) ‹_›
    exact
      allPointBelow_iff.mpr fun u hu =>
        allPointBelow_iff.mp hall u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  · cases hpass
  · cases hpass
    have hp := (ofSig_ok (typeOf_call ht).2.choose_spec).1 ty (List.mem_of_getElem? hty)
    exact refFree_of_shapeOk (by cases ty <;> simp_all [paramTyOk, Ty.isByRef]) (hshape hty hv)

/-- The levels live after a value is pushed, below the value's own, are those live before. -/
private theorem mem_live_push {live : List Nat} {n x : Nat} (hx : x ∈ live ++ [n]) (hlt : x < n) :
    x ∈ live :=
  (List.mem_append.mp hx).resolve_right
    (by
      simp; omega)

/-- A call keeps the invariant: it writes back final values without references into cells
without references and gives a result without references. -/
public theorem call_keeps (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom) :
    Keeps ctx (.call callee sig args) := by
  intro g st hcalls hgood; have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_singleton] at hcv; subst hcv; exact good_iff.mpr hgood
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain rfl := (typeOf_call ht).1
  obtain rfl : targets = [] := by
    simp only [borrowExp] at hb; obtain ⟨_, _, hb⟩ := bind_eq_ok hb;
    exact pure_eq_ok (bind_eq_ok hb).choose_spec.2
  simp only [Exp.eval] at hout
  (split at hout <;> try contradiction); rename_i vals hvals
  (split at hout <;> try contradiction); rename_i passed hpassed
  (split at hout <;> try contradiction); rename_i r hr
  obtain ⟨st', hwb, rfl⟩ := Option.map_eq_some_iff.mp hout
  obtain ⟨hres, hfin⟩ : refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
    unfold Ctx.call at hr; split at hr
    · exact
        hcalls _ (by simp [Exp.callees]) passed _ r
          ((hgood.callArgs ctx.width vals hvals).2.2 passed hpassed) hr
    all_goals exact callExtern_refFree hr
  have hinv :=
    WriteOk.writeBack ⟨hgood.inv, args_pointAt hgood.inv hvals, hfin⟩ (fun _ h => h) (fun _ h => h)
      hwb
  exact
    (hinv.ofCells (st' :=
          { st' with
            world := r.world, steps := st.steps + 1 })
          rfl).postRefFree
      ht hb hres (ofSig_ok (typeOf_call ht).2.choose_spec).2 fun _ => List.mem_append_left _

/-! ## Assignments -/

private theorem typeOf_assign {c : Check.Ctx} {p : Place} {rhs : Exp} {tt : Option Ty}
    (h : Check.typeOf c (.assign p rhs) = .ok tt) :
    ∃ t tr,
      Check.placeTy c p = .ok t ∧
        Lower.Ty.holdsRef t = false ∧
        Check.typeOf c rhs = .ok tr ∧ ∀ r, tr = some r → r = t ∧ tt = some .unit := by
  simp only [Check.typeOf] at h; obtain ⟨t, ht, h⟩ := bind_eq_ok (bind_unit_ok h)
  repeat' (split at h <;> try exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok)
  obtain ⟨tr, htr, h⟩ := bind_eq_ok h
  refine ⟨t, tr, ht, by simpa using ‹¬Lower.Ty.holdsRef t = true›, htr, fun r hr' => ?_⟩
  subst hr'; simp only at h; split at h
  · exact ⟨eq_of_beq ‹_›, by simpa [pure, Except.pure] using h.symm⟩
  · exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok

/-- An assignment keeps the invariant when its right side does: the right side's value is of a
type without references, so it holds none, and writing it only removes references. -/
public theorem assign_keeps (ctx : Ctx) (p : Place) (rhs : Exp) (hkr : Keeps ctx rhs) :
    Keeps ctx (.assign p rhs) := by
  intro g st hcalls hgood; have hgood := good_iff.mp hgood
  obtain ⟨tt, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨t, tr, hpt, hfree, htr, hsame⟩ := typeOf_assign ht
  obtain ⟨xr, hxr, hb'⟩ := bind_eq_ok (by simpa only [borrowExp] using hb)
  obtain rfl : targets = [] := by
    obtain ⟨_, _, hb'⟩ := bind_eq_ok hb'; exact pure_eq_ok (bind_eq_ok hb').choose_spec.2
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ placeLevels g.ctx p }
  obtain ⟨hvis, hpost⟩ :=
    hkr ga st.tick (fun s hs => hcalls s (by simp [Exp.callees, hs]))
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by simp_all [ga, usedLevels]).withLive _, ⟨tr, htr⟩,
          ⟨xr, by rwa [placeLevels_congr (c := g.borrowCtx) (c' := g.ctx) rfl] at hxr⟩⟩)
  refine
    ⟨fun cv hcv =>
      (List.mem_cons.mp (by simpa only [cvisits] using hcv)).elim
        (by
          rintro rfl; exact good_iff.mpr hgood)
        (hvis cv),
      fun out hout => ?_⟩
  simp only [Exp.eval] at hout; split at hout
  · rename_i v st' hev; obtain ⟨ty, tgs, htyR, _, hinv⟩ := post_normal.mp (hpost _ hev)
    obtain ⟨rfl, rfl⟩ :=
      hsame ty
        (by
          rw [htr] at htyR; cases htyR; rfl)
    have hlen' : st'.cells.length = g.base + g.ctx.vars.length := by
      have := hinv.len
      simp [State.push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, ga] at this; omega
    have hv : refFree v = true :=
      refFree_of_shapeOk hfree
        (hinv.shapes g.ctx.vars.length ty v (Ghost.varTy_value_top ga ty tgs)
          (by simp [cellAt_push, hlen', Ghost.value, Ghost.pushed, Ghost.pushVar, ga]))
    have hst' : g.Inv g.liveAfter st' :=
      ((hinv.popValue (g := ga) (fun l hl => (hgood.inv.scope l hl).1)).mono fun _ hx =>
          List.mem_append_left _ (List.mem_append_left _ hx)).ofWithLive
    split at hout <;> try contradiction
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp hout
    exact
      (hst'.setRefFree ((resolve_placeAt hst' hpt ‹_›).cell hfree) hv hset).postRefFree ht hb rfl
        rfl fun _ => id
  · rename_i sig st' hne hev; cases hout
    have := hpost _ hev;
    rw [post_exit fun v h =>
        hne v
          (by
            subst h; rfl)] at this ⊢
    exact
      Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono fun _ => List.mem_append_left _).ofWithLive
  · cases hout

end Millipede.Borrow.NoAlias
