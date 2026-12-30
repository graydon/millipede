module

public import Millipede.Compile.BorrowSoundPlace

/-!
# Calls and assignments keep the invariant

A call writes back the final values of its exclusive arguments and gives a result, and none of
these holds a reference: a function of the program gives back none by the premise
`CallsRefFree`, and an extern call's values are decoded from bytes, which hold none because
`encode_refFree` proves that a value with an encoding holds no reference. The places written are
those the exclusive arguments' references name, which lie in cells without references, so the
writes induce a `CellMorph` (`State.set_cellMorph`) and preserve `Ghost.Inv` via
`Ghost.Inv.of_cellMorph`. `call_keeps` proves that a call keeps the invariant from these facts.

An assignment writes a value of a type without references, which holds none by the invariant.
`assign_keeps` proves that an assignment keeps the invariant when its right side does.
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
  | _ :: _, [], h => by grind [mapM_option_length h]
  | v :: _, c :: _, h =>
    let ⟨hv, hvs⟩ := mapM_option_cons_inv.mp h
    Bool.and_eq_true _ _ |>.mpr ⟨hf v c hv, allPointBelow_of_mapM hf hvs⟩

mutual
/-- Any value that encodes to bytes holds no reference. -/
public theorem encode_refFree (width : Width) :
    ∀ (ty : Ty) (v : Val) (bytes : List UInt8), ty.encode width v = some bytes → refFree v = true
  | .unit, v, _, h | .scalar _, v, _, h => by cases v <;> simp_all [Ty.encode, refFree, pointsBelow]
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
    unfold Layout.slotCellBytes at hc
    split at hc
    · rfl
    · exact (encode_refFree width elem _ _ (Option.map_eq_some_iff.mp hc).choose_spec.1 :)
    · cases hc
/-- Every field value in an encoded struct holds no reference. -/
private theorem encodeFields_refFree (width : Width) :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      fields.encodeFields width vs offset = some bytes → allPointBelow 0 vs = true
  | .nil, vs, _, _, h => by cases vs <;> simp_all [TyList.encodeFields, allPointBelow]
  | .cons _ _, [], _, _, h => by simp [TyList.encodeFields] at h
  | .cons t ts, v :: rest, _, _, h => by
    simp only [TyList.encodeFields] at h
    split at h <;> (try simp only [reduceCtorEq] at h)
    exact
      Bool.and_eq_true _ _ |>.mpr
        ⟨encode_refFree width t v _ ‹_›, encodeFields_refFree width ts rest _ _ ‹_›⟩
/-- An encoded enum payload holds no reference. -/
private theorem encodeAt_refFree (width : Width) :
    ∀ (payloads : TyList) (tag : Nat) (v : Val) (bytes : List UInt8),
      payloads.encodeAt width tag v = some bytes → refFree v = true
  | .nil, _, _, _, h => by simp [TyList.encodeAt] at h
  | .cons t _, 0, v, bytes, h => encode_refFree width t v bytes h
  | .cons _ ts, k + 1, v, bytes, h => encodeAt_refFree width ts k v bytes h
end

/-- A value decoded from bytes holds no reference. -/
private theorem ofBytes_refFree {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (h : ty.ofBytes? width bytes = some v) : refFree v = true := by
  unfold Ty.ofBytes? at h
  split at h <;> (try split at h) <;> cases h
  exact encode_refFree width ty _ bytes ‹_›

/-- Every final value decoded for an extern call holds no reference. -/
private theorem externFinals_refFree {width : Width} :
    ∀ {params : List ExternParam} {out : List UInt8} {ef : ExternFinals},
      externFinals width params out = some ef → ∀ f ∈ ef.finals, refFree f = true
  | [], _, _, h => by grind [externFinals]
  | _ :: _, _, _, h => by
    simp only [externFinals] at h
    split at h
    · split at h <;> cases h
      exact List.forall_mem_cons.mpr ⟨ofBytes_refFree ‹_›, externFinals_refFree ‹_›⟩
    · exact externFinals_refFree h

/-- Inputs to an external call in Core. This is data. -/
public structure ExternCall where
  /-- evaluation context -/
  ctx : Ctx
  /-- external call target -/
  name : ExternName
  /-- call signature -/
  sig : Sig
  /-- argument values passed to the external call -/
  passed : List Val
  /-- world state at the call -/
  world : World

/-- An extern call returns a reference-free result and reference-free final values. -/
public theorem callExtern_refFree (call : ExternCall) {r : CallResult}
    (h : call.ctx.callExtern call.name call.sig call.passed call.world = some r) :
    refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
  unfold Ctx.callExtern at h
  cases hname : call.name <;> rw [hname] at h <;> dsimp only at h <;> repeat' split at h
  all_goals try cases h
  all_goals
    have hr := ‹externResult call.ctx.width _ _ _ = some _›
    simp only [externResult] at hr
    exact ⟨by split at hr <;> exact ofBytes_refFree hr, externFinals_refFree ‹_›⟩

/-- Replacing one list element with a sublist of its held references yields a sublist of
`heldElems`. -/
private theorem heldElems_set_sublist {elem elem' : Val} (hsub : (held elem').Sublist (held elem)) :
    ∀ (elems : List Val) (k j : Nat),
      elems[k]? = some elem → (heldElems j (elems.set k elem')).Sublist (heldElems j elems)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by
    rw [Option.some.inj h]
    exact (hsub.map _).append (.refl _)
  | _ :: es, k + 1, j, h =>
    (List.Sublist.refl _).append (heldElems_set_sublist hsub es k (j + 1) (by simpa using h))

/-- Writing a value without references keeps only references the cell held. -/
public theorem held_set_sublist {new : Val} (hnew : refFree new = true) :
    ∀ {cell : Val} {sel : List Nat} {c : Val},
      cell.set sel new = some c → (held c).Sublist (held cell)
  | _, [], _, h => by simp_all [Val.set, held_of_refFree]
  | .agg elems, k :: _, _, h => by
    simp only [Val.set] at h
    split at h <;> (try split at h) <;> cases h
    exact heldElems_set_sublist (held_set_sublist hnew ‹_›) elems k 0 ‹_›
  | .unit, _ :: _, _, h | .scalar .., _ :: _, _, h | .enum .., _ :: _, _, h | .ref _, _ :: _, _, h |
    .slice .., _ :: _, _, h => by simp [Val.set] at h

/-- Writing a reference-free value into a reference-free cell induces a `CellMorph`. -/
private theorem State.set_cellMorph {st st' : State} {path : Path} {val : Val}
    (hcell : (st.cellAt path.root).all refFree = true) (hval : refFree val = true)
    (hset : st.set path val = some st') : CellMorph st st' := by
  unfold State.set at hset
  split at hset <;> (try split at hset) <;> cases hset
  rename_i cell hc _ cell' hvs
  have hlt : path.root < st.cells.length := by
    unfold State.cellAt at hc
    split at hc <;> simp_all
  refine ⟨by simp, fun lvl w' hw' => ?_⟩
  by_cases hl : lvl = path.root
  · subst hl
    simp only [State.cellAt, List.length_set, hlt, ite_true,
      List.getElem?_set_self (show st.cells.length - 1 - path.root < st.cells.length by omega),
      Option.some.injEq] at hw'
    subst hw'
    have hfree : refFree cell = true := by simpa [hc] using hcell
    exact
      ⟨cell, hc,
        .inr
          ⟨hfree,
            pointsBelow_of_held fun x hx => by
              simpa [held_of_refFree _ hfree] using (held_set_sublist hval hvs).subset hx⟩⟩
  · refine ⟨w', ?_, .inl rfl⟩
    simp only [State.cellAt, List.length_set] at hw' ⊢
    split at hw'
    · rw [List.getElem?_set_ne (by omega)] at hw'
      simp [‹lvl < st.cells.length›, hw']
    · cases hw'

/-! ## Writing back a call's final values -/

/-- Writing back one reference-free final value through a reference or slice pointing into a
reference-free cell induces a `CellMorph`. -/
private theorem writeArg_cellMorph {st st' : State} {v final : Val}
    (hpoint : ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true)
    (hfin : refFree final = true) (hw : st.writeArg v final = some st') : CellMorph st st' := by
  unfold State.writeArg at hw
  split at hw
  · exact State.set_cellMorph (hpoint _ (.head _)) hfin hw
  · split at hw <;> (try split at hw) <;> try cases hw
    have hcell := hpoint _ (.head _)
    refine State.set_cellMorph hcell ?_ hw
    have hall := State.get_refFree hcell ‹_›
    simp only [refFree, pointsBelow, allPointBelow_iff, List.mem_append] at hall hfin ⊢
    grind [List.mem_of_mem_take, List.mem_of_mem_drop]
  · cases hw

/-- Ghost state paired with its live variable set for `writeBack_inv`. This is data. -/
private structure LiveGhost where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- live variable levels -/
  live : List Nat

/-- Proof-only evidence that writing back reference-free final values `fs` through argument
values `vs` starts from a valid invariant state `st`. -/
private structure WriteBackOk (lg : LiveGhost) (vs fs : List Val) (st : State) : Prop where
  /-- the ghost invariant holds in `st` -/
  inv : lg.ghost.Inv lg.live st
  /-- every reference held by an argument points into a reference-free cell -/
  pointAt : ∀ v ∈ vs, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true
  /-- every final value written back holds no reference -/
  finFree : ∀ f ∈ fs, refFree f = true

/-- Writing back a call's reference-free final values preserves `Ghost.Inv`. -/
private theorem writeBack_inv {lg : LiveGhost} :
    ∀ {tys : List Ty} {vs fs : List Val} {st st' : State},
      WriteBackOk lg vs fs st → st.writeBack tys vs fs = some st' → lg.ghost.Inv lg.live st'
  | [], [], [], _, _, ok, hw => by
    simp only [State.writeBack, Option.some.injEq] at hw
    subst hw
    exact ok.inv
  | _ :: _, v :: _, _, _, _, ok, hw => by
    simp only [State.writeBack] at hw
    split at hw
    · split at hw <;> (try split at hw) <;> try cases hw
      rename_i st'' _
      have hm := writeArg_cellMorph (ok.pointAt v (.head _)) (ok.finFree _ (.head _)) ‹_›
      refine
        writeBack_inv
          ⟨ok.inv.of_cellMorph hm, fun u hu x hx => ?_, fun _ hf => ok.finFree _ (.tail _ hf)⟩ hw
      rcases hw' : st''.cellAt x.span.path.root with _ | w'
      · rfl
      obtain ⟨w, hw0, rfl | ⟨-, hf⟩⟩ := hm.cell _ w' hw'
      · simpa [hw0] using ok.pointAt u (.tail _ hu) x hx
      · simpa using hf
    · exact writeBack_inv ⟨ok.inv, fun _ hu => ok.pointAt _ (.tail _ hu), ok.finFree⟩ hw
  | [], [], _ :: _, _, _, _, hw | [], _ :: _, _, _, _, _, hw | _ :: _, [], _, _, _, _, hw => by
    simp [State.writeBack] at hw

/-! ## What a call gives back -/

/-- A call the types accept has its signature's result type, and its signature has a word
convention. -/
private theorem typeOf_call {c : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {t : Option Ty} (h : Check.typeOf c (.call callee sig args) = .ok t) :
    t = some sig.result ∧ ∃ conv, Lower.Convention.ofSig c.width sig = .ok conv := by
  simp only [Check.typeOf] at h
  split at h
  · exact absurd h throw_ne_ok
  refine ⟨?_, _, ‹_›⟩
  cases callee <;> dsimp only at h <;>
    repeat'
      first
      | exact pure_eq_ok (bind_unit_ok h)
      | exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok
      | split at h

/-- The references an argument holds point at cells without references. -/
private theorem args_pointAt {st : State} {width : Width} {args : List Atom} {vals : List Val}
    (hcells :
      ∀ v ∈ st.cells,
        heldApart (held v) = true ∧ ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true)
    (hvals : args.mapM (Atom.eval width st.cells) = some vals) :
    ∀ v ∈ vals, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true := by
  intro v hv x hx
  obtain ⟨a, _, ha⟩ := mem_of_mapM hvals v hv
  cases a with
  | var _ => exact (hcells v (List.mem_of_getElem? ha)).2 x hx
  | _ =>
    simp only [Atom.eval] at ha
    (try split at ha) <;> cases ha <;> simp [held] at hx

/-- Whether a parameter type passes the signature check's rule about references: a reference or
a slice to values without references, or a type without references. -/
@[expose]
public def paramTyOk : Ty → Bool
  | .ref _ t | .slice _ t => !Lower.Ty.holdsRef t
  | t@.unit | t@(.scalar _) | t@(.arr ..) | t@(.struct ..) | t@(.enum ..) | t@(.slots ..) =>
    !Lower.Ty.holdsRef t

/-- Every parameter type of a signature with a word convention passes the rule about
references. -/
private theorem paramTyOk_of_classes {width : Width} :
    ∀ {index : Nat} {tys : List Ty} {cs : List Lower.ParamClass},
      Lower.paramClasses width index tys = .ok cs → ∀ ty ∈ tys, paramTyOk ty = true
  | _, [], _, _, _, hty => by cases hty
  | _, _ :: _, _, h, ty, hty => by
    obtain ⟨_, hc, h⟩ := bind_eq_ok (by simpa only [Lower.paramClasses] using h)
    obtain ⟨_, hcs, _⟩ := bind_eq_ok h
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
  obtain ⟨_, hps, h⟩ := bind_eq_ok (by simpa only [Lower.Convention.ofSig] using h)
  obtain ⟨_, hres, _⟩ := bind_eq_ok h
  unfold Lower.ResultClass.ofTy at hres
  exact ⟨paramTyOk_of_classes hps, by split at hres <;> simp_all⟩

/-- Looking up index `i` in the output of `args.mapM f` yields the corresponding atom in `args`. -/
public theorem mapM_getElem? {f : Atom → Option Val} :
    ∀ {args : List Atom} {vals : List Val},
      args.mapM f = some vals →
        ∀ (i : Nat) (v : Val), vals[i]? = some v → ∃ a, args[i]? = some a ∧ f a = some v :=
  fun h _ _ hv => mapM_option_getElem? h hv

/-- Proof-only evidence that value `w` passed to a callee originates from parameter `i` of type
`ty` and argument value `v`. -/
public structure PassedArg (st : State) (tys : List Ty) (vals : List Val) (w : Val) (i : Nat)
    (ty : Ty) (v : Val) : Prop where
  /-- parameter `i` has type `ty` -/
  tyAt : tys[i]? = some ty
  /-- argument `i` has value `v` -/
  valAt : vals[i]? = some v
  /-- passing `v` for parameter type `ty` yields `w` -/
  passed : st.passArg ty v = some w

/-- Any element on the right of a `Forall₂` comes from a matching index on the left. -/
private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {b : β} :
    ∀ {xs : List α} {ys : List β},
      Forall₂ R xs ys → b ∈ ys → ∃ (i : Nat) (a : α), xs[i]? = some a ∧ R a b
  | _, _, .nil, hb => by cases hb
  | _, _, .cons h1 hrest, hb =>
    (List.mem_cons.mp hb).elim (fun he => ⟨0, _, rfl, by rwa [he]⟩) fun hb =>
      let ⟨i, a, hm⟩ := forall₂_mem_right hrest hb
      ⟨i + 1, a, hm⟩

/-- Every value in the result of `State.passArgs` comes from some parameter index `i`, parameter
type `ty`, and evaluated argument value `v`. -/
public theorem passArgs_getElem? {st : State} {tys : List Ty} {vals passed : List Val}
    (h : st.passArgs tys vals = some passed) :
    ∀ w ∈ passed, ∃ (i : Nat) (ty : Ty) (v : Val), PassedArg st tys vals w i ty v := by
  intro w hw
  have ⟨hfa, _⟩ := State.passArgs_iff_forall₂.mp h
  obtain ⟨i, p, hmem⟩ := forall₂_mem_right hfa hw
  obtain ⟨hty, hv⟩ := List.getElem?_zip_eq_some.mp hmem.1
  exact ⟨i, p.1, p.2, ⟨hty, hv, hmem.2⟩⟩

/-- A call expression's callee, signature, and arguments. This is data. -/
public structure CallExp where
  /-- the called function or extern -/
  callee : Callee
  /-- the callee's signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom

/-- The Core call expression built from a `CallExp`. -/
@[expose]
public def CallExp.toExp (c : CallExp) : Exp :=
  .call c.callee c.sig c.args

/-- What a call passes, at a good visit of it: a reference for each reference parameter, a
slice for each slice parameter, and values without references, because the arguments have the
shapes of their types, a reference or slice points into a cell without references, and a
parameter of any other type holds none. -/
public theorem Good.callArgs {g : Ghost} {call : CallExp} {st : State} (h : Good g call.toExp st)
    (width : Width) :
    ∀ vals,
      call.args.mapM (Atom.eval width st.cells) = some vals →
        (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val),
            call.sig.params[i]? = some (.ref ex target) →
              vals[i]? = some v → ∃ path, v = .ref path) ∧
          (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val),
            call.sig.params[i]? = some (.slice ex target) →
              vals[i]? = some v → ∃ array start len, v = .slice array start len) ∧
          ∀ passed,
            st.passArgs call.sig.params vals = some passed → ∀ v ∈ passed, refFree v = true := by
  intro vals hvals
  obtain ⟨t, ht⟩ := h.typed
  obtain ⟨_, htys⟩ := checkArgs_ok (typeOf_call_ok ht)
  have hshape :
    ∀ {i : Nat} {ty : Ty} {v : Val},
      call.sig.params[i]? = some ty → vals[i]? = some v → shapeOk ty v = true := by
    intro i ty v hty hv
    obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
    exact
      shapeOk_atom
        ⟨g, g.liveAfter ++ usedLevels g.ctx (.call call.callee call.sig call.args), st, width, a,
          ty, v⟩
        h.inv
        (htys (ty, a) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hty, ha⟩⟩)) hav
  refine
    ⟨fun _i _ex _target _v hty hv => (shapeOk_ref (hshape hty hv)).2,
      fun _i _ex _target _v hty hv => (shapeOk_slice (hshape hty hv)).2, fun _ hp w hw => ?_⟩
  obtain ⟨i, harg⟩ := passArgs_getElem? hp w hw
  obtain ⟨ty, v, parg⟩ := harg
  have hpoint := args_pointAt h.inv.cells hvals v (List.mem_of_getElem? parg.valAt)
  have hpass := parg.passed
  unfold State.passArg at hpass
  split at hpass
  · exact State.get_refFree (hpoint _ (.head _)) hpass
  · split at hpass <;> cases hpass
    have hall := State.get_refFree (hpoint _ (.head _)) ‹_›
    exact
      allPointBelow_iff.mpr fun u hu =>
        allPointBelow_iff.mp hall u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  · cases hpass
  · cases hpass
    have hp := (ofSig_ok (typeOf_call ht).2.choose_spec).1 ty (List.mem_of_getElem? parg.tyAt)
    exact
      refFree_of_shapeOk (by cases ty <;> simp_all [paramTyOk, Ty.isByRef])
        (hshape (i := i) parg.tyAt parg.valAt)

/-- A call keeps the invariant: it writes back final values without references into cells
without references and gives a result without references. -/
public theorem call_keeps (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom) :
    Keeps ctx (.call callee sig args) := by
  refine keeps_one (fun _ _ => rfl) fun g st out hcalls hgood hout => ?_
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain rfl := (typeOf_call ht).1
  obtain rfl : targets = [] :=
    pure_eq_ok (bind_unit_ok (bind_unit_ok (by simpa only [borrowExp] using hb)))
  simp only [Exp.eval] at hout
  (split at hout <;> try contradiction)
  rename_i vals hvals
  (split at hout <;> try contradiction)
  rename_i passed hpassed
  (split at hout <;> try contradiction)
  rename_i r hr
  obtain ⟨st', hwb, rfl⟩ := Option.map_eq_some_iff.mp hout
  obtain ⟨hres, hfin⟩ : refFree r.result = true ∧ ∀ f ∈ r.finals, refFree f = true := by
    unfold Ctx.call at hr
    split at hr
    · exact
        hcalls _ (by simp [Exp.callees]) passed _ r
          ((Good.callArgs (call := ⟨_, sig, args⟩) hgood ctx.width vals hvals).2.2 passed hpassed)
          hr
    all_goals exact callExtern_refFree ⟨ctx, _, sig, passed, st.world⟩ hr
  exact
    RefFreePost.post
      ⟨(writeBack_inv (lg := ⟨g, _⟩) ⟨hgood.inv, args_pointAt hgood.inv.cells hvals, hfin⟩
              hwb).ofCells
          (st' :=
          { st' with
            world := r.world, steps := st.steps + 1 })
          rfl,
        fun _ => List.mem_append_left _,
        ⟨sig.result, ht, (ofSig_ok (typeOf_call ht).2.choose_spec).2⟩, hb, hres⟩

/-! ## Assignments -/

/-- Proof-only evidence extracted from a well-typed assignment. -/
private structure AssignTyOk (c : Check.Ctx) (p : Place) (rhs : Exp) (tt : Option Ty) (t : Ty)
    (tr : Option Ty) : Prop where
  /-- the target place has type `t` -/
  placeTy : Check.placeTy c p = .ok t
  /-- the target type holds no reference -/
  noRef : Lower.Ty.holdsRef t = false
  /-- the right-hand side has type `tr` -/
  rhsTy : Check.typeOf c rhs = .ok tr
  /-- any normal right-hand side type equals `t` and forces the assignment type to `some .unit` -/
  agrees : ∀ r, tr = some r → r = t ∧ tt = some .unit

/-- A well-typed assignment has a reference-free target place type and a matching right-hand side
type. -/
private theorem typeOf_assign {c : Check.Ctx} {p : Place} {rhs : Exp} {tt : Option Ty}
    (h : Check.typeOf c (.assign p rhs) = .ok tt) : ∃ t tr, AssignTyOk c p rhs tt t tr := by
  obtain ⟨t, ht, h⟩ := bind_eq_ok (bind_unit_ok (by simpa only [Check.typeOf] using h))
  repeat' (split at h <;> try exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok)
  obtain ⟨tr, htr, h⟩ := bind_eq_ok h
  refine ⟨t, tr, ht, by simpa using ‹¬Lower.Ty.holdsRef t = true›, htr, fun r hr' => ?_⟩
  subst hr'
  simp only at h
  split at h
  · exact ⟨eq_of_beq ‹_›, by simpa [pure, Except.pure] using h.symm⟩
  · exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok

/-- An assignment keeps the invariant when its right side does: the right side's value is of a
type without references, so it holds none, and writing it preserves every cell or keeps it
reference-free. -/
public theorem assign_keeps (ctx : Ctx) (p : Place) (rhs : Exp) (hkr : Keeps ctx rhs) :
    Keeps ctx (.assign p rhs) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨tt, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨t, tr, hty⟩ := typeOf_assign ht
  obtain ⟨xr, hxr, hb'⟩ := bind_eq_ok (by simpa only [borrowExp] using hb)
  have hb'' := bind_unit_ok (bind_unit_ok hb')
  obtain rfl : targets = [] := pure_eq_ok hb''
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ placeLevels g.ctx p }
  obtain ⟨hvis, hpost⟩ :=
    hkr ga st.tick (fun s hs => hcalls s (by simp [Exp.callees, hs]))
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by simp_all [ga, usedLevels]).congr ⟨rfl, rfl, rfl⟩,
          ⟨tr, hty.rhsTy⟩,
          ⟨xr, by rwa [placeLevels_congr (c := g.borrowCtx) (c' := g.ctx) rfl] at hxr⟩⟩)
  refine
    ⟨fun cv hcv =>
      (List.mem_cons.mp (by simpa only [cvisits] using hcv)).elim
        (by
          rintro rfl
          exact good_iff.mpr hgood)
        (hvis cv),
      fun out hout => ?_⟩
  simp only [Exp.eval] at hout
  split at hout
  · rename_i v st' hev
    obtain ⟨ty, tgs, post⟩ := post_normal.mp (hpost _ hev)
    obtain ⟨rfl, rfl⟩ := hty.agrees ty (Except.ok.inj (hty.rhsTy.symm.trans post.typed))
    have hst' : g.Inv g.liveAfter st' :=
      ((Ghost.inv_pop (g := ga) (p := ⟨ty, .local, tgs, v⟩) (fun l hl => (hgood.inv.scope l hl).1)
                post.inv).mono
            fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)).congr
        ⟨rfl, rfl, rfl⟩
    have hv : refFree v = true :=
      refFree_of_shapeOk hty.noRef
        (post.inv.shapes g.ctx.vars.length ty v (Ghost.varTy_pushed_top ga ⟨ty, .local, tgs, .unit⟩)
          (by simp [cellAt_push, hst'.len, Ghost.value, Ghost.pushed, Ghost.pushVar, ga]))
    split at hout <;> try contradiction
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp hout
    have hm :=
      State.set_cellMorph
        ((resolve_placeAt ⟨g, g.liveAfter, st', ctx.width, hst'⟩ hty.placeTy ‹_›).cell hty.noRef) hv
        hset
    exact RefFreePost.post ⟨hst'.of_cellMorph hm, fun _ => id, ⟨.unit, ht, rfl⟩, hb, rfl⟩
  · rename_i _ _ hne hev
    cases hout
    exact Ghost.post_exit_mono (fun v h => hne v (by grind)) (hpost _ hev)
  · cases hout

end Millipede.Borrow.NoAlias
