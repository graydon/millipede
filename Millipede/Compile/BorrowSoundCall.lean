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
    obtain ⟨c, _, hcons⟩ := mapM_cons_ok h
    exact Bool.and_eq_true _ _ |>.mpr ⟨hf v c hcons.head, allPointBelow_of_mapM hf hcons.tail⟩

mutual
/-- Any value that encodes to bytes holds no reference. -/
public theorem encode_refFree (width : Width) :
    ∀ (ty : Ty) (v : Val) (bytes : List UInt8), ty.encode width v = some bytes → refFree v = true
  | .unit, v, _, h | .scalar _, v, _, h => by
    cases v <;> simp [Ty.encode] at h
    rfl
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
  | .nil, vs, _, _, h => by
    cases vs <;> simp [TyList.encodeFields] at h
    rfl
  | .cons _ _, [], _, _, h => by simp [TyList.encodeFields] at h
  | .cons t ts, v :: rest, offset, _, h => by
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
  | [], _, _, h => by
    simp [externFinals] at h
    subst h
    simp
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
    refine ⟨?_, externFinals_refFree ‹_›⟩
    have hr := ‹externResult call.ctx.width _ _ _ = some _›
    simp only [externResult] at hr
    split at hr <;> exact ofBytes_refFree hr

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

/-- Any sublist of an apart reference list is also apart. -/
private theorem heldApart_sublist {l l' : List Held} (hsub : l'.Sublist l)
    (h : heldApart l = true) : heldApart l' = true := by
  induction hsub with
  | slnil => rfl
  | cons _ _ ih => simp_all [heldApart]
  | cons_cons _ hs ih =>
    simp_all [heldApart]
    exact fun x hx => h.1 x (hs.subset hx)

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

/-- Target path and written value of one store update. This is data. -/
public structure WriteStep where
  /-- the store path written to -/
  path : Path
  /-- the value written at the path -/
  val : Val

/-- Proof-only evidence that writing `step.val` at `step.path` writes a reference-free value into
a reference-free cell and yields `st'`. -/
public structure RefFreeWrite (st st' : State) (step : WriteStep) : Prop where
  /-- the cell at `step.path.root` holds no reference -/
  cellFree : (st.cellAt step.path.root).all refFree = true
  /-- the written value holds no reference -/
  valFree : refFree step.val = true
  /-- writing the value produces `st'` -/
  setEq : st.set step.path step.val = some st'

/-- A `RefFreeWrite` satisfies `SetFree`. -/
private theorem State.setFree {st st' : State} {step : WriteStep} (ok : RefFreeWrite st st' step) :
    SetFree st st' := by
  have hcell := ok.cellFree
  have hv := ok.valFree
  have h := ok.setEq
  unfold State.set at h
  split at h <;> (try split at h) <;> cases h
  rename_i cell hc _ cell' hset
  have hlt : step.path.root < st.cells.length := by
    unfold State.cellAt at hc
    split at hc <;> simp_all
  refine ⟨by simp, fun lvl w' hw' => ?_⟩
  by_cases hl : lvl = step.path.root
  · subst hl
    simp only [State.cellAt, List.length_set, hlt, ite_true] at hw'
    rw [List.getElem?_set_self (by omega)] at hw'
    cases hw'
    rw [hc] at hcell ⊢
    have hfree : refFree cell = true := by simpa using hcell
    exact
      ⟨cell, rfl, held_set_sublist hv hset,
        .inr
          ⟨hfree,
            pointsBelow_of_held fun x hx => by
              simpa [held_of_refFree _ hfree] using (held_set_sublist hv hset).subset hx⟩⟩
  · refine ⟨w', ?_, List.Sublist.refl _, .inl rfl⟩
    simp only [State.cellAt, List.length_set] at hw' ⊢
    split at hw'
    · rw [List.getElem?_set_ne (by omega)] at hw'
      simp [‹lvl < st.cells.length›, hw']
    · cases hw'

/-- A `SetFree` update preserves cell reference-freedom at every level. -/
private theorem SetFree.freeAt {st st' : State} (h : SetFree st st') {lvl : Nat}
    (hl : (st.cellAt lvl).all refFree = true) : (st'.cellAt lvl).all refFree = true := by
  rcases hw' : st'.cellAt lvl with _ | w'
  · rfl
  obtain ⟨_, _, hpair⟩ := h.cell lvl w' hw'
  rcases hpair.2 with rfl | ⟨-, hf⟩ <;> simp_all

/-- Writing a value without references at a path keeps the invariant, because it only removes
references from the cell it writes. -/
private theorem Ghost.Inv.setRefFree {g : Ghost} {live : List Nat} {st st' : State}
    {step : WriteStep} (h : g.Inv live st) (ok : RefFreeWrite st st' step) : g.Inv live st' := by
  have hs := State.setFree ok
  have hheld : ∀ a ∈ g.heldAt st', a ∈ g.heldAt st := by
    intro ⟨h', x⟩ ha
    simp only [Ghost.heldAt, List.mem_flatMap] at ha ⊢
    obtain ⟨_, hh', ha⟩ := ha
    split at ha <;> simp only [List.mem_map, List.not_mem_nil] at ha
    obtain ⟨w, hw, hrest⟩ := hs.cell _ _ ‹_›
    obtain ⟨y, hy, heq⟩ := ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact
      ⟨_, hh', by
        simp only [hw, List.mem_map]
        exact ⟨y, hrest.1.subset hy, rfl⟩⟩
  refine
    ⟨by
      rw [hs.len]
      exact h.len, ?_, fun lvl hl => hs.freeAt (h.targets lvl hl), ?_, ?_, h.scope, fun a ha =>
      h.covered a (hheld a ha), fun a ha b hb => h.pairs a (hheld a ha) b (hheld b hb)⟩
  · have hd := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd ⊢
    intro lvl hl
    rcases hw' : st'.cellAt lvl with _ | w'
    · rfl
    obtain ⟨w, hw, hrest⟩ := hs.cell _ _ hw'
    have hlt : lvl < st.cells.length := by
      rw [← hs.len]
      exact hl
    exact
      pointsBelow_of_held fun x hx =>
        held_root_lt w (by simpa [hw] using hd lvl hlt) x (hrest.1.subset hx)
  · intro w' hw'
    obtain ⟨_, -, hc⟩ := State.mem_cells hw'
    obtain ⟨w, hw, hrest⟩ := hs.cell _ _ hc
    obtain ⟨ha, hp⟩ := h.cells w (State.cellAt_mem hw)
    exact ⟨heldApart_sublist hrest.1 ha, fun x hx => hs.freeAt (hp x (hrest.1.subset hx))⟩
  · intro hv' t w' ht hw'
    obtain ⟨w, hw, hrest⟩ := hs.cell _ _ hw'
    have hsh := h.shapes hv' t w ht hw
    rcases hrest.2 with rfl | hf
    · exact hsh
    · exact shapeOk_of_refFree (holdsRef_of_shapeOk hsh hf.1) hf.2

/-! ## Writing back a call's final values -/

/-- Static inputs shared across all write-back steps of one call. This is data. -/
public structure WriteCtx where
  /-- the checker's state at the call -/
  ghost : Ghost
  /-- the live variable levels at the call -/
  live : List Nat
  /-- the evaluated argument values of the call -/
  vals : List Val
  /-- the final values returned by the callee -/
  finals : List Val

/-- What writing back a call's final values needs. This is proof-only evidence. -/
public structure WriteOk (w : WriteCtx) (st : State) : Prop where
  /-- the invariant before the writes -/
  inv : w.ghost.Inv w.live st
  /-- the references the arguments hold point at cells without references -/
  pointsAt : ∀ v ∈ w.vals, ∀ x ∈ held v, (st.cellAt x.span.path.root).all refFree = true
  /-- the final values hold no reference -/
  finals : ∀ f ∈ w.finals, refFree f = true

/-- A `RefFreeWrite` step preserves `WriteOk`. -/
public theorem WriteOk.set {w : WriteCtx} {st st' : State} {step : WriteStep} (h : WriteOk w st)
    (ok : RefFreeWrite st st' step) : WriteOk w st' :=
  ⟨h.inv.setRefFree ok, fun u hu x hx => (State.setFree ok).freeAt (h.pointsAt u hu x hx), h.finals⟩

/-- Proof-only evidence that writing back final value `final` through argument value `v` yields
`st'`. -/
public structure ArgWriteOk (w : WriteCtx) (st st' : State) (v final : Val) : Prop where
  /-- `v` is one of the call's argument values -/
  valMem : v ∈ w.vals
  /-- `final` is one of the callee's final values -/
  finalMem : final ∈ w.finals
  /-- writing `final` back through `v` produces `st'` -/
  wrote : st.writeArg v final = some st'

/-- Writing back one final value keeps the invariant. -/
public theorem WriteOk.writeArg {w : WriteCtx} {st st' : State} {v final : Val} (h : WriteOk w st)
    (ok : ArgWriteOk w st st' v final) : WriteOk w st' := by
  have hw := ok.wrote
  unfold State.writeArg at hw
  split at hw
  · exact
      h.set (step := ⟨_, final⟩)
        ⟨h.pointsAt _ ok.valMem _ (List.Mem.head _), h.finals _ ok.finalMem, hw⟩
  · split at hw <;> (try split at hw) <;> try cases hw
    have hcell := h.pointsAt _ ok.valMem _ (List.Mem.head _)
    refine h.set (step := ⟨_, _⟩) ⟨hcell, ?_, hw⟩
    have hall := State.get_refFree hcell ‹_›
    have hnew := h.finals _ ok.finalMem
    simp only [refFree, pointsBelow, allPointBelow_iff, List.mem_append] at hall hnew ⊢
    rintro x ((hx | hx) | hx)
    · exact hall x (List.mem_of_mem_take hx)
    · exact hnew x hx
    · exact hall x (List.mem_of_mem_drop hx)
  · cases hw

/-- Writing back a call's final values keeps the invariant. -/
public theorem WriteOk.writeBack {w : WriteCtx} :
    ∀ {tys : List Ty} {vs fs : List Val} {st st' : State},
      WriteOk w st →
        (∀ v ∈ vs, v ∈ w.vals) →
        (∀ f ∈ fs, f ∈ w.finals) → st.writeBack tys vs fs = some st' → w.ghost.Inv w.live st'
  | [], [], [], _, _, h, _, _, hw => by
    simp [State.writeBack] at hw
    subst hw
    exact h.inv
  | _ :: _, v :: _, _, _, _, h, hvs, hfs, hw => by
    simp only [State.writeBack] at hw
    split at hw
    · split at hw <;> (try split at hw) <;> try cases hw
      exact
        (h.writeArg ⟨hvs v (.head _), hfs _ (.head _), ‹_›⟩).writeBack
          (fun _ hw => hvs _ (.tail _ hw)) (fun _ hf => hfs _ (.tail _ hf)) hw
    · exact h.writeBack (fun _ hw => hvs _ (.tail _ hw)) hfs hw
  | [], [], _ :: _, _, _, _, _, _, hw | [], _ :: _, _, _, _, _, _, _, hw | _ :: _, [], _, _, _, _,
    _, _, hw => by simp [State.writeBack] at hw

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
  | _, t :: _, _, h, ty, hty => by
    simp only [Lower.paramClasses] at h
    obtain ⟨_, hc, h⟩ := bind_eq_ok h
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
  simp only [Lower.Convention.ofSig, bind, Except.bind] at h
  split at h <;> try cases h
  split at h <;> try cases h
  refine ⟨paramTyOk_of_classes ‹_›, ?_⟩
  rename_i hres
  unfold Lower.ResultClass.ofTy at hres
  split at hres <;> simp_all

/-- Inputs for proving an evaluated atom has the shape of its static type. This is data. -/
public structure AtomShapeSite where
  /-- borrow checker ghost state -/
  ghost : Ghost
  /-- live variable levels -/
  live : List Nat
  /-- runtime evaluation state -/
  state : State
  /-- target word width -/
  width : Width
  /-- atom being evaluated -/
  atom : Atom
  /-- static type of the atom -/
  ty : Ty
  /-- evaluated value of the atom -/
  val : Val

/-- An atom's value has the shape of its type. -/
public theorem shapeOk_atom (site : AtomShapeSite) (hinv : site.ghost.Inv site.live site.state)
    (hty : Check.atomTy site.ghost.ctx site.atom = .ok site.ty)
    (hv : site.atom.eval site.width site.state.cells = some site.val) :
    shapeOk site.ty site.val = true := by
  cases ha : site.atom with
  | var _ =>
    rw [ha] at hty hv
    obtain ⟨w, hvar, htyEq⟩ := atomTy_var hty
    rw [← htyEq]
    exact
      hinv.shapes _ _ site.val (Ghost.varTy_level hvar)
        (by rwa [cellAt_var hinv.len (List.getElem?_eq_some_iff.mp hvar).1])
  | _ =>
    rw [ha] at hty hv
    simp only [Check.atomTy, Atom.eval] at hty hv
    (try split at hty) <;> (try split at hv) <;>
      simp only [Except.ok.injEq, Option.some.injEq, reduceCtorEq] at hty hv
    rw [← hty, ← hv]
    rfl

/-- Looking up index `i` in the output of `args.mapM f` yields the corresponding atom in `args`. -/
public theorem mapM_getElem? {f : Atom → Option Val} :
    ∀ {args : List Atom} {vals : List Val},
      args.mapM f = some vals →
        ∀ (i : Nat) (v : Val), vals[i]? = some v → ∃ a, args[i]? = some a ∧ f a = some v
  | [], _, h, _, _, hv => by
    cases h
    cases hv
  | a :: _, _, h, i, v, hv => by
    obtain ⟨w, ws, hcons⟩ := mapM_cons_ok h
    rw [hcons.eq] at hv
    rcases i with _ | i
    · refine ⟨a, rfl, ?_⟩
      rw [← Option.some.inj hv]
      exact hcons.head
    · exact mapM_getElem? hcons.tail i v hv

/-- Index, parameter type, and argument value identifying one slot of `State.passArgs`. This is
data. -/
private structure PassedSlot where
  /-- parameter index in the signature -/
  index : Nat
  /-- parameter type at `index` -/
  ty : Ty
  /-- argument value at `index` -/
  val : Val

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

/-- Every value in the result of `State.passArgs` comes from a `PassedSlot` satisfying
`PassedArg`. -/
private theorem passArgs_mem_slot {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed →
        ∀ w ∈ passed, ∃ slot : PassedSlot, PassedArg st tys vals w slot.index slot.ty slot.val
  | [], [], _, h, _, hw => by
    cases h
    cases hw
  | ty :: _, v :: _, _, h, w, hw => by
    simp only [State.passArgs] at h
    split at h <;> cases h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨⟨0, ty, v⟩, ⟨rfl, rfl, ‹_›⟩⟩
    · obtain ⟨slot, parg⟩ := passArgs_mem_slot ‹_› w hw
      exact ⟨⟨slot.index + 1, slot.ty, slot.val⟩, ⟨parg.tyAt, parg.valAt, parg.passed⟩⟩
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [State.passArgs] at h

/-- Every value in the result of `State.passArgs` comes from some parameter index `i`, parameter
type `ty`, and evaluated argument value `v`. -/
public theorem passArgs_getElem? {st : State} {tys : List Ty} {vals passed : List Val}
    (h : st.passArgs tys vals = some passed) :
    ∀ w ∈ passed, ∃ (i : Nat) (ty : Ty) (v : Val), PassedArg st tys vals w i ty v := by
  intro w hw
  obtain ⟨slot, parg⟩ := passArgs_mem_slot h w hw
  exact ⟨slot.index, slot.ty, slot.val, parg⟩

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
  obtain ⟨slot, parg⟩ := passArgs_mem_slot hp w hw
  have hpoint := args_pointAt h.inv.cells hvals slot.val (List.mem_of_getElem? parg.valAt)
  have hpass := parg.passed
  unfold State.passArg at hpass
  split at hpass
  · rename_i path _ hvalEq
    rw [hvalEq] at hpoint
    exact State.get_refFree (hpoint _ (List.Mem.head _)) hpass
  · rename_i array start len _ hvalEq
    rw [hvalEq] at hpoint
    split at hpass <;> cases hpass
    have hall := State.get_refFree (hpoint _ (List.Mem.head _)) ‹_›
    exact
      allPointBelow_iff.mpr fun u hu =>
        allPointBelow_iff.mp hall u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  · cases hpass
  · cases hpass
    have hp := (ofSig_ok (typeOf_call ht).2.choose_spec).1 slot.ty (List.mem_of_getElem? parg.tyAt)
    exact
      refFree_of_shapeOk (by cases htyEq : slot.ty <;> simp_all [paramTyOk, Ty.isByRef])
        (hshape (i := slot.index) parg.tyAt parg.valAt)

/-- A call keeps the invariant: it writes back final values without references into cells
without references and gives a result without references. -/
public theorem call_keeps (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom) :
    Keeps ctx (.call callee sig args) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_singleton] at hcv
    subst hcv
    exact good_iff.mpr hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain rfl := (typeOf_call ht).1
  obtain rfl : targets = [] := by
    simp only [borrowExp] at hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    exact pure_eq_ok (bind_eq_ok hb).choose_spec.2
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
  have hinv :=
    WriteOk.writeBack (w :=
      ⟨g, g.liveAfter ++ usedLevels g.ctx (.call callee sig args), vals, r.finals⟩)
      ⟨hgood.inv, args_pointAt hgood.inv.cells hvals, hfin⟩ (fun _ h => h) (fun _ h => h) hwb
  exact
    (hinv.ofCells (st' :=
          { st' with
            world := r.world, steps := st.steps + 1 })
          rfl).postRefFree
      (res := ⟨.call callee sig args, sig.result, r.result⟩)
      ⟨ht, hb, hres, (ofSig_ok (typeOf_call ht).2.choose_spec).2, fun _ => List.mem_append_left _⟩

/-! ## Assignments -/

/-- Proof-only evidence extracted from a well-typed assignment `p := rhs`. -/
private structure AssignTyOk (c : Check.Ctx) (p : Place) (rhs : Exp) (tt : Option Ty) (t : Ty)
    (tr : Option Ty) : Prop where
  /-- the target place has type `t` -/
  placeTy : Check.placeTy c p = .ok t
  /-- the target place's type holds no reference -/
  noRef : Lower.Ty.holdsRef t = false
  /-- the right-hand side has type `tr` -/
  rhsTy : Check.typeOf c rhs = .ok tr
  /-- any normal right-hand side type matches `t` and yields `some .unit` -/
  agrees : ∀ r, tr = some r → r = t ∧ tt = some .unit

/-- A well-typed assignment has a reference-free target place type and a matching right-hand side
type. -/
private theorem typeOf_assign {c : Check.Ctx} {p : Place} {rhs : Exp} {tt : Option Ty}
    (h : Check.typeOf c (.assign p rhs) = .ok tt) : ∃ t tr, AssignTyOk c p rhs tt t tr := by
  simp only [Check.typeOf] at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok (bind_unit_ok h)
  repeat' (split at h <;> try exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok)
  obtain ⟨tr, htr, h⟩ := bind_eq_ok h
  refine ⟨t, tr, ht, by simpa using ‹¬Lower.Ty.holdsRef t = true›, htr, fun r hr' => ?_⟩
  subst hr'
  simp only at h
  split at h
  · exact ⟨eq_of_beq ‹_›, by simpa [pure, Except.pure] using h.symm⟩
  · exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok

/-- An assignment keeps the invariant when its right side does: the right side's value is of a
type without references, so it holds none, and writing it only removes references. -/
public theorem assign_keeps (ctx : Ctx) (p : Place) (rhs : Exp) (hkr : Keeps ctx rhs) :
    Keeps ctx (.assign p rhs) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨tt, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨t, tr, aty⟩ := typeOf_assign ht
  obtain ⟨xr, hxr, hb'⟩ := bind_eq_ok (by simpa only [borrowExp] using hb)
  obtain rfl : targets = [] := by
    obtain ⟨_, _, hb'⟩ := bind_eq_ok hb'
    exact pure_eq_ok (bind_eq_ok hb').choose_spec.2
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ placeLevels g.ctx p }
  obtain ⟨hvis, hpost⟩ :=
    hkr ga st.tick (fun s hs => hcalls s (by simp [Exp.callees, hs]))
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by simp_all [ga, usedLevels]).withLive _, ⟨tr, aty.rhsTy⟩,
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
    have htyR := post.typed
    rw [aty.rhsTy] at htyR
    obtain ⟨rfl, rfl⟩ := aty.agrees ty (Except.ok.inj htyR)
    have hlen' : st'.cells.length = g.base + g.ctx.vars.length := by
      have hl := post.inv.len
      simp [State.push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, ga] at hl
      omega
    have hv : refFree v = true :=
      refFree_of_shapeOk aty.noRef
        (post.inv.shapes g.ctx.vars.length ty v (Ghost.varTy_value_top ga ty tgs)
          (by simp [cellAt_push, hlen', Ghost.value, Ghost.pushed, Ghost.pushVar, ga]))
    have hst' : g.Inv g.liveAfter st' :=
      ((post.inv.popValue (g := ga) (p := ⟨ty, .local, tgs, v⟩)
              (fun l hl => (hgood.inv.scope l hl).1)).mono
          fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)).ofWithLive
    split at hout <;> try contradiction
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp hout
    exact
      (hst'.setRefFree (step := ⟨_, v⟩)
            ⟨(resolve_placeAt hst' aty.placeTy ‹_›).cell aty.noRef, hv, hset⟩).postRefFree
        (res := ⟨.assign p rhs, .unit, .unit⟩) ⟨ht, hb, rfl, rfl, fun _ => id⟩
  · rename_i sig st' hne hev
    cases hout
    exact
      Ghost.post_exit_mono
        (fun v h =>
          hne v
            (by
              subst h
              rfl))
        (hpost _ hev)
  · cases hout

end Millipede.Borrow.NoAlias
