module

public import Millipede.Compile.LowerSimChecked
import Millipede.Meta.ProofTactics

/-!
# The simulation of structures, arrays and enum values

A structure, an array or an enum value is built in memory by writing zeros over its bytes and then
each part's encoding at its offset, which `parts_written` follows one part at a time. The bytes
left are the value's encoding, by `writeParts_fields` and `writeParts_elems`, so `mk_sim` and
`ctor_sim` finish with `stored_finish`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {run : Run width} {scope : Scope} {st : State}
  {fst : Flat.State width.bits} {v : Val} {ty : Ty}

/-- Intermediate value and allocator state returned by the first step of an `M.bind`. -/
private structure BuildBindRes (α : Type) where
  /-- value returned by the first computation -/
  val : α
  /-- allocator state after the first computation -/
  mid : Alloc

/-- Proof that `m >>= f` succeeded via `res`. Proof-only evidence. -/
private structure BuildBindStep {α β : Type} (m : M α) (f : α → M β) (result : β)
    (before after : Alloc) (res : BuildBindRes α) : Prop where
  /-- first computation succeeded with `res` -/
  first : m before = .ok (res.val, res.mid)
  /-- continuation succeeded from `res.mid` -/
  next : f res.val res.mid = .ok (result, after)

/-- Decomposes a succeeding `M.bind` into its intermediate result and step proofs. -/
private theorem BuildBindStep.of_bind {α β : Type} {m : M α} {f : α → M β} {result : β}
    {before after : Alloc} (h : (m >>= f) before = .ok (result, after)) :
    ∃ res, BuildBindStep m f result before after res := by
  obtain ⟨val, mid, hStep⟩ := M.bind_ok.1 h
  exact ⟨⟨val, mid⟩, hStep.1, hStep.2⟩

/-! ## Bytes written over parts -/

/-- The bytes `L` with `b` written over them from offset `off`. -/
private def overlay (L : List UInt8) (off : Nat) (b : List UInt8) : List UInt8 :=
  L.take off ++ b ++ L.drop (off + b.length)

/-- Bytes zero over `[lo, hi)` stay zero there when bytes are written before `lo`. -/
private theorem overlay_zero {L b : List UInt8} {off lo hi : Nat}
    (zero : ∀ i (h : i < L.length), lo ≤ i → i < hi → L[i] = 0) (before : off + b.length ≤ lo) :
    ∀ i (h : i < (overlay L off b).length), lo ≤ i → i < hi → (overlay L off b)[i] = 0 := by
  intro i h lo' hi'
  simp only [overlay, List.getElem_append, List.getElem_take, List.getElem_drop, List.length_append,
    List.length_take, List.length_drop] at h ⊢
  repeat' split
  all_goals
    first
    | omega
    | (apply zero <;> omega)

/-- The bytes `L` with the encoding of each part written over them at its offset, or `none` when
a part has no encoding of its type. -/
private def writeParts (width : Width) (homeOf : Path → Option PathHome) :
    List ((Ty × Nat) × Val) → List UInt8 → Option (List UInt8)
  | [], L => some L
  | ((t, off), v) :: rest, L =>
    (Ty.encodeIn width homeOf t v).bind fun b => writeParts width homeOf rest (overlay L off b)

private theorem take_drop_zeros {L : List UInt8} {a k : Nat} (fit : a + k ≤ L.length)
    (zero : ∀ i (h : i < L.length), a ≤ i → i < a + k → L[i] = 0) :
    (L.drop a).take k = Layout.zeros k :=
  List.ext_getElem
    (by
      simp [Layout.zeros]
      omega)
    fun i h₁ h₂ => by
    have hK : i < k := by
      simp [Layout.zeros] at h₂
      omega
    simp only [List.getElem_take, List.getElem_drop, Layout.zeros, List.getElem_replicate]
    exact zero (a + i) (by omega) (by omega) (by omega)

/-- Two runs of bytes written over zero bytes, the second after the first, leave them with the
zeros between. -/
private theorem overlay_overlay {L b c : List UInt8} {off gap gap' : Nat}
    (fits : off + gap + b.length + gap' + c.length ≤ L.length)
    (zero :
      ∀ i (h : i < L.length), off ≤ i → i < off + gap + b.length + gap' + c.length → L[i] = 0) :
    overlay (overlay L (off + gap) b) (off + gap + b.length + gap') c =
      overlay L off (Layout.zeros gap ++ b ++ Layout.zeros gap' ++ c) := by
  have ht1 : (L.take (off + gap) ++ b).length = off + gap + b.length := by
    simp
    omega
  have h1 :=
    take_drop_zeros (a := off) (k := gap) (by omega) fun i h lo hi => zero i h lo (by omega)
  have h2 :
    (overlay L (off + gap) b).take (off + gap + b.length + gap') =
      L.take off ++ Layout.zeros gap ++ b ++ Layout.zeros gap' := by
    have hLe : (L.take (off + gap) ++ b).length ≤ off + gap + b.length + gap' := by
      rw [ht1]
      omega
    rw [overlay, List.take_append, List.take_of_length_le hLe, ht1, Nat.add_sub_cancel_left,
      List.take_add, h1, take_drop_zeros (by omega) fun i h lo hi => zero i h (by omega) (by omega)]
  have h3 :
    (overlay L (off + gap) b).drop (off + gap + b.length + gap' + c.length) =
      L.drop (off + gap + b.length + gap' + c.length) := by
    have hLe : (L.take (off + gap) ++ b).length ≤ off + gap + b.length + gap' + c.length := by
      rw [ht1]
      omega
    rw [overlay, List.drop_append, List.drop_eq_nil_of_le hLe, List.nil_append, ht1, List.drop_drop]
    congr 1
    omega
  have h4 :
    off + (Layout.zeros gap ++ b ++ Layout.zeros gap' ++ c).length =
      off + gap + b.length + gap' + c.length := by
    simp [Layout.zeros]
    omega
  rw [overlay, h2, h3, overlay, h4]
  simp [List.append_assoc]

/-! ## Layout facts -/

/-- A structure has an offset for each field. -/
private theorem fieldOffsets_length (width : Width) :
    ∀ (fields : TyList) (offset : Nat),
      (Layout.fieldOffsets (fields.shapes width) offset).length = fields.toList.length
  | .nil, _ => rfl
  | .cons _ ts, _ => by
    simp [TyList.shapes, Layout.fieldOffsets, TyList.toList, fieldOffsets_length width ts]

/-- Each field of a structure ends before the fields' end. -/
private theorem fields_inside (width : Width) :
    ∀ (fields : TyList) (offset : Nat),
      ∀ p ∈ fields.toList.zip (Layout.fieldOffsets (fields.shapes width) offset),
        p.2 + p.1.size width ≤ Layout.fieldsEnd (fields.shapes width) offset
  | .nil, _, _, h => by simp [TyList.toList] at h
  | .cons t ts, offset, p, h => by
    simp only [TyList.toList, TyList.shapes, Layout.fieldOffsets, List.zip_cons_cons,
      List.mem_cons] at h
    simp only [TyList.shapes, Layout.fieldsEnd]
    rcases h with rfl | h
    · exact fieldsEnd_ge _ (TyList.shapes_pos width ts) _
    · exact fields_inside width ts _ p h

/-- A payload of an enum is no larger than the largest. -/
private theorem maxSize_ge (width : Width) :
    ∀ (ts : TyList) (k : Nat) (t : Ty),
      ts.get? k = some t → t.size width ≤ Layout.maxSize (ts.shapes width)
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons _ _, 0, t, h => by
    simp only [TyList.get?, Option.some.injEq] at h
    subst h
    simp only [TyList.shapes, Layout.maxSize, Ty.size]
    exact Nat.le_max_left _ _
  | .cons _ ts, k + 1, t, h => by
    have := maxSize_ge width ts k t h
    simp only [TyList.shapes, Layout.maxSize]
    omega

section

variable {width : Width} {homeOf : Path → Option PathHome}

/-- The fields of a structure, each written at its offset over zero bytes, leave the bytes that
`TyList.encodeFieldsIn` gives them. -/
private theorem writeParts_fields :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (L L' : List UInt8),
      vs.length = fields.toList.length →
        Layout.fieldsEnd (fields.shapes width) offset ≤ L.length →
        (∀ i (h : i < L.length),
          offset ≤ i → i < Layout.fieldsEnd (fields.shapes width) offset → L[i] = 0) →
        writeParts width homeOf
            ((fields.toList.zip (Layout.fieldOffsets (fields.shapes width) offset)).zip vs) L =
          some L' →
        ∃ bytes,
          TyList.encodeFieldsIn width homeOf fields vs offset = some bytes ∧
            L' = overlay L offset bytes
  | .nil, [], offset, L, L', _, _, _, write => by
    simp only [TyList.toList, List.zip_nil_left, writeParts, Option.some.injEq] at write
    subst write
    exact ⟨[], rfl, by simp [overlay]⟩
  | .nil, _ :: _, _, _, _, len, _, _, _ => by cases len
  | .cons _ _, [], _, _, _, len, _, _, _ => by simp [TyList.toList] at len
  | .cons t ts, v :: rest, offset, L, L', len, fits, zero, write => by
    simp only [TyList.toList, TyList.shapes, Layout.fieldOffsets, List.zip_cons_cons, writeParts,
      Option.bind_eq_some_iff] at write
    obtain ⟨here, hhere, write⟩ := write
    have hstart := Layout.roundUp_ge offset (t.shape width).align (Ty.align_pos width t)
    have hlen : here.length = (t.shape width).size := Ty.encodeIn_length width homeOf t v here hhere
    generalize hs : Layout.roundUp offset (t.shape width).align = start at *
    obtain ⟨gap, rfl⟩ : ∃ gap, start = offset + gap := ⟨start - offset, by omega⟩
    simp only [TyList.shapes, Layout.fieldsEnd, hs] at fits zero
    have past := fieldsEnd_ge _ (TyList.shapes_pos width ts) (offset + gap + (t.shape width).size)
    have hOvLen :
      Layout.fieldsEnd (ts.shapes width) (offset + gap + (t.shape width).size) ≤
        (overlay L (offset + gap) here).length := by
      simp only [overlay, List.length_append, List.length_take, List.length_drop]
      omega
    obtain ⟨later, hlater, rfl⟩ :=
      writeParts_fields ts rest _ _ L' (by simpa [TyList.toList] using len) hOvLen
        (overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have llen := TyList.encodeFieldsIn_length width homeOf ts rest _ later hlater
    exact
      ⟨Layout.zeros gap ++ here ++ later, by
        simp only [TyList.encodeFieldsIn, hhere, hlater, hs, Ty.align, Ty.size,
          Nat.add_sub_cancel_left],
        by
        simpa [← hlen, Layout.zeros] using
          overlay_overlay (L := L) (off := offset) (gap := gap) (b := here) (c := later) (gap' := 0)
            (by omega) (fun i h lo hi => zero i h lo (by omega))⟩

/-- The elements of an array, each written at its offset over zero bytes, leave the bytes of
their encodings in order. -/
private theorem writeParts_elems {elem : Ty} :
    ∀ (vs : List Val) (off : Nat) (L L' : List UInt8),
      off + vs.length * elem.size width ≤ L.length →
        (∀ i (h : i < L.length), off ≤ i → i < off + vs.length * elem.size width → L[i] = 0) →
        writeParts width homeOf
            (((List.range vs.length).map fun i => (elem, off + i * elem.size width)).zip vs) L =
          some L' →
        ∃ chunks,
          vs.mapM (Ty.encodeIn width homeOf elem) = some chunks ∧ L' = overlay L off chunks.flatten
  | [], off, L, L', _, _, write => by
    simp only [List.length_nil, List.range_zero, List.map_nil, List.zip_nil_left, writeParts,
      Option.some.injEq] at write
    subst write
    exact ⟨[], rfl, by simp [overlay]⟩
  | v :: rest, off, L, L', fits, zero, write => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zip_cons_cons, writeParts, Nat.zero_mul, Nat.add_zero, Option.bind_eq_some_iff] at write
    obtain ⟨c, hc, write⟩ := write
    have hlen := Ty.encodeIn_length width homeOf elem v c hc
    simp only [List.length_cons, Nat.succ_mul] at fits zero
    have shift :
      ((fun i => (elem, off + i * elem.size width)) ∘ Nat.succ) = fun i =>
        (elem, off + elem.size width + i * elem.size width) := by
      funext i
      simp [Nat.succ_mul]
      omega
    rw [shift] at write
    have hOvLen :
      off + elem.size width + rest.length * elem.size width ≤ (overlay L off c).length := by
      simp only [overlay, List.length_append, List.length_take, List.length_drop]
      omega
    obtain ⟨cs, hcs, rfl⟩ :=
      writeParts_elems rest (off + elem.size width) _ L' hOvLen
        (overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have flen := mapM_flatten_length (Ty.encodeIn_length width homeOf elem) rest cs hcs
    have hOv :=
      overlay_overlay (L := L) (b := c) (c := cs.flatten) (off := off) (gap := 0) (gap' := 0)
        (by omega) fun i h lo hi => zero i h lo (by omega)
    simp only [Nat.add_zero, Layout.zeros, List.replicate_zero, List.nil_append] at hOv
    refine ⟨c :: cs, by simp [List.mapM_cons, hc, hcs], ?_⟩
    rw [← hlen, hOv]
    simp

end

/-! ## Code that keeps memory -/

/-- Context for `atomSrc_memFree`. -/
private structure AtomSrcRun (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- state before `atomSrc` -/
  st : Flat.State w
  /-- state after `atomSrc` -/
  st' : Flat.State w
  /-- lowering scope -/
  scope : Scope
  /-- lowered atom -/
  atom : Atom
  /-- allocator state before `atomSrc` -/
  alloc : Alloc
  /-- allocator state after `atomSrc` -/
  mid : Alloc
  /-- emitted statement -/
  code : Flat.Stmt
  /-- emitted source -/
  src : Src
  /-- inferred type -/
  ty : Ty

/-- The code that finds an atom is `skip` or takes a frame address, so it runs the same way over
any memory. -/
private theorem atomSrc_memFree {w : Nat} {r : AtomSrcRun w}
    (h : atomSrc r.scope r.atom r.alloc = .ok ((r.code, r.src, r.ty), r.mid))
    (reach : Reaches r.ctx r.code r.st r.st') (mem : Memory) :
    Reaches r.ctx r.code { r.st with mem } { r.st' with mem } := by
  have skip : r.code = .skip → Reaches r.ctx r.code { r.st with mem } { r.st' with mem } :=
    fun hC => by
    have hReach := reach
    rw [hC] at hReach ⊢
    rw [hReach.skip_inv]
    exact Reaches.skip _
  cases hAtom : r.atom with
  | lit _ _ =>
    simp only [hAtom, atomSrc] at h
    split at h <;> simp only [M.pure_ok, Prod.mk.injEq] at h <;> exact skip h.1.1.symm
  | unit =>
    simp only [hAtom, atomSrc, M.pure_ok, Prod.mk.injEq] at h
    exact skip h.1.1.symm
  | var idx =>
    simp only [hAtom] at h
    cases hv : r.scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at h
    | some var =>
      simp only [atomSrc, varSrc, hv] at h
      cases home : var.home <;> simp only [home] at h
      · simp only [M.pure_ok, Prod.mk.injEq] at h
        exact skip h.1.1.symm
      · cases hty : var.ty <;> simp only [hty, M.pure_ok, Prod.mk.injEq] at h <;>
          exact skip h.1.1.symm
      · obtain ⟨rF, stepF⟩ := BuildBindStep.of_bind h
        obtain ⟨hTriple, -⟩ := M.pure_ok.1 stepF.next
        simp only [Prod.mk.injEq] at hTriple
        obtain ⟨hCode, -, -⟩ := hTriple
        rw [← hCode] at reach ⊢
        obtain ⟨_ | fuel, e⟩ := reach
        · simp [Flat.exec] at e
        · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e
          rw [← e]
          exact Reaches.frameAddr _ rF.val _

/-! ## Writing the parts -/

/-- A value being built in memory: the run and the scope, the allocation state and the states
before its code, its type, the slot and offset of the destination's address, what the
destination stands for, and the checker's context. This is data. -/
public structure Building (width : Width) where
  /-- the run -/
  run : Run width
  /-- the scope -/
  scope : Scope
  /-- the allocation state before the code -/
  alloc : Alloc
  /-- the Core state -/
  st : State
  /-- the Flat state before the code -/
  fst : Flat.State width.bits
  /-- the value's type -/
  ty : Ty
  /-- the slot of the destination's address -/
  addr : Nat
  /-- the offset from it -/
  offset : Nat
  /-- the checker's context -/
  ctx : Check.Ctx

/-- The address the value is built at. -/
public def Building.base {width : Width} (b : Building width) : Nat :=
  (b.fst.frame.slots b.addr).toNat + b.offset

/-- What building a value needs: the destination may receive it, and the checker's context
describes the scope. This is proof-only evidence. -/
public structure Building.Ok {width : Width} (b : Building width) : Prop where
  /-- the destination may receive the value -/
  ready : StoreReady b.run b.scope b.alloc b.st b.fst b.ty (.mem b.addr b.offset)
  /-- the checker's context describes the scope -/
  agrees : Agrees b.scope b.ctx

/-- The state `fst` holds the bytes `L` over the value's bytes and otherwise differs from the
state before only in temporaries. -/
public def Building.At {width : Width} (b : Building width) (L : List UInt8)
    (fst : Flat.State width.bits) : Prop :=
  L.length = b.ty.size width ∧
    OnlyFresh b.alloc { b.fst with mem := b.fst.mem.writeBytes b.base L } fst

/-- A part of a value of type `ty`: its atom has the part's type, which holds no reference, and
lies inside `ty` at the part's offset. This is proof-only evidence. -/
private structure PartOk (ctx : Check.Ctx) (width : Width) (ty : Ty) (part : (Ty × Nat) × Atom) :
    Prop where
  /-- the atom has the part's type -/
  typed : Check.atomTy ctx part.2 = .ok part.1.1
  /-- the part's type holds no reference -/
  noRef : Lower.Ty.holdsRef part.1.1 = false
  /-- the part lies inside the value -/
  inside : part.1.2 + part.1.1.size width ≤ ty.size width

/-- The code that writes one part of a value built at the address in slot `a` plus `o`, as
`lowerExp` writes it. -/
private def partWrite (scope : Scope) (a o : Nat) : (Ty × Nat) × Atom → M Flat.Stmt :=
  fun ((pty, poff), arg) => do
  let (c, src, _) ← atomSrc scope arg
  return .seq c (← copy scope.width pty src (.mem a (o + poff)))

/-- Membership and memory placement of a cell in scope. Proof-only evidence. -/
public structure MemCellIn {width : Width} (run : Run width) (scope : Scope) (c : Cell)
    (addr : Nat) : Prop where
  /-- the cell belongs to `cellsOf run scope` -/
  mem : c ∈ cellsOf run scope
  /-- the cell lives in memory at `addr` -/
  place : c.place = .mem addr
  /-- the cell occupies at least one byte -/
  pos : 0 < c.ty.size width

/-- A cell in memory with bytes shares no byte with a destination, which is fresh storage. -/
public theorem StoreReady.apart {alloc : Alloc} {a o x : Nat} {c : Cell}
    (ready : StoreReady run scope alloc st fst ty (.mem a o)) (pos : 0 < ty.size width)
    (cell : MemCellIn run scope c x) :
    x + c.ty.size width ≤ (fst.frame.slots a).toNat + o ∨
      (fst.frame.slots a).toNat + o + ty.size width ≤ x := by
  have eff : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl
  have hDisj :=
    (ready.dest.fresh.2 _ rfl _ rfl pos).2.2 c cell.mem ⟨x, c.ty.size width, c.writable⟩
      (by simp [Cell.span, cell.place])
  have hCpos := cell.pos
  simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj
  omega

/-- State, charge, and encoded bytes produced by writing one part of a `Building`. -/
private structure PartWriteRes (width : Width) where
  /-- Flat state after writing the part -/
  fst' : Flat.State width.bits
  /-- loop iterations charged by copying the part -/
  charged : Nat
  /-- encoded bytes of the part -/
  bytes : List UInt8

/-- Post-state of `part_written`: bounded work charge, execution, encoding, and `Building.At`.
Proof-only evidence. -/
private structure PartWriteOut {width : Width} (b : Building width) (part : (Ty × Nat) × Atom)
    (v : Val) (L : List UInt8) (fst : Flat.State width.bits) (mid after : Alloc) (code : Flat.Stmt)
    (res : PartWriteRes width) : Prop where
  /-- work budget accounts for `res.charged` -/
  workLe : mid.work + res.charged ≤ after.work
  /-- lowered part write reaches `res.fst'` with `res.charged` extra cost -/
  reach : Reaches b.run.flat code fst { res.fst' with cost := res.fst'.cost + res.charged }
  /-- part value encodes to `res.bytes` -/
  enc : Ty.encodeIn width (homeIn b.run b.scope) part.1.1 v = some res.bytes
  /-- `Building.At` holds with `res.bytes` overlaid at `part.1.2` -/
  atAfter : b.At (overlay L part.1.2 res.bytes) res.fst'

/-- Parameters for `part_written`. -/
private structure PartWriteCtx (width : Width) where
  /-- value being built -/
  building : Building width
  /-- part type, offset, and atom -/
  part : (Ty × Nat) × Atom
  /-- evaluated part value -/
  val : Val
  /-- bytes written so far -/
  bytes : List UInt8
  /-- current Flat state -/
  fst : Flat.State width.bits
  /-- allocator state before lowering this part -/
  mid : Alloc
  /-- allocator state after lowering this part -/
  after : Alloc
  /-- lowered part statement -/
  code : Flat.Stmt

/-- Evidence for `part_written`. Proof-only evidence. -/
private structure PartWriteReq {width : Width} (c : PartWriteCtx width) : Prop where
  /-- building destination is ready -/
  ok : c.building.Ok
  /-- part is well-typed, reference-free, and inside the value -/
  pok : PartOk c.building.ctx width c.building.ty c.part
  /-- atom evaluates to `c.val` -/
  value : c.part.2.eval width c.building.st.cells = some c.val
  /-- current state matches `c.bytes` -/
  now : c.building.At c.bytes c.fst
  /-- allocator grew from `c.building.alloc` to `c.mid` -/
  grows : Alloc.Grows c.building.alloc c.mid
  /-- `partWrite` lowered this part -/
  lowered :
    partWrite c.building.scope c.building.addr c.building.offset c.part c.mid =
      .ok (c.code, c.after)

/-- Unpacked memory-source encoding witness. Proof-only evidence. -/
private structure MemSrcBytes {width : Width} (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (ty : Ty) (v : Val) (t o : Nat) (bytes : List UInt8) : Prop where
  /-- value encodes to `bytes` -/
  enc : Ty.encodeIn width homeOf ty v = some bytes
  /-- address range does not wrap -/
  fits : 0 < bytes.length → (fst.frame.slots t).toNat + o + bytes.length ≤ 2 ^ width.bits
  /-- memory range is readable -/
  readable : fst.mem.readable ((fst.frame.slots t).toNat + o) bytes.length = true
  /-- memory holds `bytes` -/
  read : fst.mem.readBytes ((fst.frame.slots t).toNat + o) bytes.length = bytes

/-- Unpacked memory-cell provenance for a memory-backed atom source. Proof-only evidence. -/
private structure MemSrcCell {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (ty : Ty) (t o : Nat) (j : Nat) (c : Cell) (base : Nat) :
    Prop where
  /-- cell appears at index `j` -/
  lookup : (cellsOf run scope)[j]? = some c
  /-- cell type matches `ty` -/
  tyEq : c.ty = ty
  /-- cell lives at memory address `base` -/
  placeEq : c.place = .mem base
  /-- address matches `base` when non-empty -/
  atBase : 0 < ty.size width → (fst.frame.slots t).toNat + o = base

/-- Context for transferring a found atom source onto the partially written destination memory. -/
private structure PartMemCtx (width : Width) where
  /-- enclosing `part_written` context -/
  write : PartWriteCtx width
  /-- Flat state after evaluating the atom -/
  afterAtom : Flat.State width.bits
  /-- atom-finding code -/
  srcCode : Flat.Stmt
  /-- atom source -/
  src : Src
  /-- allocator after `atomSrc` -/
  m₁ : Alloc

/-- Transfers a found atom source from the initial memory to the partially written building
memory. -/
private theorem part_holds_over_mem {p : PartMemCtx width} (req : PartWriteReq p.write)
    (found :
      AtomFound p.write.building.run p.write.building.scope p.write.mid p.m₁ p.srcCode
        { p.write.fst with mem := p.write.building.fst.mem } p.afterAtom p.write.part.1.1
        p.write.val p.src)
    (apart :
      ∀ t o',
        p.src = .mem t o' →
          0 < p.write.part.1.1.size width →
          (p.afterAtom.frame.slots t).toNat + o' + p.write.part.1.1.size width ≤
              p.write.building.base ∨
            p.write.building.base + p.write.building.ty.size width ≤
              (p.afterAtom.frame.slots t).toNat + o') :
    SrcAt (homeIn p.write.building.run p.write.building.scope)
      { p.afterAtom with mem := p.write.fst.mem } p.write.part.1.1 p.write.val p.src := by
  cases hSrc : p.src with
  | mem t o' =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    obtain ⟨bytes, hMemRaw⟩ := hHolds
    have hMem :
      MemSrcBytes (homeIn p.write.building.run p.write.building.scope) p.afterAtom p.write.part.1.1
        p.write.val t o' bytes := by
      revert hMemRaw
      simpa only [and_imp] using
        @MemSrcBytes.mk width (homeIn p.write.building.run p.write.building.scope) p.afterAtom
          p.write.part.1.1 p.write.val t o' bytes
    refine ⟨bytes, hMem.enc, hMem.fits, ?_, ?_⟩
    · rw [req.now.2.mem, readable_writeBytes, ← found.fresh.mem]
      exact hMem.readable
    · rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]
        simp [Memory.readBytes]
      · have blen := Ty.encodeIn_length width _ p.write.part.1.1 p.write.val bytes hMem.enc
        have hApart := apart t o' hSrc (by omega)
        have hDisj :
          (p.afterAtom.frame.slots t).toNat + o' + bytes.length ≤ p.write.building.base ∨
            p.write.building.base + p.write.bytes.length ≤
              (p.afterAtom.frame.slots t).toNat + o' := by
          rw [blen, req.now.1]
          exact hApart
        show p.write.fst.mem.readBytes _ _ = _
        rw [req.now.2.mem, readBytes_writeBytes_apart _ _ hDisj, ← found.fresh.mem, hMem.read]
  | none
  | word _
  | pair _
  | wide _ _ =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    exact hHolds

/-- Shows a memory-backed part source is byte-disjoint from the destination being built. -/
private theorem part_apart {p : PartMemCtx width} (req : PartWriteReq p.write)
    (foundTy :
      AtomFound p.write.building.run p.write.building.scope p.write.mid p.m₁ p.srcCode
        { p.write.fst with mem := p.write.building.fst.mem } p.afterAtom p.write.part.1.1
        p.write.val p.src) :
    ∀ t o',
      p.src = .mem t o' →
        0 < p.write.part.1.1.size width →
        (p.afterAtom.frame.slots t).toNat + o' + p.write.part.1.1.size width ≤
            p.write.building.base ∨
          p.write.building.base + p.write.building.ty.size width ≤
            (p.afterAtom.frame.slots t).toNat + o' :=
  fun t o' hs pos => by
  obtain ⟨j, c', hBaseEx⟩ := foundTy.memCell t o' hs
  obtain ⟨base, hCellRaw⟩ := hBaseEx
  have hCell :
    MemSrcCell p.write.building.run p.write.building.scope p.afterAtom p.write.part.1.1 t o' j c'
      base := by
    revert hCellRaw
    simpa only [and_imp] using
      @MemSrcCell.mk width p.write.building.run p.write.building.scope p.afterAtom p.write.part.1.1
        t o' j c' base
  rw [hCell.atBase pos]
  have hInside := req.pok.inside
  have hCpos : 0 < c'.ty.size width := by
    rw [hCell.tyEq]
    exact pos
  simpa [Building.base, hCell.tyEq] using
    StoreReady.apart req.ok.ready (by omega)
      ⟨List.mem_of_getElem? hCell.lookup, hCell.placeEq, hCpos⟩

/-- Builds `CopyReady` for one part of `part_written`. -/
private theorem part_copy_ready {p : PartMemCtx width} (req : PartWriteReq p.write)
    (g₁ : Alloc.Grows p.write.mid p.m₁)
    (foundTy :
      AtomFound p.write.building.run p.write.building.scope p.write.mid p.m₁ p.srcCode
        { p.write.fst with mem := p.write.building.fst.mem } p.afterAtom p.write.part.1.1
        p.write.val p.src) :
    CopyReady (homeIn p.write.building.run p.write.building.scope) p.m₁ p.m₁
      { p.afterAtom with mem := p.write.fst.mem } p.write.part.1.1 p.write.val p.src
      (.mem p.write.building.addr (p.write.building.offset + p.write.part.1.2)) := by
  have aBelow := req.ok.ready.dest.reads p.write.building.addr (by simp [destReads])
  have slotsV :
    ∀ n,
      n < p.write.building.alloc.nextSlot →
        p.afterAtom.frame.slots n = p.write.building.fst.frame.slots n :=
    fun n lt =>
    (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt req.grows.slots)).trans (req.now.2.slots n lt)
  have apart := part_apart req foundTy
  have hNoRef := req.pok.noRef
  have hInside := req.pok.inside
  exact
    { grows := Nat.le_refl _
      holds := part_holds_over_mem req foundTy apart
      srcBelow := foundTy.below
      destBelow := fun n h => by
        simp only [destReads, List.mem_singleton] at h
        subst h
        exact Nat.lt_of_lt_of_le aBelow (req.grows.trans g₁).slots
      fits := by
        cases hPty : p.write.part.1.1 <;> simp only [destFits, Lower.Ty.holdsRef, hPty] at hNoRef ⊢
        all_goals
          first
          | rfl
          | exact hNoRef
          | cases hNoRef
      room := fun a' o' h pos => by
        cases h
        obtain ⟨fits, writable⟩ := DestOk.room req.ok.ready (ty := p.write.building.ty) (by omega)
        have hFitsSub :
          (p.afterAtom.frame.slots p.write.building.addr).toNat +
              (p.write.building.offset + p.write.part.1.2) +
              p.write.part.1.1.size width ≤
            2 ^ width.bits := by
          rw [slotsV _ aBelow]
          omega
        refine ⟨hFitsSub, ?_⟩
        show p.write.fst.mem.writable _ _ = true
        rw [req.now.2.mem, writable_writeBytes, slotsV _ aBelow, ← Nat.add_assoc]
        exact writable_within writable hInside
      pairApart := by simp
      memApart := fun t o' b' p' hs hd => by
        cases hd
        rcases Nat.eq_zero_or_pos (p.write.part.1.1.size width) with zero | pos
        · omega
        · have hAp := apart t o' hs pos
          simp only [Building.base] at hAp
          dsimp only
          rw [slotsV _ aBelow]
          omega }

/-- Memory-overlay assumptions for `part_written_mem`. Proof-only evidence. -/
private structure PartMemUpdate {width : Width} (c : PartWriteCtx width)
    (afterAtom fst' : Flat.State width.bits) (bytes : List UInt8) : Prop where
  /-- pre-allocated slots are preserved in `afterAtom` -/
  slotsEq :
    ∀ n, n < c.building.alloc.nextSlot → afterAtom.frame.slots n = c.building.fst.frame.slots n
  /-- part value encodes to `bytes` -/
  enc : Ty.encodeIn width (homeIn c.building.run c.building.scope) c.part.1.1 c.val = some bytes
  /-- resulting memory writes `bytes` at the part's destination offset -/
  memEq :
    fst'.mem =
      c.fst.mem.writeBytes
        (effectiveAddr (afterAtom.frame.slots c.building.addr) (c.building.offset + c.part.1.2))
        bytes

/-- Shows that overlaying a copied part over `c.fst.mem` yields `overlay c.bytes c.part.1.2 bytes`. -/
private theorem part_written_mem {c : PartWriteCtx width} {afterAtom fst' : Flat.State width.bits}
    {bytes : List UInt8} (req : PartWriteReq c) (upd : PartMemUpdate c afterAtom fst' bytes) :
    fst'.mem =
      c.building.fst.mem.writeBytes c.building.base (overlay c.bytes c.part.1.2 bytes) := by
  have aBelow := req.ok.ready.dest.reads c.building.addr (by simp [destReads])
  have blen := Ty.encodeIn_length width _ c.part.1.1 c.val bytes upd.enc
  rw [upd.memEq]
  show c.fst.mem.writeBytes _ bytes = _
  rw [req.now.2.mem]
  rcases Nat.eq_zero_or_pos (c.part.1.1.size width) with zero | pos
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (blen.trans zero)
    simp [overlay, writeBytes_nil]
  · have hInside := req.pok.inside
    obtain ⟨fits, -⟩ := DestOk.room req.ok.ready (ty := c.building.ty) (by omega)
    have hBaseEq :
      (c.building.fst.frame.slots c.building.addr).toNat + (c.building.offset + c.part.1.2) =
        c.building.base + c.part.1.2 := by
      simp [Building.base]
      omega
    have hNowLen := req.now.1
    rw [upd.slotsEq _ aBelow, effectiveAddr_ofNat (by omega) rfl, hBaseEq,
      writeBytes_inside c.building.fst.mem c.building.base c.part.1.2 c.bytes bytes (by omega)]
    rfl

/-- The code of one part copies the atom's value over the part's bytes and changes nothing else
but temporaries. -/
private theorem part_written {c : PartWriteCtx width} (req : PartWriteReq c) :
    ∃ res, PartWriteOut c.building c.part c.val c.bytes c.fst c.mid c.after c.code res := by
  have lowered := req.lowered
  simp only [partWrite] at lowered
  obtain ⟨rSrc, stepSrc⟩ := BuildBindStep.of_bind lowered
  obtain ⟨rCp, stepCp⟩ := BuildBindStep.of_bind stepSrc.next
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 stepCp.next
  have tyEq := atomSrc_typed req.ok.agrees req.pok.typed stepSrc.first
  have copyOk := stepCp.first
  rw [req.ok.ready.inv.scopeWidth] at copyOk
  have g₁ := grows_atomSrc c.building.scope c.part.2 c.mid rSrc.val rSrc.mid stepSrc.first
  have toV : OnlyFresh c.building.alloc c.building.fst { c.fst with mem := c.building.fst.mem } :=
    ⟨req.now.2.slots, req.now.2.dataAddr, rfl, req.now.2.world, req.now.2.cost⟩
  obtain ⟨afterAtom, found⟩ :=
    atomSrc_found ((toV.inv req.ok.ready.inv).realloc (req.ok.ready.inv.allocated.grow req.grows))
      stepSrc.first req.value
  have foundTy :
    AtomFound c.building.run c.building.scope c.mid rSrc.mid rSrc.val.1
      { c.fst with mem := c.building.fst.mem } afterAtom c.part.1.1 c.val rSrc.val.2.1 := by
    rw [← tyEq]
    exact found
  have slotsV :
    ∀ n, n < c.building.alloc.nextSlot → afterAtom.frame.slots n = c.building.fst.frame.slots n :=
    fun n lt =>
    (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt req.grows.slots)).trans (req.now.2.slots n lt)
  have hCopyReady :=
    part_copy_ready (p := ⟨c, afterAtom, rSrc.val.1, rSrc.val.2.1, rSrc.mid⟩) req g₁ foundTy
  obtain ⟨fst', charged, hOut⟩ :=
    copy_stored (ctx := c.building.run.flat) (alloc := rSrc.mid) hCopyReady copyOk
  obtain ⟨bytes, enc, fresh⟩ := hOut.2.2
  have blen := Ty.encodeIn_length width _ c.part.1.1 c.val bytes enc
  have hWorkLe : c.mid.work + charged ≤ c.after.work := by
    have hW1 := g₁.work
    have hW2 := hOut.1
    dsimp only at hW2
    rw [← hAfter]
    omega
  have hReachSrc :
    Reaches c.building.run.flat rSrc.val.1 c.fst { afterAtom with mem := c.fst.mem } :=
    atomSrc_memFree (r :=
      ⟨c.building.run.flat, { c.fst with mem := c.building.fst.mem }, afterAtom, c.building.scope,
        c.part.2, c.mid, rSrc.mid, rSrc.val.1, rSrc.val.2.1, rSrc.val.2.2⟩)
      stepSrc.first found.reach c.fst.mem
  have hLenOv : (overlay c.bytes c.part.1.2 bytes).length = c.building.ty.size width := by
    have hNowLen := req.now.1
    have hInside := req.pok.inside
    simp only [overlay, List.length_append, List.length_take, List.length_drop]
    omega
  have hSeqReach :
    Reaches c.building.run.flat c.code c.fst { fst' with cost := fst'.cost + charged } := by
    rw [← hCode]
    exact hReachSrc.seq hOut.2.1
  exact
    ⟨⟨fst', charged, bytes⟩, hWorkLe, hSeqReach, enc, hLenOv, fun n lt =>
      (fresh.slots n (Nat.lt_of_lt_of_le lt (req.grows.trans g₁).slots)).trans (slotsV n lt),
      fresh.dataAddr.trans (foundTy.fresh.dataAddr.trans req.now.2.dataAddr),
      part_written_mem req ⟨slotsV, enc, fresh.mem⟩,
      fresh.world.trans (foundTy.fresh.world.trans req.now.2.world),
      fresh.cost.trans (foundTy.fresh.cost.trans req.now.2.cost)⟩

/-- State, byte buffer, and charge produced by writing all parts of a `Building`. -/
private structure PartsWriteRes (width : Width) where
  /-- Flat state after writing all parts -/
  fst' : Flat.State width.bits
  /-- resulting byte buffer -/
  bytes : List UInt8
  /-- total loop iterations charged -/
  charged : Nat

/-- Post-state of `parts_written`. Proof-only evidence. -/
private structure PartsWriteOut {width : Width} (b : Building width)
    (items : List ((Ty × Nat) × Atom)) (vs : List Val) (L : List UInt8)
    (fst : Flat.State width.bits) (mid after : Alloc) (codes : List Flat.Stmt)
    (res : PartsWriteRes width) : Prop where
  /-- work budget accounts for `res.charged` -/
  workLe : mid.work + res.charged ≤ after.work
  /-- lowered statements reach `res.fst'` with `res.charged` extra cost -/
  reach : Reaches b.run.flat (seqs codes) fst { res.fst' with cost := res.fst'.cost + res.charged }
  /-- `writeParts` produces `res.bytes` -/
  written :
    writeParts width (homeOf := homeIn b.run b.scope) ((items.map (·.1)).zip vs) L = some res.bytes
  /-- `Building.At` holds for `res.bytes` and `res.fst'` -/
  atAfter : b.At res.bytes res.fst'

/-- The code of the parts of a value, one after another, writes each part's encoding over the
bytes so far. -/
private theorem parts_written {b : Building width} (ok : b.Ok) :
    ∀ (items : List ((Ty × Nat) × Atom)) (vs : List Val) {L : List UInt8}
      {fst : Flat.State width.bits} {mid after : Alloc} {codes : List Flat.Stmt},
      (∀ p ∈ items, PartOk b.ctx width b.ty p) →
        (items.map (·.2)).mapM (Atom.eval width b.st.cells) = some vs →
        b.At L fst →
        Alloc.Grows b.alloc mid →
        items.mapM (partWrite b.scope b.addr b.offset) mid = .ok (codes, after) →
        ∃ res, PartsWriteOut b items vs L fst mid after codes res
  | [], vs, L, fst, _, _, _, _, values, now, _, lowered => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at values
    simp only [List.mapM_nil, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨⟨fst, L, 0⟩, Nat.le_refl _, Reaches.skip fst, by simp [writeParts], now⟩
  | p :: items, vs, L, fst, mid, after, codes, oks, values, now, grows, lowered => by
    simp only [List.mapM_cons] at lowered
    obtain ⟨rHead, stepHead⟩ := BuildBindStep.of_bind lowered
    obtain ⟨rTail, stepTail⟩ := BuildBindStep.of_bind stepHead.next
    obtain ⟨hCodes, hAfter⟩ := M.pure_ok.1 stepTail.next
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at values
    obtain ⟨v, hv, hTail⟩ := values
    obtain ⟨vs', hvs, rfl⟩ := hTail
    obtain ⟨res₁, hOut₁⟩ :=
      part_written (c := ⟨b, p, v, L, fst, mid, rHead.mid, rHead.val⟩)
        ⟨ok, oks p (by simp), hv, now, grows, stepHead.first⟩
    have hGrowsPart : Grows (partWrite b.scope b.addr b.offset p) := by
      unfold partWrite
      grows
    have hPartGrows : Alloc.Grows mid rHead.mid := hGrowsPart _ _ _ stepHead.first
    obtain ⟨res₂, hOut₂⟩ :=
      parts_written ok items vs' (fun q hq => oks q (by simp [hq])) hvs hOut₁.atAfter
        (grows.trans hPartGrows) stepTail.first
    have hWork : mid.work + (res₂.charged + res₁.charged) ≤ after.work := by
      have h1 := hOut₁.workLe
      have h2 := hOut₂.workLe
      dsimp only at h1
      rw [← hAfter]
      omega
    refine ⟨⟨res₂.fst', res₂.bytes, res₂.charged + res₁.charged⟩, hWork, ?_, ?_, hOut₂.atAfter⟩
    · rw [← hCodes]
      simpa [Nat.add_assoc] using Reaches.seqs_cons hOut₁.reach (hOut₂.reach.addCost res₁.charged)
    · simp [writeParts, hOut₁.enc, hOut₂.written]

/-! ## Structures and arrays -/

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp at h
    simp [← h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, hTail⟩ := h
    obtain ⟨_, hs, rfl⟩ := hTail
    simp [mapM_length hs]

/-- A construction the types accept builds a structure or an array without references from atoms
of its parts' types. -/
public theorem typed_mk {ctx : Check.Ctx} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) :
    t = some ty ∧
      Lower.Ty.holdsRef ty = false ∧
      ∃ tys,
        Check.checkArgs ctx tys args = .ok () ∧
          ((∃ fields name, ty = .struct fields name ∧ tys = fields.toList) ∨
            ∃ elem n, ty = .arr elem n ∧ tys = List.replicate n elem) := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases ty <;> simp only [] at h <;> (repeat' split at h) <;> cases h
  · cases ‹Unit›
    refine ⟨rfl, ?_, _, ‹_›, .inr ⟨_, _, rfl, rfl⟩⟩
    simp only [Lower.Ty.holdsRef, Bool.not_eq_true] at *
    assumption
  · cases ‹Unit›
    refine ⟨rfl, ?_, _, ‹_›, .inl ⟨_, _, rfl, rfl⟩⟩
    simp only [Lower.Ty.holdsRef, Bool.not_eq_true] at *
    assumption

/-- When a destination is not in memory, the tick-or-`memDest` dispatch only succeeds for `.none`
with `.tick 1`. -/
private theorem notMem_tick {low : Lowered} {msg : String} {k : Nat × Nat → M Flat.Stmt}
    (notMem : ∀ a o, low.dest ≠ .mem a o)
    (h :
      (match low.dest with
          | .none => (pure (.tick 1) : M Flat.Stmt)
          | _ => memDest low.dest msg >>= k)
          low.before =
        .ok (low.code, low.after)) :
    low.dest = .none ∧ low.code = .tick 1 := by
  cases hd : low.dest with
  | none =>
    simp only [hd, M.pure_ok] at h
    exact ⟨rfl, h.1.symm⟩
  | mem a o => exact (notMem a o hd).elim
  | slot _
  | pair _
  | wide _ _ => simp [hd, memDest, M.bind_ok] at h

/-- Result produced by the memory-building branch of `Before.built`. -/
public structure BuiltMemRes (width : Width) where
  /-- code executed after the initial `.tick 1` -/
  rest : Flat.Stmt
  /-- Flat state before adding loop cost -/
  fst' : Flat.State width.bits
  /-- encoded bytes of the built value -/
  bytes : List UInt8
  /-- loop iterations charged after the tick -/
  charged : Nat

/-- Post-state of the memory branch of `Before.built`. Proof-only evidence. -/
public structure BuiltMemOut {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (v : Val) (a o : Nat)
    (res : BuiltMemRes width) : Prop where
  /-- overall lowered statement is `.seq (.tick 1) res.rest` -/
  codeEq : low.code = .seq (.tick 1) res.rest
  /-- charged iterations fit in `low.after.work` -/
  workLe : res.charged ≤ low.after.work
  /-- `res.rest` reaches `res.fst'` with `res.charged` extra cost -/
  reach :
    Reaches run.flat res.rest { fst with cost := fst.cost + 1 }
      { res.fst' with cost := res.fst'.cost + res.charged }
  /-- value encodes to `res.bytes` -/
  enc : Ty.encodeIn width (homeIn run low.scope) ty v = some res.bytes
  /-- `Building.At` holds for `res.bytes` and `res.fst'` -/
  atAfter :
    Building.At
      ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o, chk.ctx⟩
      res.bytes res.fst'

/-- Obligations needed by `Before.built` to finish a value constructed in memory. Proof-only
evidence. -/
public structure BuildPlan {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (v : Val) : Prop where
  /-- checked type is `some ty` -/
  chkTy : chk.ty = some ty
  /-- unit type forces unit value -/
  unit : ty = .unit → v = .unit
  /-- non-memory destination reduces to `.none` with `.tick 1` -/
  other : (∀ a o, low.dest ≠ .mem a o) → low.dest = .none ∧ low.code = .tick 1
  /-- memory destination builds `v` via `BuiltMemOut` -/
  mem :
    ∀ a o,
      low.dest = .mem a o →
        Building.Ok
          ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o,
            chk.ctx⟩ →
        ∃ res, BuiltMemOut run low chk st fst ty v a o res

/-- A term that builds its value in memory finishes with it: with no destination its code is
the tick, which `plan.other` gives, and at a destination in memory its code after the tick leaves
the value's encoding over the destination's bytes and changes nothing else but temporaries. -/
public theorem Before.built {low : Lowered} {chk : Checked} {e : Exp}
    (before : Before run low chk e st fst) (plan : BuildPlan run low chk st fst ty v) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal v, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  have start := before.start plan.chkTy
  have ready :
    StoreReady run low.scope low.before st.tick { fst with cost := fst.cost + 1 } ty low.dest :=
    ⟨start.inv, start.dest,
      Nat.le_trans
        (lowerExp_grows e low.scope low.dest low.before low.code low.after before.lowered).size
        start.fits⟩
  have hStored :
    ∃ fst' charged,
      charged ≤ low.after.work ∧
        Reaches run.flat low.code fst { fst' with cost := fst'.cost + charged } ∧
        Stored (homeIn run low.scope) low.before ty v { fst with cost := fst.cost + 1 } fst'
          low.dest := by
    by_cases isMem : ∃ a o, low.dest = .mem a o
    · obtain ⟨a, o, hd⟩ := isMem
      rw [hd] at ready ⊢
      obtain ⟨res, hMem⟩ := plan.mem a o hd ⟨ready, before.agrees⟩
      have hCodeReach :
        Reaches run.flat low.code fst { res.fst' with cost := res.fst'.cost + res.charged } := by
        rw [hMem.codeEq]
        exact (Reaches.tick fst 1).seq hMem.reach
      refine ⟨res.fst', res.charged, hMem.workLe, hCodeReach, res.bytes, hMem.enc, ?_⟩
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
      · have hNil : res.bytes = [] := List.eq_nil_of_length_eq_zero (hMem.atAfter.1.trans zero)
        have hFresh := hMem.atAfter.2
        rw [hNil, writeBytes_nil] at hFresh ⊢
        exact hFresh
      · rw [effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl]
        exact hMem.atAfter.2
    · obtain ⟨hd, hCode⟩ := plan.other fun a o h => isMem ⟨a, o, h⟩
      rw [hd, hCode]
      exact
        ⟨{ fst with cost := fst.cost + 1 }, 0, Nat.zero_le _, Reaches.tick fst 1,
          OnlyFresh.refl _ _⟩
  obtain ⟨fst', charged, hStep⟩ := hStored
  obtain ⟨fuel, ran⟩ := hStep.2.1
  have finish :=
    (stored_finish ready hStep.2.2 plan.unit).charge (d := charged)
      (by
        simpa [hStep.2.2.cost, State.tick] using
          charge_le before.inv.cost (Nat.le_trans hStep.1 before.workFits))
  refine ⟨fuel, ?_⟩
  rw [ran, plan.chkTy]
  exact finish.restart rfl rfl

/-- Post-state of `zero_built`. Proof-only evidence. -/
private structure ZeroBuiltOut {width : Width} (b : Building width) (zero : Flat.Stmt) (a₃ : Alloc)
    (fst₂ : Flat.State width.bits) (c₂ : Nat) : Prop where
  /-- loop charge fits in `a₃.work` -/
  workLe : c₂ ≤ a₃.work
  /-- zero-fill reaches `fst₂` with `c₂` extra cost -/
  reach : Reaches b.run.flat zero b.fst { fst₂ with cost := fst₂.cost + c₂ }
  /-- destination bytes are zero-filled -/
  atZero : b.At (Layout.zeros (b.ty.size width)) fst₂

/-- Zero-filling the destination bytes reaches `Building.At` of zeros, shared by `mk_sim` and
`ctor_sim`. -/
private theorem zero_built {width : Width} {b : Building width} (ok : b.Ok) {zero : Flat.Stmt}
    {a₃ : Alloc}
    (zeroOk : zeroBytes width.bytes (b.ty.size width) b.addr b.offset b.alloc = .ok (zero, a₃)) :
    ∃ fst₂ c₂, ZeroBuiltOut b zero a₃ fst₂ c₂ := by
  have bits := width.valid
  have room := fun pos => DestOk.room ok.ready (ty := b.ty) pos
  obtain ⟨fst₂, c₂, hZero⟩ :=
    zeroBytes_reaches (ctx := b.run.flat) zeroOk
      { bits
        below := ok.ready.dest.reads b.addr (by simp [destReads])
        fits := fun pos => (room pos).1
        writable := by
          rcases Nat.eq_zero_or_pos (b.ty.size width) with zero | pos
          · simp [zero, Memory.writable]
          · exact (room pos).2 }
  have hWork : c₂ ≤ a₃.work := by
    have hG := (grows_zeroBytes width.bytes (b.ty.size width) b.addr b.offset _ _ _ zeroOk).work
    have hLe := hZero.workFits
    omega
  exact
    ⟨fst₂, c₂, hWork, hZero.reaches, by
      simpa [Layout.zeros, Building.At, Building.base] using hZero.fresh⟩

/-- Lowered pieces extracted from `lowerMk` for a structure or array. -/
private structure MkPartsData where
  /-- `(type, offset)` list for each part -/
  parts : List (Ty × Nat)
  /-- zero-fill statement -/
  zero : Flat.Stmt
  /-- per-part copy statements -/
  writes : List Flat.Stmt
  /-- allocator state after zero-fill -/
  a₃ : Alloc

/-- Proof that `lowerMk` decomposed into `d` and `writeParts` yields `Ty.encodeIn`. Proof-only
evidence. -/
private structure MkPartsPlan {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (ty : Ty) (args : List Atom) (vs : List Val) (a o : Nat) (d : MkPartsData) : Prop where
  /-- one part entry per argument -/
  lenEq : d.parts.length = args.length
  /-- every part satisfies `PartOk` -/
  oks : ∀ p ∈ d.parts.zip args, PartOk chk.ctx width ty p
  /-- destination zero-fill lowered to `d.zero` -/
  zeroOk : zeroBytes width.bytes (ty.size width) a o low.before = .ok (d.zero, d.a₃)
  /-- per-part writes lowered to `d.writes` -/
  writesOk : (d.parts.zip args).mapM (partWrite low.scope a o) d.a₃ = .ok (d.writes, low.after)
  /-- full lowered code -/
  codeEq : low.code = seqs ([.tick 1, d.zero] ++ d.writes)
  /-- overlaying all parts over zeros yields the aggregate encoding -/
  encodes :
    ∀ L',
      writeParts width (homeIn run low.scope) (d.parts.zip vs) (Layout.zeros (ty.size width)) =
          some L' →
        Ty.encodeIn width (homeIn run low.scope) ty (.agg vs) = some L'

/-- Unpacked `typed_mk` result with named fields. Proof-only evidence. -/
private structure MkTypedInfo (ctx : Check.Ctx) (ty : Ty) (args : List Atom) (t : Option Ty)
    (tys : List Ty) : Prop where
  /-- checked type is `some ty` -/
  tyEq : t = some ty
  /-- constructed type holds no references -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- arguments match `tys` -/
  checked : Check.checkArgs ctx tys args = .ok ()
  /-- `ty` is either a struct with `fields.toList` or an array with `replicate n elem` -/
  shape :
    (∃ fields name, ty = .struct fields name ∧ tys = fields.toList) ∨
      ∃ elem n, ty = .arr elem n ∧ tys = List.replicate n elem

/-- Unpacks `typed_mk` into a `MkTypedInfo` structure. -/
private theorem MkTypedInfo.of_typed {ctx : Check.Ctx} {ty : Ty} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) : ∃ tys, MkTypedInfo ctx ty args t tys := by
  have raw := typed_mk h
  obtain ⟨tys, hBody⟩ := raw.2.2
  exact ⟨tys, raw.1, raw.2.1, hBody.1, hBody.2⟩

/-- Context for `mk_parts_plan`. -/
private structure MkPartsCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- aggregate type being constructed -/
  ty : Ty
  /-- argument atoms -/
  args : List Atom
  /-- evaluated argument values -/
  vs : List Val
  /-- destination address slot -/
  addr : Nat
  /-- destination byte offset -/
  off : Nat

/-- Evidence for `mk_parts_plan`. Proof-only evidence. -/
private structure MkPartsReq {width : Width} (m : MkPartsCtx width) : Prop where
  /-- scope width matches `width` -/
  scopeWidth : m.low.scope.width = width
  /-- expression is well-typed -/
  typed : Check.typeOf m.chk.ctx (.mk m.ty m.args) = .ok m.chk.ty
  /-- values match arguments in length -/
  vsLen : m.vs.length = m.args.length
  /-- `lowerMk` succeeded at `.mem m.addr m.off` -/
  lowered :
    lowerMk m.low.scope m.ty m.args (.mem m.addr m.off) m.low.before = .ok (m.low.code, m.low.after)

/-- Bundled hypotheses for `mk_parts_struct`. Proof-only evidence. -/
private structure MkStructReq {width : Width} (m : MkPartsCtx width) (d : MkPartsData)
    (fields : TyList) (linear : Bool) : Prop where
  /-- shared `mk_parts_plan` requirements -/
  req : MkPartsReq m
  /-- aggregate type is `.struct fields linear` -/
  tyEq : m.ty = .struct fields linear
  /-- struct holds no references -/
  noRef : Lower.Ty.holdsRef (.struct fields linear) = false
  /-- arguments type-check against `fields.toList` -/
  checked : Check.checkArgs m.chk.ctx fields.toList m.args = .ok ()
  /-- parts list matches field offsets -/
  partsEq : d.parts = fields.toList.zip (fields.fieldOffsets m.low.scope.width)
  /-- zero-fill lowered to `d.zero` -/
  zeroOk : zeroBytes width.bytes (m.ty.size width) m.addr m.off m.low.before = .ok (d.zero, d.a₃)
  /-- per-part writes lowered to `d.writes` -/
  writesOk :
    (d.parts.zip m.args).mapM (partWrite m.low.scope m.addr m.off) d.a₃ =
      .ok (d.writes, m.low.after)
  /-- lowered code is tick, zero, and writes -/
  codeEq : m.low.code = seqs ([.tick 1, d.zero] ++ d.writes)

/-- Verifies the `MkPartsPlan` obligations for a structure construction. -/
private theorem mk_parts_struct {m : MkPartsCtx width} {d : MkPartsData} {fields : TyList}
    {linear : Bool} (s : MkStructReq m d fields linear) :
    MkPartsPlan m.run m.low m.chk m.ty m.args m.vs m.addr m.off d := by
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok s.checked
  have hPartsEq := s.partsEq
  have scopeWidth := s.req.scopeWidth
  refine
    ⟨by simpa [hPartsEq, TyList.fieldOffsets, fieldOffsets_length, scopeWidth] using tysLen,
      fun p hp => ?_, s.zeroOk, s.writesOk, s.codeEq, fun L' write => ?_⟩
  · rw [hPartsEq] at hp
    have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
    have hp₁ := (List.of_mem_zip hp).1
    simp only [TyList.fieldOffsets, scopeWidth] at hp₁
    rw [← List.zip_map_left,
      List.map_fst_zip (by simp [TyList.fieldOffsets, fieldOffsets_length, scopeWidth])] at typedP
    rw [s.tyEq]
    exact
      ⟨tysOk _ typedP,
        Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using s.noRef) _
          (List.of_mem_zip hp₁).1,
        Nat.le_trans (fields_inside width fields 0 _ hp₁)
          (Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))⟩
  · simp only [hPartsEq, TyList.fieldOffsets, scopeWidth] at write
    rw [s.tyEq] at write ⊢
    obtain ⟨bytes, enc, rfl⟩ :=
      writeParts_fields fields m.vs 0 _ L'
        (by simpa [fieldOffsets_length] using s.req.vsLen.trans tysLen.symm)
        (by
          simpa [Layout.zeros, Ty.size, Ty.shape, Layout.structShape] using
            Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))
        (fun i h _ _ => by simp [Layout.zeros]) write
    simp [Ty.encodeIn, enc, overlay, Layout.zeros, List.drop_replicate, Ty.size, Ty.shape]

/-- Bundled hypotheses for `mk_parts_arr`. Proof-only evidence. -/
private structure MkArrReq {width : Width} (m : MkPartsCtx width) (d : MkPartsData) (elem : Ty)
    (n : Nat) : Prop where
  /-- shared `mk_parts_plan` requirements -/
  req : MkPartsReq m
  /-- aggregate type is `.arr elem n` -/
  tyEq : m.ty = .arr elem n
  /-- array holds no references -/
  noRef : Lower.Ty.holdsRef (.arr elem n) = false
  /-- arguments type-check against `List.replicate n elem` -/
  checked : Check.checkArgs m.chk.ctx (List.replicate n elem) m.args = .ok ()
  /-- parts list matches element offsets -/
  partsEq : d.parts = (List.range n).map (fun i => (elem, i * elem.size m.low.scope.width))
  /-- zero-fill lowered to `d.zero` -/
  zeroOk : zeroBytes width.bytes (m.ty.size width) m.addr m.off m.low.before = .ok (d.zero, d.a₃)
  /-- per-part writes lowered to `d.writes` -/
  writesOk :
    (d.parts.zip m.args).mapM (partWrite m.low.scope m.addr m.off) d.a₃ =
      .ok (d.writes, m.low.after)
  /-- lowered code is tick, zero, and writes -/
  codeEq : m.low.code = seqs ([.tick 1, d.zero] ++ d.writes)

/-- Verifies the `MkPartsPlan` obligations for an array construction. -/
private theorem mk_parts_arr {m : MkPartsCtx width} {d : MkPartsData} {elem : Ty} {n : Nat}
    (s : MkArrReq m d elem n) : MkPartsPlan m.run m.low m.chk m.ty m.args m.vs m.addr m.off d := by
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok s.checked
  have hPartsEq := s.partsEq
  have scopeWidth := s.req.scopeWidth
  refine
    ⟨by simpa [hPartsEq, List.length_replicate] using tysLen, fun p hp => ?_, s.zeroOk, s.writesOk,
      s.codeEq, fun L' write => ?_⟩
  · rw [hPartsEq] at hp
    have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
    rw [← List.zip_map_left] at typedP
    obtain ⟨⟨pt, poff⟩, arg⟩ := p
    obtain ⟨i, lt, hi⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    simp only [List.map_map, Function.comp_def, List.map_const', List.length_range] at typedP
    have hMul :=
      Nat.mul_le_mul_right (elem.shape width).size
        (show i + 1 ≤ n by
          have := List.mem_range.1 lt
          omega)
    rw [s.tyEq]
    exact
      ⟨tysOk _ typedP, by simpa [Lower.Ty.holdsRef] using s.noRef, by
        simpa [scopeWidth, Ty.size, Ty.shape, Nat.add_mul] using hMul⟩
  · simp only [hPartsEq, scopeWidth] at write
    rw [s.tyEq] at write ⊢
    have hVsLen := s.req.vsLen
    have nLen : m.vs.length = n := by
      simp at tysLen
      omega
    have hLenOk :
      0 + m.vs.length * elem.size width ≤ (Layout.zeros ((Ty.arr elem n).size width)).length := by
      simp only [Layout.zeros, List.length_replicate, Ty.size, Ty.shape, nLen]
      omega
    obtain ⟨chunks, hch, rfl⟩ :=
      writeParts_elems (width := width) (elem := elem) m.vs 0
        (Layout.zeros ((Ty.arr elem n).size width)) L' hLenOk
        (fun i h _ _ => by simp [Layout.zeros]) (by simpa [nLen] using write)
    have flen := mapM_flatten_length (Ty.encodeIn_length width _ elem) m.vs chunks hch
    simp [Ty.encodeIn, nLen, hch, overlay, Layout.zeros, List.drop_replicate, flen, Ty.size,
      Ty.shape]

/-- Extracts `MkPartsPlan` for a structure or array construction lowered to memory. -/
private theorem mk_parts_plan {m : MkPartsCtx width} (req : MkPartsReq m) :
    ∃ d, MkPartsPlan m.run m.low m.chk m.ty m.args m.vs m.addr m.off d := by
  obtain ⟨tys, hInfo⟩ := MkTypedInfo.of_typed req.typed
  have lowered := req.lowered
  have scopeWidth := req.scopeWidth
  rcases hInfo.shape with ⟨fields, name, hTy, hTys⟩ | ⟨elem, n, hTy, hTys⟩
  all_goals
    have hNoRef := hInfo.noRef
    have hChecked := hInfo.checked
    rw [hTy] at lowered hNoRef
    rw [hTys] at hChecked
    simp only [lowerMk, memDest] at lowered
    obtain ⟨r1, s1⟩ := BuildBindStep.of_bind lowered
    obtain ⟨hV1, hM1⟩ := M.pure_ok.1 s1.first
    have hN1 := s1.next
    rw [← hV1, ← hM1] at hN1
    obtain ⟨rParts, s2⟩ := BuildBindStep.of_bind hN1
    have hRest := s2.next
    split at hRest
    · simp [M.bind_ok] at hRest
    obtain ⟨rZero, sZero⟩ := BuildBindStep.of_bind hRest
    obtain ⟨rWr, sWr⟩ := BuildBindStep.of_bind sZero.next
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sWr.next
    have hPartsEq : rParts.val = _ := (M.pure_ok.1 s2.first).1.symm
    have hA1 : rParts.mid = m.low.before := (M.pure_ok.1 s2.first).2.symm
    have zeroOk := sZero.first
    rw [hA1, scopeWidth, ← hTy] at zeroOk
    have writesOk := sWr.first
    rw [hAfter] at writesOk
    refine ⟨⟨rParts.val, rZero.val, rWr.val, rZero.mid⟩, ?_⟩
  · exact mk_parts_struct ⟨req, hTy, hNoRef, hChecked, hPartsEq, zeroOk, writesOk, hCode.symm⟩
  · exact mk_parts_arr ⟨req, hTy, hNoRef, hChecked, hPartsEq, zeroOk, writesOk, hCode.symm⟩

/-- A structure or an array built from atoms is encoded at the destination: its code writes
zeros over the value's bytes, then each part's encoding at its offset. -/
public theorem mk_sim (width : Width) (ty : Ty) (args : List Atom) :
    ExpSim width (.mk ty args) := by
  intro run low chk st fst out before eval
  obtain ⟨tys, hInfo⟩ := MkTypedInfo.of_typed before.typed
  obtain ⟨vs, values, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  rw [before.inv.runOk.coreWidth] at values
  have lowered := before.lowered
  simp only [lowerExp_mk, lowerMk] at lowered
  have hUnit : ty = .unit → Val.agg vs = .unit := by
    rcases hInfo.shape with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
  refine
    before.built ⟨hInfo.tyEq, hUnit, fun notMem => notMem_tick notMem lowered, fun a o hd ok => ?_⟩
  have hLoweredMem := before.lowered
  simp only [lowerExp_mk, hd] at hLoweredMem
  obtain ⟨d, plan⟩ :=
    mk_parts_plan (m := ⟨run, low, chk, ty, args, vs, a, o⟩)
      ⟨before.inv.scopeWidth, before.typed, mapM_length values, hLoweredMem⟩
  obtain ⟨fst₂, c₂, hZero⟩ := zero_built ok plan.zeroOk
  have hPartsLen := plan.lenEq
  dsimp only at hPartsLen
  have hMapSnd : ((d.parts.zip args).map (·.2)).mapM (Atom.eval width st.cells) = some vs := by
    rw [List.map_snd_zip (by omega)]
    exact values
  obtain ⟨res, hParts⟩ :=
    parts_written ok (d.parts.zip args) vs plan.oks hMapSnd hZero.atZero
      (grows_zeroBytes width.bytes (ty.size width) a o _ _ _ plan.zeroOk) plan.writesOk
  have hWrite := hParts.written
  rw [List.map_fst_zip (by omega)] at hWrite
  have hWork : res.charged + c₂ ≤ low.after.work := by
    have h1 := hZero.workLe
    have h2 := hParts.workLe
    dsimp only at h1 h2
    omega
  have hCodeEq : low.code = .seq (.tick 1) (seqs (d.zero :: d.writes)) := by
    rw [plan.codeEq]
    rfl
  refine
    ⟨⟨seqs (d.zero :: d.writes), res.fst', res.bytes, res.charged + c₂⟩, hCodeEq, hWork, ?_,
      plan.encodes res.bytes hWrite, hParts.atAfter⟩
  simpa [Nat.add_assoc] using Reaches.seqs_cons hZero.reach (hParts.reach.addCost c₂)

/-! ## Enum values -/

/-- Type-checking witness for a constructor expression: the type is an enum whose `tag` payload
matches `payload`. Proof-only evidence. -/
public abbrev CtorTyped (ctx : Check.Ctx) (ty : Ty) (tag : Nat) (payload : Atom) (payloads : TyList)
    (linear : Bool) (pty : Ty) : Prop :=
  ty = .enum payloads linear ∧ payloads.get? tag = some pty ∧ Check.atomTy ctx payload = .ok pty

/-- A constructor the types accept builds an enum value without references from an atom of its
payload's type. -/
public theorem typed_ctor {ctx : Check.Ctx} {tag : Nat} {payload : Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    t = some ty ∧
      Lower.Ty.holdsRef ty = false ∧
      ∃ payloads name pty, CtorTyped ctx ty tag payload payloads name pty := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases ty <;> simp only [] at h <;> (repeat' split at h) <;> cases h
  refine ⟨rfl, ?_, _, _, _, rfl, ‹_›, Borrow.NoAlias.expectAtom_ok ‹_›⟩
  simp only [Lower.Ty.holdsRef, Bool.not_eq_true] at *
  assumption

/-- Unpacked `typed_ctor` data fields. -/
private structure CtorTypedData where
  /-- enum payload type list -/
  payloads : TyList
  /-- linearity flag -/
  linear : Bool
  /-- payload type at `tag` -/
  pty : Ty

/-- Unpacked `typed_ctor` evidence with named projections. Proof-only evidence. -/
private structure CtorTypedInfo (ctx : Check.Ctx) (ty : Ty) (tag : Nat) (payload : Atom)
    (t : Option Ty) (d : CtorTypedData) : Prop where
  /-- checked type is `some ty` -/
  chkTy : t = some ty
  /-- enum holds no references -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- `ty` is `.enum d.payloads d.linear` -/
  tyEq : ty = .enum d.payloads d.linear
  /-- `tag` selects payload type `d.pty` -/
  getTag : d.payloads.get? tag = some d.pty
  /-- payload atom has type `d.pty` -/
  atomTyped : Check.atomTy ctx payload = .ok d.pty

/-- Unpacks `typed_ctor` into `CtorTypedData` and `CtorTypedInfo`. -/
private theorem CtorTypedInfo.of_typed {ctx : Check.Ctx} {ty : Ty} {tag : Nat} {payload : Atom}
    {t : Option Ty} (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    ∃ d, CtorTypedInfo ctx ty tag payload t d := by
  have raw := typed_ctor h
  obtain ⟨payloads, linear, hPay⟩ := raw.2.2
  obtain ⟨pty, hBody⟩ := hPay
  exact ⟨⟨payloads, linear, pty⟩, raw.1, raw.2.1, hBody.1, hBody.2.1, hBody.2.2⟩

/-- The payload of constructor `tag` is encoded as the payload type of that constructor. -/
public theorem encodeAtIn_eq {homeOf : Path → Option PathHome} :
    ∀ (payloads : TyList) (tag : Nat) (v : Val),
      TyList.encodeAtIn width homeOf payloads tag v =
        (payloads.get? tag).bind fun pty => Ty.encodeIn width homeOf pty v
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => rfl
  | .cons _ ts, k + 1, v => encodeAtIn_eq ts k v

/-- Lowered pieces unpacked from `lowerCtor` for a memory destination. -/
private structure CtorLowerData where
  /-- zero-fill statement -/
  zero : Flat.Stmt
  /-- allocator after zero-fill -/
  a₃ : Alloc
  /-- tag store width -/
  tagW : Flat.Width
  /-- atom-finding statement -/
  srcCode : Flat.Stmt
  /-- atom source -/
  src : Src
  /-- inferred atom type -/
  aty : Ty
  /-- allocator after `atomSrc` -/
  a₅ : Alloc
  /-- payload copy statement -/
  write : Flat.Stmt

/-- Context shared by `ctor_lower_split`, `ctor_write_tag`, and `ctor_write_mem`. -/
private structure CtorMemCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state before the expression -/
  st : State
  /-- Flat state before the expression -/
  fst : Flat.State width.bits
  /-- enum payload types -/
  payloads : TyList
  /-- enum linearity flag -/
  linear : Bool
  /-- constructor tag -/
  tag : Nat
  /-- payload atom -/
  payload : Atom
  /-- payload type at `tag` -/
  pty : Ty
  /-- evaluated payload value -/
  val : Val
  /-- destination address slot -/
  addr : Nat
  /-- destination byte offset -/
  off : Nat

/-- Building context associated with a `CtorMemCtx`. -/
private def CtorMemCtx.building {width : Width} (c : CtorMemCtx width) : Building width :=
  ⟨c.run, c.low.scope, c.low.before, c.st.tick, { c.fst with cost := c.fst.cost + 1 },
    .enum c.payloads c.linear, c.addr, c.off, c.chk.ctx⟩

/-- Proof that `lowerCtor` decomposed into `d`. Proof-only evidence. -/
private structure CtorLowerSplit {width : Width} (c : CtorMemCtx width) (d : CtorLowerData) :
    Prop where
  /-- tag fits in machine word -/
  tagFits : c.tag < 2 ^ width.bits
  /-- zero-fill lowered to `d.zero` -/
  zeroOk :
    zeroBytes width.bytes ((Ty.enum c.payloads c.linear).size width) c.addr c.off c.low.before =
      .ok (d.zero, d.a₃)
  /-- tag access width equals `width.bytes` -/
  tagBytes : d.tagW.bytes = width.bytes
  /-- payload atom lowered -/
  srcOk : atomSrc c.low.scope c.payload d.a₃ = .ok ((d.srcCode, d.src, d.aty), d.a₅)
  /-- payload copy lowered -/
  copyOk :
    copy c.low.scope.width c.pty d.src
        (.mem c.addr
          (c.off + Layout.payloadOffset c.low.scope.width (c.payloads.shapes c.low.scope.width)))
        d.a₅ =
      .ok (d.write, c.low.after)
  /-- overall lowered statement -/
  codeEq :
    c.low.code =
      seqs [.tick 1, d.zero, .store d.tagW (.slot c.addr) c.off (.imm c.tag), d.srcCode, d.write]

/-- Unpacks `lowerCtor` on a memory destination into `CtorLowerSplit`. -/
private theorem ctor_lower_split {c : CtorMemCtx width} (scopeWidth : c.low.scope.width = width)
    (hpty : c.payloads.get? c.tag = some c.pty)
    (lowered :
      lowerCtor c.low.scope (.enum c.payloads c.linear) c.tag c.payload (.mem c.addr c.off)
          c.low.before =
        .ok (c.low.code, c.low.after)) :
    ∃ d, CtorLowerSplit c d := by
  simp only [lowerCtor, memDest] at lowered
  obtain ⟨_, s1⟩ := BuildBindStep.of_bind lowered
  obtain ⟨hV1, hM1⟩ := M.pure_ok.1 s1.first
  have hN1 := s1.next
  rw [← hV1, ← hM1] at hN1
  obtain ⟨_, s2⟩ := BuildBindStep.of_bind hN1
  obtain ⟨hV2, hM2⟩ := M.pure_ok.1 s2.first
  have hN2 := s2.next
  rw [← hV2, ← hM2, hpty] at hN2
  obtain ⟨_, s3⟩ := BuildBindStep.of_bind hN2
  obtain ⟨hV3, hM3⟩ := M.pure_ok.1 s3.first
  have hRest := s3.next
  rw [← hV3, ← hM3] at hRest
  split at hRest
  · simp [M.bind_ok] at hRest
  next tagFits =>
    obtain ⟨rZero, sZero⟩ := BuildBindStep.of_bind hRest
    obtain ⟨rTag, sTag⟩ := BuildBindStep.of_bind sZero.next
    obtain ⟨rSrc, sSrc⟩ := BuildBindStep.of_bind sTag.next
    obtain ⟨rWr, sWr⟩ := BuildBindStep.of_bind sSrc.next
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sWr.next
    have zeroOk := sZero.first
    have tagOk := sTag.first
    rw [scopeWidth] at zeroOk tagOk tagFits
    obtain ⟨tagBytes, hTagA⟩ := accessOf_ok tagOk
    have tagBytes' : rTag.val.bytes = width.bytes := by
      rcases width.valid with hw | hw <;> cases hT : rTag.val <;>
        simp [Width.bytes, hw, Flat.Width.bytes, hT] at tagBytes ⊢
    have srcOk := sSrc.first
    rw [hTagA] at srcOk
    have copyOk := sWr.first
    rw [hAfter] at copyOk
    have tagLtBits : c.tag < 2 ^ width.bits := by
      rcases width.valid with hw | hw <;> simp [hw] at tagFits ⊢ <;> omega
    exact
      ⟨⟨rZero.val, rZero.mid, rTag.val, rSrc.val.1, rSrc.val.2.1, rSrc.val.2.2, rSrc.mid, rWr.val⟩,
        tagLtBits, zeroOk, tagBytes', srcOk, copyOk, hCode.symm⟩

/-- Post-state after zero-filling and storing the enum tag in `ctor_write_mem`. Proof-only
evidence. -/
private structure CtorTagOut {width : Width} (c : CtorMemCtx width) (d : CtorLowerData)
    (fst₃ : Flat.State width.bits) (c₂ : Nat) : Prop where
  /-- zero-fill loop charge fits in `d.a₃.work` -/
  workLe : c₂ ≤ d.a₃.work
  /-- zero-fill followed by tag store reaches `fst₃` with `c₂` extra cost -/
  reach :
    Reaches c.run.flat (seqs [d.zero, .store d.tagW (.slot c.addr) c.off (.imm c.tag)])
      { c.fst with cost := c.fst.cost + 1 } { fst₃ with cost := fst₃.cost + c₂ }
  /-- destination bytes hold zeros overlaid with the tag at offset 0 -/
  atTag :
    c.building.At
      (overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
        (Memory.natBytes c.tag width.bytes))
      fst₃

/-- Zero-fills the enum destination and stores its tag word. -/
private theorem ctor_write_tag {c : CtorMemCtx width} {d : CtorLowerData} (ok : c.building.Ok)
    (hpty : c.payloads.get? c.tag = some c.pty) (split : CtorLowerSplit c d) :
    ∃ fst₃ c₂, CtorTagOut c d fst₃ c₂ := by
  have payAfter : width.bytes ≤ Layout.payloadOffset width (c.payloads.shapes width) :=
    Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)
  have hMaxSize := maxSize_ge width c.payloads c.tag c.pty hpty
  have payInside :
    Layout.payloadOffset width (c.payloads.shapes width) + c.pty.size width ≤
      (Ty.enum c.payloads c.linear).size width :=
    Nat.le_trans (by omega)
      (Layout.roundUp_ge _ _
        (Nat.lt_of_lt_of_le (_root_.Millipede.Core.Width.bytes_pos width) (Nat.le_max_left _ _)))
  have pos : 0 < (Ty.enum c.payloads c.linear).size width := by
    have := _root_.Millipede.Core.Width.bytes_pos width
    omega
  obtain ⟨fits, writable⟩ := DestOk.room ok.ready pos
  dsimp only [CtorMemCtx.building] at fits writable
  have aBelow := ok.ready.dest.reads c.addr (by simp [CtorMemCtx.building, destReads])
  obtain ⟨fst₂, c₂, hZero⟩ := zero_built ok split.zeroOk
  have fresh₂ := hZero.atZero.2
  have tagLtBits := split.tagFits
  have hFitsAddr : (c.fst.frame.slots c.addr).toNat + c.off < 2 ^ width.bits := by
    rcases width.valid with hw | hw <;> simp [hw] at fits ⊢ <;> omega
  have hStoreWritable :
    fst₂.mem.writable ((c.fst.frame.slots c.addr).toNat + c.off) d.tagW.bytes = true := by
    rw [fresh₂.mem, writable_writeBytes, split.tagBytes]
    exact writable_within (start := 0) (len := width.bytes) writable (by omega)
  have store :=
    Reaches.store (ctx := c.run.flat) (st := fst₂) (width := d.tagW) (base := .slot c.addr)
      (offset := c.off) (src := .imm c.tag)
      (effectiveAddr_ofNat (base := (c.fst.frame.slots c.addr).toNat) hFitsAddr
        (by
          have hSlot := fresh₂.slots c.addr aBelow
          dsimp only [CtorMemCtx.building] at hSlot
          simp [Flat.Operand.eval, hSlot]))
      hStoreWritable
  have hLenOv :
    (overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
          (Memory.natBytes c.tag width.bytes)).length =
      (Ty.enum c.payloads c.linear).size width := by
    simp [overlay, Layout.zeros]
    omega
  have hTagLen :
    0 + (Memory.natBytes c.tag width.bytes).length ≤
      (Layout.zeros ((Ty.enum c.payloads c.linear).size width)).length := by
    simp [Layout.zeros]
    omega
  have hMemTag :
    fst₂.mem.writeNat ((c.fst.frame.slots c.addr).toNat + c.off) d.tagW.bytes
        ((Flat.Operand.imm c.tag).eval fst₂.frame).toNat =
      c.fst.mem.writeBytes c.building.base
        (overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
          (Memory.natBytes c.tag width.bytes)) := by
    simpa [CtorMemCtx.building, Building.base, overlay, Memory.writeNat, split.tagBytes,
      Operand.eval_imm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tagLtBits, fresh₂.mem] using
      writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 0
        (Layout.zeros ((Ty.enum c.payloads c.linear).size width))
        (Memory.natBytes c.tag width.bytes) hTagLen
  exact
    ⟨_, c₂, hZero.workLe, Reaches.seqs_cons (ss := [_]) hZero.reach (store.addCost c₂), hLenOv,
      fresh₂.slots, fresh₂.dataAddr, hMemTag, fresh₂.world, fresh₂.cost⟩

/-- Typing and evaluation evidence for `ctor_write_mem`. Proof-only evidence. -/
private structure CtorMemReq {width : Width} (c : CtorMemCtx width) (d : CtorLowerData) : Prop where
  /-- destination building invariant holds -/
  ok : c.building.Ok
  /-- payload atom has type `c.pty` -/
  atomTyped : Check.atomTy c.chk.ctx c.payload = .ok c.pty
  /-- enum holds no references -/
  noRef : Lower.Ty.holdsRef (.enum c.payloads c.linear) = false
  /-- `c.tag` selects `c.pty` -/
  getTag : c.payloads.get? c.tag = some c.pty
  /-- payload atom evaluates to `c.val` -/
  value : c.payload.eval width c.st.cells = some c.val
  /-- `lowerCtor` decomposed into `d` -/
  split : CtorLowerSplit c d

/-- Shows that overlaying the enum tag and payload bytes over zeros equals `Ty.encodeIn`. -/
private theorem ctor_enum_encode {c : CtorMemCtx width} {d : CtorLowerData} {bytes : List UInt8}
    (req : CtorMemReq c d)
    (hEncPay : Ty.encodeIn width (homeIn c.run c.low.scope) c.pty c.val = some bytes) :
    Ty.encodeIn width (homeIn c.run c.low.scope) (.enum c.payloads c.linear) (.enum c.tag c.val) =
      some
        (overlay
          (overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
            (Memory.natBytes c.tag width.bytes))
          (Layout.payloadOffset c.low.scope.width (c.payloads.shapes c.low.scope.width))
          bytes) := by
  have scopeWidth : c.low.scope.width = width := req.ok.ready.inv.scopeWidth
  have payAfter : width.bytes ≤ Layout.payloadOffset width (c.payloads.shapes width) :=
    Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)
  have hMaxSize := maxSize_ge width c.payloads c.tag c.pty req.getTag
  have payInside :
    Layout.payloadOffset width (c.payloads.shapes width) + c.pty.size width ≤
      (Ty.enum c.payloads c.linear).size width :=
    Nat.le_trans (by omega)
      (Layout.roundUp_ge _ _
        (Nat.lt_of_lt_of_le (_root_.Millipede.Core.Width.bytes_pos width) (Nat.le_max_left _ _)))
  have blen := Ty.encodeIn_length width _ c.pty c.val bytes hEncPay
  have hOvBound :
    0 + 0 + (Memory.natBytes c.tag width.bytes).length +
        (Layout.payloadOffset width (c.payloads.shapes width) - width.bytes) +
        bytes.length ≤
      (Layout.zeros ((Ty.enum c.payloads c.linear).size width)).length := by
    simp [Layout.zeros]
    omega
  have ov :=
    overlay_overlay (L := Layout.zeros ((Ty.enum c.payloads c.linear).size width)) (off := 0)
      (gap := 0) (b := Memory.natBytes c.tag width.bytes) (c := bytes) (gap' :=
      Layout.payloadOffset width (c.payloads.shapes width) - width.bytes) hOvBound
      (fun i h _ _ => by simp [Layout.zeros])
  simp only [Nat.zero_add, Memory.natBytes_length,
    show
        width.bytes + (Layout.payloadOffset width (c.payloads.shapes width) - width.bytes) =
          Layout.payloadOffset width (c.payloads.shapes width)
        by omega] at ov
  rw [scopeWidth, ov]
  simp [Ty.encodeIn, req.split.tagFits, encodeAtIn_eq, req.getTag, hEncPay, Layout.enumBytes,
    Ty.size, Ty.shape, overlay, Layout.zeros, List.drop_replicate, Nat.sub_sub,
    show
        width.bytes +
            (Layout.payloadOffset width (c.payloads.shapes width) - width.bytes + bytes.length) =
          Layout.payloadOffset width (c.payloads.shapes width) + bytes.length
        by omega]

/-- Completes the memory-writing branch of `ctor_sim` given an unpacked `CtorLowerSplit`. -/
private theorem ctor_write_mem {c : CtorMemCtx width} {d : CtorLowerData} (req : CtorMemReq c d) :
    ∃ res,
      BuiltMemOut c.run c.low c.chk c.st c.fst (.enum c.payloads c.linear) (.enum c.tag c.val)
        c.addr c.off res := by
  have scopeWidth : c.low.scope.width = width := req.ok.ready.inv.scopeWidth
  have hMaxSize := maxSize_ge width c.payloads c.tag c.pty req.getTag
  have payInside :
    Layout.payloadOffset width (c.payloads.shapes width) + c.pty.size width ≤
      (Ty.enum c.payloads c.linear).size width :=
    Nat.le_trans (by omega)
      (Layout.roundUp_ge _ _
        (Nat.lt_of_lt_of_le (_root_.Millipede.Core.Width.bytes_pos width) (Nat.le_max_left _ _)))
  obtain ⟨fst₃, c₂, hTag⟩ := ctor_write_tag req.ok req.getTag req.split
  have hPayInsideS :
    Layout.payloadOffset c.low.scope.width (c.payloads.shapes c.low.scope.width) +
        c.pty.size width ≤
      (Ty.enum c.payloads c.linear).size width := by
    rw [scopeWidth]
    exact payInside
  obtain ⟨resP, hPart⟩ :=
    part_written (c :=
      ⟨c.building,
        ((c.pty, Layout.payloadOffset c.low.scope.width (c.payloads.shapes c.low.scope.width)),
          c.payload),
        c.val,
        overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
          (Memory.natBytes c.tag width.bytes),
        fst₃, d.a₃, c.low.after, .seq d.srcCode d.write⟩)
      ⟨req.ok,
        ⟨req.atomTyped,
          Borrow.NoAlias.holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using req.noRef)
            req.getTag,
          hPayInsideS⟩,
        req.value, hTag.atTag,
        grows_zeroBytes width.bytes ((Ty.enum c.payloads c.linear).size width) c.addr c.off _ _ _
          req.split.zeroOk,
        by
        simp only [partWrite, M.bind_ok, M.pure_ok]
        exact ⟨_, _, req.split.srcOk, _, _, req.split.copyOk, rfl, rfl⟩⟩
  have hWork : resP.charged + c₂ ≤ c.low.after.work := by
    have h1 := hTag.workLe
    have h2 := hPart.workLe
    dsimp only at h1 h2
    omega
  have hCodeEq :
    c.low.code =
      .seq (.tick 1)
        (seqs [d.zero, .store d.tagW (.slot c.addr) c.off (.imm c.tag), d.srcCode, d.write]) := by
    rw [req.split.codeEq]
    rfl
  refine
    ⟨⟨seqs [d.zero, .store d.tagW (.slot c.addr) c.off (.imm c.tag), d.srcCode, d.write], resP.fst',
        _, resP.charged + c₂⟩,
      hCodeEq, hWork, ?_, ctor_enum_encode req hPart.enc, hPart.atAfter⟩
  have hPartSeq :
    Reaches c.run.flat (seqs [d.srcCode, d.write]) { fst₃ with cost := fst₃.cost + c₂ }
      { resP.fst' with cost := resP.fst'.cost + (resP.charged + c₂) } := by
    simpa [CtorMemCtx.building, seqs, Nat.add_assoc] using hPart.reach.addCost c₂
  simpa [seqs] using Reaches.seqs_append hTag.reach hPartSeq

/-- An enum value built from a constructor and a payload atom is encoded at the destination: its
code writes zeros over the value's bytes, then the tag, then the payload's encoding at the
payload's offset. -/
public theorem ctor_sim (width : Width) (ty : Ty) (tag : Nat) (payload : Atom) :
    ExpSim width (.ctor ty tag payload) := by
  intro run low chk st fst out before eval
  obtain ⟨td, hInfo⟩ := CtorTypedInfo.of_typed before.typed
  have hTyEq := hInfo.tyEq
  subst hTyEq
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have lowered := before.lowered
  simp only [lowerExp_ctor, lowerCtor] at lowered
  refine
    before.built
      ⟨hInfo.chkTy, by simp, fun notMem => notMem_tick notMem lowered, fun a o hd ok => ?_⟩
  have hLoweredMem := before.lowered
  simp only [lowerExp_ctor, hd] at hLoweredMem
  let c : CtorMemCtx width :=
    ⟨run, low, chk, st, fst, td.payloads, td.linear, tag, payload, td.pty, v, a, o⟩
  obtain ⟨d, hSplit⟩ := ctor_lower_split (c := c) before.inv.scopeWidth hInfo.getTag hLoweredMem
  exact ctor_write_mem ⟨ok, hInfo.atomTyped, hInfo.noRef, hInfo.getTag, value, hSplit⟩

end Millipede.Lower.Sim
