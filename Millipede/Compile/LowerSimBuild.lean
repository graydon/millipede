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
      simp [Layout.zeros]; omega)
    fun i h₁ h₂ => by
    simp only [List.getElem_take, List.getElem_drop, Layout.zeros, List.getElem_replicate]
    exact
      zero (a + i)
        (by
          simp [Layout.zeros] at h₂; omega)
        (by omega)
        (by
          simp [Layout.zeros] at h₂; omega)

/-- Two runs of bytes written over zero bytes, the second after the first, leave them with the
zeros between. -/
private theorem overlay_overlay {L b c : List UInt8} {off gap gap' : Nat}
    (fits : off + gap + b.length + gap' + c.length ≤ L.length)
    (zero :
      ∀ i (h : i < L.length), off ≤ i → i < off + gap + b.length + gap' + c.length → L[i] = 0) :
    overlay (overlay L (off + gap) b) (off + gap + b.length + gap') c =
      overlay L off (Layout.zeros gap ++ b ++ Layout.zeros gap' ++ c) := by
  have ht1 : (L.take (off + gap) ++ b).length = off + gap + b.length := by
    simp; omega
  have h1 :=
    take_drop_zeros (a := off) (k := gap) (by omega) fun i h lo hi => zero i h lo (by omega)
  have h2 :
    (overlay L (off + gap) b).take (off + gap + b.length + gap') =
      L.take off ++ Layout.zeros gap ++ b ++ Layout.zeros gap' := by
    rw [overlay, List.take_append,
      List.take_of_length_le
        (by
          rw [ht1]; omega),
      ht1, Nat.add_sub_cancel_left, List.take_add, h1,
      take_drop_zeros (by omega) fun i h lo hi => zero i h (by omega) (by omega)]
  have h3 :
    (overlay L (off + gap) b).drop (off + gap + b.length + gap' + c.length) =
      L.drop (off + gap + b.length + gap' + c.length) := by
    rw [overlay, List.drop_append,
      List.drop_eq_nil_of_le
        (by
          rw [ht1]; omega),
      List.nil_append, ht1, List.drop_drop]
    congr 1; omega
  have h4 :
    off + (Layout.zeros gap ++ b ++ Layout.zeros gap' ++ c).length =
      off + gap + b.length + gap' + c.length := by
    simp [Layout.zeros]; omega
  rw [overlay, h2, h3, overlay, h4]; simp [List.append_assoc]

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
    simp only [TyList.get?, Option.some.injEq] at h; subst h
    simp only [TyList.shapes, Layout.maxSize, Ty.size]; exact Nat.le_max_left _ _
  | .cons _ ts, k + 1, t, h => by
    have := maxSize_ge width ts k t h; simp only [TyList.shapes, Layout.maxSize]; omega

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
    subst write; exact ⟨[], rfl, by simp [overlay]⟩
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
    obtain ⟨later, hlater, rfl⟩ :=
      writeParts_fields ts rest _ _ L' (by simpa [TyList.toList] using len)
        (by
          simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega)
        (overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have llen := TyList.encodeFieldsIn_length width homeOf ts rest _ later hlater
    exact
      ⟨Layout.zeros gap ++ here ++ later, by
        simp only [TyList.encodeFieldsIn, hhere, hlater, hs, Ty.align, Ty.size,
          Nat.add_sub_cancel_left],
        by
        simpa [← hlen, Layout.zeros] using
          (overlay_overlay (L := L) (off := offset) (gap := gap) (b := here) (c := later) (gap' :=
            0) (by omega) (fun i h lo hi => zero i h lo (by omega)))⟩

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
    subst write; exact ⟨[], rfl, by simp [overlay]⟩
  | v :: rest, off, L, L', fits, zero, write => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zip_cons_cons, writeParts, Nat.zero_mul, Nat.add_zero, Option.bind_eq_some_iff] at write
    obtain ⟨c, hc, write⟩ := write
    have hlen := Ty.encodeIn_length width homeOf elem v c hc
    simp only [List.length_cons, Nat.succ_mul] at fits zero
    have shift :
      ((fun i => (elem, off + i * elem.size width)) ∘ Nat.succ) =
        (fun i => (elem, off + elem.size width + i * elem.size width)) := by
      funext i; simp [Nat.succ_mul]; omega
    obtain ⟨cs, hcs, rfl⟩ :=
      writeParts_elems rest (off + elem.size width) _ L'
        (by
          simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega)
        (overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) (shift ▸ write)
    have flen := mapM_flatten_length (Ty.encodeIn_length width homeOf elem) rest cs hcs
    have :=
      overlay_overlay (L := L) (b := c) (c := cs.flatten) (off := off) (gap := 0) (gap' := 0)
        (by omega) fun i h lo hi => zero i h lo (by omega)
    simp only [Nat.add_zero, Layout.zeros, List.replicate_zero, List.nil_append] at this
    exact
      ⟨c :: cs, by simp [List.mapM_cons, hc, hcs], by
        rw [← hlen, this]; simp⟩

end

/-! ## Code that keeps memory -/

/-- The code that finds an atom is `skip` or takes a frame address, so it runs the same way over
any memory. -/
private theorem atomSrc_memFree {scope : Scope} {a : Atom} {alloc mid : Alloc} {code : Flat.Stmt}
    {src : Src} (h : atomSrc scope a alloc = .ok ((code, src, ty), mid)) {w : Nat}
    {ctx : Flat.Ctx w} {st st' : Flat.State w} (reach : Reaches ctx code st st') (mem : Memory) :
    Reaches ctx code { st with mem } { st' with mem } := by
  have skip : code = .skip → Reaches ctx code { st with mem } { st' with mem } := by
    rintro rfl; rw [reach.skip_inv]; exact Reaches.skip _
  cases a with
  | lit =>
    simp only [atomSrc] at h
    split at h <;> simp only [M.pure_ok, Prod.mk.injEq] at h <;> exact skip h.1.1.symm
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at h; exact skip h.1.1.symm
  | var idx =>
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at h
    | some var =>
      simp only [atomSrc, varSrc, hv] at h
      cases home : var.home <;> simp only [home] at h
      · simp only [M.pure_ok, Prod.mk.injEq] at h; exact skip h.1.1.symm
      · cases hty : var.ty <;> simp only [hty, M.pure_ok, Prod.mk.injEq] at h <;>
          exact skip h.1.1.symm
      · obtain ⟨t, _, -, ⟨rfl, -⟩, -⟩ := by
          simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using h
        obtain ⟨_ | fuel, e⟩ := reach
        · simp [Flat.exec] at e
        · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e
          subst e; exact Reaches.frameAddr _ t _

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
private structure PartOk (ctx : Check.Ctx) (width : Width) (ty : Ty) (part : (Ty × Nat) × Atom) : Prop where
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

/-- A cell in memory with bytes shares no byte with a destination, which is fresh storage. -/
public theorem StoreReady.apart {alloc : Alloc} {a o : Nat}
    (ready : StoreReady run scope alloc st fst ty (.mem a o)) (pos : 0 < ty.size width) {j : Nat}
    {c : Cell} {x : Nat} (cell : (cellsOf run scope)[j]? = some c) (place : c.place = .mem x)
    (cpos : 0 < c.ty.size width) :
    x + c.ty.size width ≤ (fst.frame.slots a).toNat + o ∨
      (fst.frame.slots a).toNat + o + ty.size width ≤ x := by
  have eff : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl
  have :=
    (ready.dest.fresh.2 _ rfl _ rfl pos).2.2 c (List.mem_of_getElem? cell)
      ⟨x, c.ty.size width, c.writable⟩ (by simp [Cell.span, place])
  simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  omega

/-- The code of one part copies the atom's value over the part's bytes and changes nothing else
but temporaries. The atom is found as if memory were as before the value's code, which differs
only inside the value, apart from the atom's bytes. -/
private theorem part_written {b : Building width} (ok : b.Ok) {part : (Ty × Nat) × Atom}
    (pok : PartOk b.ctx width b.ty part) (value : part.2.eval width b.st.cells = some v)
    {L : List UInt8} (now : b.At L fst) {mid after : Alloc} {code : Flat.Stmt}
    (grows : Alloc.Grows b.alloc mid)
    (lowered : partWrite b.scope b.addr b.offset part mid = .ok (code, after)) :
    ∃ fst' charged bytes,
      mid.work + charged ≤ after.work ∧
        Reaches b.run.flat code fst { fst' with cost := fst'.cost + charged } ∧
        Ty.encodeIn width (homeIn b.run b.scope) part.1.1 v = some bytes ∧
        b.At (overlay L part.1.2 bytes) fst' := by
  obtain ⟨⟨pty, poff⟩, arg⟩ := part; obtain ⟨typed, noRef, inside⟩ := pok
  dsimp only at typed noRef inside value ⊢
  obtain ⟨⟨c, src, aty⟩, m₁, srcOk, cp, m₂, copyOk, rfl, rfl⟩ := by
    simpa only [partWrite, M.bind_ok, M.pure_ok] using lowered
  have tyEq := atomSrc_typed ok.agrees typed srcOk; subst aty
  obtain ⟨len, state⟩ := now; have inv := ok.ready.inv
  rw [inv.scopeWidth] at copyOk
  have aBelow := ok.ready.dest.reads b.addr (by simp [destReads])
  have g₁ := grows_atomSrc _ _ _ _ _ srcOk
  have toV : OnlyFresh b.alloc b.fst { fst with mem := b.fst.mem } :=
    ⟨state.slots, state.dataAddr, rfl, state.world, state.cost⟩
  obtain ⟨V, found⟩ := atomSrc_found ((toV.inv inv).realloc (inv.allocated.grow grows)) srcOk value
  have slotsV : ∀ n, n < b.alloc.nextSlot → V.frame.slots n = b.fst.frame.slots n := fun n lt =>
    (found.fresh.slots n (Nat.lt_of_lt_of_le lt grows.slots)).trans (state.slots n lt)
  have room := fun pos => DestOk.room ok.ready (ty := b.ty) pos
  have apart :
    ∀ t o',
      src = .mem t o' →
        0 < pty.size width →
        (V.frame.slots t).toNat + o' + pty.size width ≤ b.base ∨
          b.base + b.ty.size width ≤ (V.frame.slots t).toNat + o' :=
    fun t o' hs pos => by
    obtain ⟨j, c', base, cell, rfl, place, at_⟩ := found.memCell t o' hs
    rw [at_ pos]; exact StoreReady.apart ok.ready (by omega) cell place pos
  have holds : SrcAt (homeIn b.run b.scope) { V with mem := fst.mem } pty v src := by
    cases src with
    | mem t o' =>
      obtain ⟨bytes, enc, fits, readable, read⟩ := found.holds
      refine
        ⟨bytes, enc, fits, by
          rw [state.mem, readable_writeBytes, ← found.fresh.mem]; exact readable, ?_⟩
      rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
      have blen := Ty.encodeIn_length width _ pty v bytes enc
      have := apart t o' rfl (by omega); show fst.mem.readBytes _ _ = _
      rw [state.mem,
        readBytes_writeBytes_apart _ _
          (by
            rw [blen, len]; exact this),
        ← found.fresh.mem, read]
    | _ => exact found.holds
  obtain ⟨fst', charged, le, reach', bytes, enc, fresh⟩ :=
    copy_stored (ctx := b.run.flat) (alloc := m₁)
      { grows := Nat.le_refl _, holds, srcBelow := found.below
        destBelow := fun n h => by
          simp only [destReads, List.mem_singleton] at h; subst h
          exact Nat.lt_of_lt_of_le aBelow (grows.trans g₁).slots
        fits := by
          cases pty <;> simp only [destFits, Lower.Ty.holdsRef] at noRef ⊢ <;>
            first
            | rfl
            | (rw [noRef]; rfl)
            | cases noRef
        room := fun a' o' h pos => by
          cases h; obtain ⟨fits, writable⟩ := room (by omega)
          exact
            ⟨by
              rw [slotsV _ aBelow]; omega, by
              show fst.mem.writable _ _ = true
              rw [state.mem, writable_writeBytes, slotsV _ aBelow, ← Nat.add_assoc];
              exact writable_within writable inside⟩
        pairApart := by simp
        memApart := fun t o' b' p' hs hd => by
          cases hd; rcases Nat.eq_zero_or_pos (pty.size width) with zero | pos
          · omega
          have := apart t o' hs pos; simp only [Building.base] at this; dsimp only;
          rw [slotsV _ aBelow]; omega }
      copyOk
  have blen := Ty.encodeIn_length width _ pty v bytes enc
  refine
    ⟨fst', charged, bytes, by
      have := g₁.work; omega, (atomSrc_memFree srcOk found.reach fst.mem).seq reach', enc, by
      simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega,
      fun n lt =>
      (fresh.slots n (Nat.lt_of_lt_of_le lt (grows.trans g₁).slots)).trans (slotsV n lt),
      fresh.dataAddr.trans (found.fresh.dataAddr.trans state.dataAddr), ?_,
      fresh.world.trans (found.fresh.world.trans state.world),
      fresh.cost.trans (found.fresh.cost.trans state.cost)⟩
  rw [fresh.mem]; show fst.mem.writeBytes _ bytes = _; rw [state.mem]
  rcases Nat.eq_zero_or_pos (pty.size width) with zero | pos
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (blen.trans zero);
    simp [overlay, writeBytes_nil]
  obtain ⟨fits, -⟩ := room (by omega)
  rw [slotsV _ aBelow, effectiveAddr_ofNat (by omega) rfl,
    show (b.fst.frame.slots b.addr).toNat + (b.offset + poff) = b.base + poff by
      simp [Building.base]; omega,
    writeBytes_inside _ _ _ _ _ (by omega)];
  rfl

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
        ∃ fst' L' charged,
          mid.work + charged ≤ after.work ∧
            Reaches b.run.flat (seqs codes) fst { fst' with cost := fst'.cost + charged } ∧
            writeParts width (homeOf := homeIn b.run b.scope) ((items.map (·.1)).zip vs) L =
              some L' ∧
            b.At L' fst'
  | [], vs, L, fst, _, _, _, _, values, now, _, lowered => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at values
    simp only [List.mapM_nil, M.pure_ok] at lowered; obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨fst, L, 0, Nat.le_refl _, Reaches.skip fst, by simp [writeParts], now⟩
  | p :: items, vs, L, fst, mid, after, codes, oks, values, now, grows, lowered => by
    simp only [List.mapM_cons, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨c, m₁, pOk, cs, m₂, restOk, rfl, rfl⟩ := lowered
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at values
    obtain ⟨v, hv, vs', hvs, rfl⟩ := values
    obtain ⟨fst₁, c₁, bytes, le₁, reach, enc, now₁⟩ :=
      part_written ok (oks p (by simp)) hv now grows pOk
    obtain ⟨fst', L', c₂, le₂, reach', write, now'⟩ :=
      parts_written ok items vs' (fun q hq => oks q (by simp [hq])) hvs now₁
        (grows.trans
          ((show Grows (partWrite b.scope b.addr b.offset p) by
              unfold partWrite; grows)
            _ _ _ pOk))
        restOk
    exact
      ⟨fst', L', c₂ + c₁, by omega, by
        simpa [Nat.add_assoc] using (Reaches.seqs_cons reach (reach'.addCost c₁)), by
        simp [writeParts, enc, write], now'⟩

/-! ## Structures and arrays -/

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp at h; simp [← h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, hs, rfl⟩ := h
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
  all_goals
    refine
      ⟨rfl, by
        simp only [Lower.Ty.holdsRef, Bool.not_eq_true] at *; assumption, _, by
        cases ‹Unit›; assumption, ?_⟩
  · exact .inr ⟨_, _, rfl, rfl⟩
  · exact .inl ⟨_, _, rfl, rfl⟩

private theorem notMem_tick {dest : Dest} {msg : String} {k : Nat × Nat → M Flat.Stmt}
    {a a' : Alloc} {code : Flat.Stmt} (notMem : ∀ a o, dest ≠ .mem a o)
    (h :
      (match dest with
          | .none => (pure (.tick 1) : M Flat.Stmt)
          | _ => memDest dest msg >>= k)
          a =
        .ok (code, a')) :
    dest = .none ∧ code = .tick 1 := by
  cases dest with
  | none =>
    simp only [M.pure_ok] at h; exact ⟨rfl, h.1.symm⟩
  | mem a o => exact (notMem a o rfl).elim
  | slot _
  | pair _
  | wide _ _ => simp [memDest, M.bind_ok] at h

/-- A term that builds its value in memory finishes with it: with no destination its code is
the tick, which `other` gives, and at a destination in memory its code after the tick leaves the
value's encoding over the destination's bytes and changes nothing else but temporaries. -/
public theorem Before.built {low : Lowered} {chk : Checked} {e : Exp}
    (before : Before run low chk e st fst) (chkTy : chk.ty = some ty)
    (unit : ty = .unit → v = .unit)
    (other : (∀ a o, low.dest ≠ .mem a o) → low.dest = .none ∧ low.code = .tick 1)
    (mem :
      ∀ a o,
        low.dest = .mem a o →
          Building.Ok
            ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o,
              chk.ctx⟩ →
          ∃ rest fst' L charged,
            low.code = .seq (.tick 1) rest ∧
              charged ≤ low.after.work ∧
              Reaches run.flat rest { fst with cost := fst.cost + 1 }
                { fst' with cost := fst'.cost + charged } ∧
              Ty.encodeIn width (homeIn run low.scope) ty v = some L ∧
              Building.At
                ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o,
                  chk.ctx⟩
                L fst') :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal v, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  have start := before.start chkTy
  have ready :
    StoreReady run low.scope low.before st.tick { fst with cost := fst.cost + 1 } ty low.dest :=
    ⟨start.inv, start.dest,
      Nat.le_trans (lowerExp_grows _ _ _ _ _ _ before.lowered).size start.fits⟩
  obtain ⟨fst', charged, le, ⟨fuel, ran⟩, stored⟩ :
    ∃ fst' charged,
      charged ≤ low.after.work ∧
        Reaches run.flat low.code fst { fst' with cost := fst'.cost + charged } ∧
        Stored (homeIn run low.scope) low.before ty v { fst with cost := fst.cost + 1 } fst'
          low.dest :=
    by
    by_cases isMem : ∃ a o, low.dest = .mem a o
    · obtain ⟨a, o, hd⟩ := isMem; rw [hd] at ready ⊢
      obtain ⟨rest, fst', L, charged, code, le, reach, enc, len, fresh⟩ :=
        mem a o hd ⟨ready, before.agrees⟩
      refine ⟨fst', charged, le, code ▸ (Reaches.tick fst 1).seq reach, L, enc, ?_⟩
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
      · obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (len.trans zero);
        simpa [writeBytes_nil] using fresh
      · rw [effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl]; exact fresh
    · obtain ⟨hd, code⟩ := other fun a o h => isMem ⟨a, o, h⟩
      exact
        ⟨{ fst with cost := fst.cost + 1 }, 0, Nat.zero_le _, code ▸ Reaches.tick fst 1,
          hd ▸ OnlyFresh.refl _ _⟩
  have finish :=
    (stored_finish ready stored unit).charge (d := charged)
      (by
        simpa [stored.cost, State.tick] using
          charge_le before.inv.cost (Nat.le_trans le before.workFits))
  exact
    ⟨fuel, by
      rw [ran, chkTy]; exact finish.restart rfl rfl⟩

/-- Zero-filling the destination bytes reaches `Building.At` of zeros, shared by `mk_sim` and
`ctor_sim`. -/
private theorem zero_built {width : Width} {b : Building width} (ok : b.Ok) {zero : Flat.Stmt}
    {a₃ : Alloc} (zeroOk : zeroBytes width.bytes (b.ty.size width) b.addr b.offset b.alloc = .ok (zero, a₃)) :
    ∃ fst₂ c₂,
      c₂ ≤ a₃.work ∧
        Reaches b.run.flat zero b.fst { fst₂ with cost := fst₂.cost + c₂ } ∧
        b.At (Layout.zeros (b.ty.size width)) fst₂ := by
  have bits := width.valid
  have room := fun pos => DestOk.room ok.ready (ty := b.ty) pos
  obtain ⟨fst₂, c₂, le₂, reach₂, fresh₂⟩ :=
    zeroBytes_reaches (ctx := b.run.flat) zeroOk
      { bits, below := ok.ready.dest.reads b.addr (by simp [destReads])
        fits := fun pos => (room pos).1
        writable := by
          rcases Nat.eq_zero_or_pos (b.ty.size width) with zero | pos
          · simp [zero, Memory.writable]
          · exact (room pos).2 }
  exact
    ⟨fst₂, c₂, by
      have := (grows_zeroBytes width.bytes (b.ty.size width) b.addr b.offset _ _ _ zeroOk).work; omega, reach₂,
      by simpa [Layout.zeros, Building.At, Building.base] using fresh₂⟩

/-- A structure or an array built from atoms is encoded at the destination: its code writes
zeros over the value's bytes, then each part's encoding at its offset. -/
public theorem mk_sim (width : Width) (ty : Ty) (args : List Atom) : ExpSim width (.mk ty args) := by
  intro run low chk st fst out before eval
  obtain ⟨chkTy, noRef, tys, checked, shape⟩ := typed_mk before.typed
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  obtain ⟨vs, values, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  rw [before.inv.runOk.coreWidth] at values
  have scopeWidth := before.inv.scopeWidth; have lowered := before.lowered
  simp only [lowerExp_mk, lowerMk] at lowered
  refine
    before.built chkTy (by rcases shape with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp)
      (fun notMem => notMem_tick notMem lowered) fun a o hd ok => ?_
  have vsLen := mapM_length values
  obtain ⟨parts, zero, writes, a₃, a₄, len, oks, zeroOk, writesOk, code, rfl, encodes⟩ :
    ∃ (parts : List (Ty × Nat)) (zero : Flat.Stmt) (writes : List Flat.Stmt) (a₃ a₄ : Alloc),
      parts.length = args.length ∧
        (∀ p ∈ parts.zip args, PartOk chk.ctx width ty p) ∧
        zeroBytes width.bytes (ty.size width) a o low.before = .ok (zero, a₃) ∧
        (parts.zip args).mapM (partWrite low.scope a o) a₃ = .ok (writes, a₄) ∧
        low.code = seqs ([.tick 1, zero] ++ writes) ∧
        a₄ = low.after ∧
        ∀ L',
          writeParts width (homeIn run low.scope) (parts.zip vs) (Layout.zeros (ty.size width)) =
              some L' →
            Ty.encodeIn width (homeIn run low.scope) ty (.agg vs) = some L' :=
    by
    rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
    all_goals
      simp only [hd, memDest, M.pure_ok, M.bind_ok] at lowered
      obtain ⟨_, _, ⟨rfl, rfl⟩, parts, _, ⟨rfl, rfl⟩, rest⟩ := lowered
      split at rest; · simp [M.bind_ok] at rest
      obtain ⟨zero, a₃, zeroOk, writes, a₄, writesOk, code, after⟩ := by
        simpa only [M.bind_ok, M.pure_ok] using rest
      rw [scopeWidth] at zeroOk
      refine
        ⟨_, zero, writes, a₃, a₄, by
          simpa [TyList.fieldOffsets, fieldOffsets_length, scopeWidth, List.length_replicate] using
            tysLen,
          fun p hp => ?_, zeroOk, writesOk, code.symm, after, fun L' write => ?_⟩
    · have typed := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
      have hp₁ := (List.of_mem_zip hp).1; simp only [TyList.fieldOffsets, scopeWidth] at hp₁
      rw [← List.zip_map_left,
        List.map_fst_zip (by simp [TyList.fieldOffsets, fieldOffsets_length, scopeWidth])] at typed
      exact
        ⟨tysOk _ typed,
          Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using noRef) _
            (List.of_mem_zip hp₁).1,
          Nat.le_trans (fields_inside width fields 0 _ hp₁)
            (Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))⟩
    · simp only [TyList.fieldOffsets, scopeWidth] at write
      obtain ⟨bytes, enc, rfl⟩ :=
        writeParts_fields fields vs 0 _ L'
          (by simpa [fieldOffsets_length] using vsLen.trans tysLen.symm)
          (by
            simpa [Layout.zeros, Ty.size, Ty.shape, Layout.structShape] using
              Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))
          (fun i h _ _ => by simp [Layout.zeros]) write
      simp [Ty.encodeIn, enc, overlay, Layout.zeros, List.drop_replicate, Ty.size, Ty.shape]
    · have typed := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
      rw [← List.zip_map_left] at typed; obtain ⟨⟨pt, poff⟩, arg⟩ := p
      obtain ⟨i, lt, hi⟩ := List.mem_map.1 (List.of_mem_zip hp).1;
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      simp only [List.map_map, Function.comp_def, List.map_const', List.length_range] at typed
      exact
        ⟨tysOk _ typed, by simpa [Lower.Ty.holdsRef] using noRef, by
          have :=
            Nat.mul_le_mul_right (elem.shape width).size
              (show i + 1 ≤ n by
                have := List.mem_range.1 lt; omega)
          simpa [scopeWidth, Ty.size, Ty.shape, Nat.add_mul] using this⟩
    · simp only [scopeWidth] at write;
      have nLen : vs.length = n := by
        simp at tysLen; omega
      obtain ⟨chunks, hch, rfl⟩ :=
        writeParts_elems (width := width) (elem := elem) vs 0
          (Layout.zeros ((Ty.arr elem n).size width)) L'
          (by
            simp only [Layout.zeros, List.length_replicate, Ty.size, Ty.shape, nLen]; omega)
          (fun i h _ _ => by simp [Layout.zeros]) (by simpa [nLen] using write)
      have flen := mapM_flatten_length (Ty.encodeIn_length width _ elem) vs chunks hch
      simp [Ty.encodeIn, nLen, hch, overlay, Layout.zeros, List.drop_replicate, flen, Ty.size,
        Ty.shape]
  obtain ⟨fst₂, c₂, le₂, reach₂, now₂⟩ := zero_built ok zeroOk
  obtain ⟨fst', L', c', le', reach', write, now'⟩ :=
    parts_written ok (parts.zip args) vs oks
      (by
        rw [List.map_snd_zip (by omega)]; exact values)
      now₂ (grows_zeroBytes width.bytes (ty.size width) a o _ _ _ zeroOk) writesOk
  rw [List.map_fst_zip (by omega)] at write
  exact
    ⟨_, fst', L', c' + c₂, by
      rw [code]; rfl, by omega, by
      simpa [Nat.add_assoc] using (Reaches.seqs_cons reach₂ (reach'.addCost c₂)), encodes L' write,
      now'⟩

/-! ## Enum values -/

/-- A constructor the types accept builds an enum value without references from an atom of its
payload's type. -/
public theorem typed_ctor {ctx : Check.Ctx} {tag : Nat} {payload : Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    t = some ty ∧
      Lower.Ty.holdsRef ty = false ∧
      ∃ payloads name pty,
        ty = .enum payloads name ∧
          payloads.get? tag = some pty ∧ Check.atomTy ctx payload = .ok pty := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases ty <;> simp only [] at h <;> (repeat' split at h) <;> cases h
  exact
    ⟨rfl, by
      simp only [Lower.Ty.holdsRef, Bool.not_eq_true] at *; assumption, _, _, _, rfl, ‹_›,
      Borrow.NoAlias.expectAtom_ok ‹_›⟩

/-- The payload of constructor `tag` is encoded as the payload type of that constructor. -/
public theorem encodeAtIn_eq {homeOf : Path → Option PathHome} :
    ∀ (payloads : TyList) (tag : Nat) (v : Val),
      TyList.encodeAtIn width homeOf payloads tag v =
        (payloads.get? tag).bind fun pty => Ty.encodeIn width homeOf pty v
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => rfl
  | .cons _ ts, k + 1, v => encodeAtIn_eq ts k v

/-- An enum value built from a constructor and a payload atom is encoded at the destination: its
code writes zeros over the value's bytes, then the tag, then the payload's encoding at the
payload's offset. -/
public theorem ctor_sim (width : Width) (ty : Ty) (tag : Nat) (payload : Atom) :
    ExpSim width (.ctor ty tag payload) := by
  intro run low chk st fst out before eval
  obtain ⟨chkTy, noRef, payloads, name, pty, rfl, hpty, typed⟩ := typed_ctor before.typed
  simp only [Exp.eval, Option.map_eq_some_iff] at eval; obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have scopeWidth := before.inv.scopeWidth; have lowered := before.lowered
  simp only [lowerExp_ctor, lowerCtor] at lowered
  refine before.built chkTy (by simp) (fun notMem => notMem_tick notMem lowered) fun a o hd ok => ?_
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ := by
    simpa only [hd, memDest, M.pure_ok, M.bind_ok] using lowered
  obtain ⟨_, _, ⟨rfl, rfl⟩, rest⟩ := by simpa only [hpty, M.bind_ok, M.pure_ok] using rest
  split at rest
  · simp [M.bind_ok] at rest
  next
    tagFits =>
    obtain
      ⟨zero, a₃, zeroOk, tagW, a₄, tagOk, ⟨c, src, aty⟩, a₅, srcOk, write, a₆, copyOk, code,
        afterEq⟩ :=
      by simpa only [M.bind_ok, M.pure_ok] using rest
    rw [scopeWidth] at zeroOk tagOk tagFits
    obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
    have tagBytes' : tagW.bytes = width.bytes := by
      rcases width.valid with hw | hw <;> cases tagW <;>
        simp [Width.bytes, hw, Flat.Width.bytes] at tagBytes ⊢
    have payAfter : width.bytes ≤ Layout.payloadOffset width (payloads.shapes width) :=
      Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)
    have payInside :
      Layout.payloadOffset width (payloads.shapes width) + pty.size width ≤
        (Ty.enum payloads name).size width :=
      Nat.le_trans
        (by
          have := maxSize_ge width payloads tag pty hpty; omega)
        (Layout.roundUp_ge _ _
          (Nat.lt_of_lt_of_le (_root_.Millipede.Core.Width.bytes_pos width) (Nat.le_max_left _ _)))
    have pos : 0 < (Ty.enum payloads name).size width := by
      have := _root_.Millipede.Core.Width.bytes_pos width; omega
    obtain ⟨fits, writable⟩ := DestOk.room ok.ready pos; dsimp only at fits writable
    have aBelow := ok.ready.dest.reads a (by simp [destReads])
    obtain ⟨fst₂, c₂, le₂, reach₂, now₂⟩ := zero_built ok zeroOk
    have fresh₂ := now₂.2
    have tag_lt_bits : tag < 2 ^ width.bits := by
      rcases width.valid with hw | hw <;> simp [hw] at tagFits ⊢ <;> omega
    have store :=
      Reaches.store (ctx := run.flat) (st := fst₂) (width := tagW) (base := .slot a) (offset := o)
        (src := .imm tag)
        (effectiveAddr_ofNat (base := (fst.frame.slots a).toNat)
          (by rcases width.valid with hw | hw <;> simp [hw] at fits ⊢ <;> omega)
          (by simp [Flat.Operand.eval, fresh₂.slots a aBelow]))
        (by
          rw [fresh₂.mem, writable_writeBytes];
          simpa [tagBytes'] using writable_within (start := 0) (len := width.bytes)
            (by simpa [tagBytes'] using writable) (by omega))
    have now₃ :
      Building.At (width := width)
        ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 },
          .enum payloads name, a, o, chk.ctx⟩
        (overlay (Layout.zeros ((Ty.enum payloads name).size width)) 0 (Memory.natBytes tag width.bytes))
        { fst₂ with
          mem :=
            (fst₂.mem.writeNat ((fst.frame.slots a).toNat + o) tagW.bytes
              ((Flat.Operand.imm tag).eval fst₂.frame).toNat) } :=
      ⟨by
        simp [overlay, Layout.zeros]; omega, fresh₂.slots, fresh₂.dataAddr, by
        simpa [Building.base, overlay, Memory.writeNat, tagBytes', Operand.eval_imm,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt tag_lt_bits, fresh₂.mem] using
          writeBytes_inside fst.mem ((fst.frame.slots a).toNat + o) 0
            (Layout.zeros ((Ty.enum payloads name).size width)) (Memory.natBytes tag width.bytes)
            (by
              simp [Layout.zeros]; omega),
        fresh₂.world, fresh₂.cost⟩
    obtain ⟨fst', c', bytes, le', reach', enc, now'⟩ :=
      part_written ok (part :=
        ((pty, Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)), payload))
        ⟨typed, Borrow.NoAlias.holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) hpty,
          by
          rw [scopeWidth]; exact payInside⟩
        value now₃ (grows_zeroBytes width.bytes ((Ty.enum payloads name).size width) a o _ _ _ zeroOk)
        (by
          simp only [partWrite, M.bind_ok, M.pure_ok]; exact ⟨_, _, srcOk, _, _, copyOk, rfl, rfl⟩)
    simp only [scopeWidth] at enc now'
    have blen := Ty.encodeIn_length width _ pty v bytes enc
    have ov :=
      overlay_overlay (L := Layout.zeros ((Ty.enum payloads name).size width)) (off := 0) (gap := 0)
        (b := Memory.natBytes tag width.bytes) (c := bytes) (gap' :=
        Layout.payloadOffset width (payloads.shapes width) - width.bytes)
        (by
          simp [Layout.zeros]; omega)
        (fun i h _ _ => by simp [Layout.zeros])
    simp only [Nat.zero_add, Memory.natBytes_length,
      show
          width.bytes + (Layout.payloadOffset width (payloads.shapes width) - width.bytes) =
            Layout.payloadOffset width (payloads.shapes width)
          by omega] at ov
    exact
      ⟨_, fst', _, c' + c₂, code.symm, by
        have := congrArg Alloc.work afterEq; omega, by
        simpa [Nat.add_assoc] using
          (Reaches.seqs_cons reach₂
            (Reaches.seqs_cons (ss := [c, write]) (store.addCost c₂) (reach'.addCost c₂))),
        by
        rw [ov];
        simp [Ty.encodeIn, tag_lt_bits, encodeAtIn_eq, hpty, enc,
          Layout.enumBytes, Ty.size, Ty.shape, overlay, Layout.zeros, List.drop_replicate,
          Nat.sub_sub,
          show
              width.bytes + (Layout.payloadOffset width (payloads.shapes width) - width.bytes + bytes.length) =
                Layout.payloadOffset width (payloads.shapes width) + bytes.length
              by omega],
        now'⟩
