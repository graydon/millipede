module

public import Millipede.Compile.LowerSimChecked

/-!
# The simulation of structures, arrays and enum values

A structure, an array or an enum value is built in memory by writing zeros over its bytes and then
each part's encoding at its offset, which `parts_written` follows one part at a time. The bytes
left are the value's encoding, by `writeParts_fields` and `writeParts_elems`, so `mk_sim` and
`ctor_sim` finish with `stored_finish`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Bytes written over parts -/

/-- The bytes `L` with `b` written over them from offset `off`. -/
def overlay (L : List UInt8) (off : Nat) (b : List UInt8) : List UInt8 :=
  L.take off ++ b ++ L.drop (off + b.length)

/-- The bytes `L` with the encoding of each part written over them at its offset, or `none` when
a part has no encoding of its type. -/
def writeParts (width : Width) (homeOf : Path → Option PathHome) :
    List ((Ty × Nat) × Val) → List UInt8 → Option (List UInt8)
  | [], L => some L
  | ((t, off), v) :: rest, L =>
    (Ty.encodeIn width homeOf t v).bind fun b => writeParts width homeOf rest (overlay L off b)

/-- Bytes that are zero over `[off, off + b.length + rest)`, with `b` written at `off`, are zero
after it. -/
theorem overlay_overlay {L b c : List UInt8} {off gap : Nat} (fits : off + gap + b.length +
    c.length ≤ L.length) (zero : ∀ i (h : i < L.length), off ≤ i → i < off + gap + b.length +
    c.length → L[i] = 0) :
    overlay (overlay L (off + gap) b) (off + gap + b.length) c =
      overlay L off (Layout.zeros gap ++ b ++ c) := by
  apply List.ext_getElem
  · simp [overlay]; omega
  intro i h₁ h₂
  simp only [overlay, Layout.zeros, List.length_append, List.length_take, List.length_drop,
    List.length_replicate] at h₁ h₂ ⊢
  simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_append,
    List.length_take, List.length_drop, List.getElem_replicate, List.length_replicate]
  repeat' split
  all_goals first | rfl | omega | (symm; apply zero <;> omega) | (apply zero <;> omega) |
    (congr 1; omega)

section

variable {width : Width} {homeOf : Path → Option PathHome}

/-- The fields of a structure, each written at its offset over zero bytes, leave the bytes that
`TyList.encodeFieldsIn` gives them. -/
theorem writeParts_fields : ∀ (fields : TyList) (vs : List Val) (offset : Nat)
    (bytes L : List UInt8), TyList.encodeFieldsIn width homeOf fields vs offset = some bytes →
    offset + bytes.length ≤ L.length →
    (∀ i (h : i < L.length), offset ≤ i → i < offset + bytes.length → L[i] = 0) →
    writeParts width homeOf ((fields.toList.zip
      (Layout.fieldOffsets (fields.shapes width) offset)).zip vs) L = some (overlay L offset bytes)
  | .nil, vs, offset, bytes, L, enc, _, _ => by
    cases vs <;> simp_all [TyList.encodeFieldsIn, writeParts, overlay]
  | .cons t ts, [], _, _, _, enc, _, _ => by simp [TyList.encodeFieldsIn] at enc
  | .cons t ts, v :: rest, offset, bytes, L, enc, fits, zero => by
    simp only [TyList.encodeFieldsIn] at enc
    split at enc
    · next here later hhere hlater =>
      cases enc
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      have hlen := Ty.encodeIn_length width homeOf t v here hhere
      generalize hs : Layout.roundUp offset (t.align width) = start at *
      obtain ⟨gap, rfl⟩ : ∃ gap, start = offset + gap := ⟨start - offset, by omega⟩
      simp only [List.length_append, Layout.zeros, List.length_replicate] at fits zero hlen
      have ih := writeParts_fields ts rest _ later (overlay L (offset + gap) here) hlater
        (by simp [overlay]; omega) (fun i h lo hi => by
          simp only [overlay, List.getElem_append, List.getElem_take, List.getElem_drop,
            List.length_append, List.length_take, List.length_drop] at h ⊢
          repeat' split
          all_goals first | omega | (apply zero <;> omega))
      simp only [TyList.toList, TyList.shapes, Layout.fieldOffsets, List.zip_cons_cons,
        writeParts, hhere, Option.bind_some, Ty.align, Ty.size] at ih ⊢
      rw [show Layout.roundUp offset (t.shape width).align = offset + gap from hs]
      rw [show (t.shape width).size = here.length from hlen.symm] at ih ⊢
      rw [ih, Nat.add_sub_cancel_left,
        overlay_overlay (by omega) (fun i h lo hi => zero i h lo (by omega))]
    · cases enc

/-- The elements of an array, each written at its offset over zero bytes, leave the bytes of
their encodings in order. -/
theorem writeParts_elems {elem : Ty} : ∀ (vs : List Val) (off : Nat)
    (chunks : List (List UInt8)) (L : List UInt8),
    vs.mapM (Ty.encodeIn width homeOf elem) = some chunks →
    off + chunks.flatten.length ≤ L.length →
    (∀ i (h : i < L.length), off ≤ i → i < off + chunks.flatten.length → L[i] = 0) →
    writeParts width homeOf (((List.range vs.length).map fun i =>
      (elem, off + i * elem.size width)).zip vs) L = some (overlay L off chunks.flatten)
  | [], off, chunks, L, enc, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at enc
    subst enc; simp [writeParts, overlay]
  | v :: rest, off, chunks, L, enc, fits, zero => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at enc
    obtain ⟨c, hc, cs, hcs, rfl⟩ := enc
    have hlen := Ty.encodeIn_length width homeOf elem v c hc
    simp only [List.flatten_cons, List.length_append] at fits zero ⊢
    have ih := writeParts_elems rest (off + elem.size width) cs (overlay L off c) hcs
      (by simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega) (fun i h lo hi => by
        simp only [overlay, List.getElem_append, List.getElem_take, List.getElem_drop,
          List.length_append, List.length_take, List.length_drop] at h ⊢
        repeat' split
        all_goals first | omega | (apply zero <;> omega))
    have shift : (fun i => (elem, off + elem.size width + i * elem.size width)) =
        (fun i => (elem, off + (i + 1) * elem.size width)) := by
      funext i; simp [Nat.succ_mul]; omega
    rw [shift] at ih
    have zero' := overlay_overlay (L := L) (b := c) (c := cs.flatten) (off := off) (gap := 0)
      (by omega) (fun i h lo hi => zero i h lo (by omega))
    simp only [Nat.add_zero, Layout.zeros, List.replicate_zero, List.nil_append] at zero'
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zip_cons_cons, writeParts, Nat.zero_mul, Nat.add_zero, hc, Option.bind_some]
    rw [← zero', hlen]
    simpa [Function.comp_def] using ih

end

/-! ## Layout facts -/

/-- A type of a list of types is smaller than the list, as a term. -/
theorem TyList.sizeOf_mem : ∀ {ts : TyList} {t : Ty}, t ∈ ts.toList → sizeOf t < sizeOf ts
  | .nil, _, h => by simp [TyList.toList] at h
  | .cons _ ts, t, h => by
    simp only [TyList.toList, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := TyList.sizeOf_mem h; simp; omega

/-- The fields of a structure end no earlier than where they may start. -/
theorem fieldsEnd_ge (width : Width) : ∀ (fields : TyList) (offset : Nat),
    offset ≤ Layout.fieldsEnd (fields.shapes width) offset
  | .nil, _ => by simp [TyList.shapes, Layout.fieldsEnd]
  | .cons t ts, offset => by
    have := Layout.roundUp_ge offset (t.shape width).align (Ty.align_pos width t)
    have := fieldsEnd_ge width ts (Layout.roundUp offset (t.shape width).align +
      (t.shape width).size)
    simp only [TyList.shapes, Layout.fieldsEnd]; omega

/-- Each field of a structure ends before the fields' end. -/
theorem fields_inside (width : Width) : ∀ (fields : TyList) (offset : Nat),
    ∀ p ∈ fields.toList.zip (Layout.fieldOffsets (fields.shapes width) offset),
      p.2 + p.1.size width ≤ Layout.fieldsEnd (fields.shapes width) offset
  | .nil, _, p, h => by simp [TyList.toList] at h
  | .cons t ts, offset, p, h => by
    simp only [TyList.toList, TyList.shapes, Layout.fieldOffsets, List.zip_cons_cons,
      List.mem_cons] at h
    simp only [TyList.shapes, Layout.fieldsEnd]
    rcases h with rfl | h
    · exact fieldsEnd_ge width ts _
    · exact fields_inside width ts _ p h

/-- A payload of an enum is no larger than the largest. -/
theorem maxSize_ge (width : Width) : ∀ (ts : TyList) (k : Nat) (t : Ty), ts.get? k = some t →
    t.size width ≤ Layout.maxSize (ts.shapes width)
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons _ _, 0, t, h => by
    simp only [TyList.get?, Option.some.injEq] at h; subst h
    exact Nat.le_max_left _ _
  | .cons _ ts, k + 1, t, h => by
    have := maxSize_ge width ts k t h; simp only [TyList.shapes, Layout.maxSize]; omega

/-! ## Code that keeps memory -/

/-- The code that finds an atom is `skip` or takes a frame address. -/
theorem atomSrc_code {scope : Scope} {a : Atom} {alloc mid : Alloc} {code : Flat.Stmt}
    {src : Src} {ty : Ty} (h : atomSrc scope a alloc = .ok ((code, src, ty), mid)) :
    code = .skip ∨ ∃ t off, code = .frameAddr t off := by
  cases a with
  | lit | unit => simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at h; exact .inl h.1.1.symm
  | var idx =>
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at h
    | some var =>
    simp only [atomSrc, varSrc, hv] at h
    cases home : var.home with
    | none => simp only [home, M.pure_ok, Prod.mk.injEq] at h; exact .inl h.1.1.symm
    | slot m =>
      cases hty : var.ty <;> simp only [home, hty, M.pure_ok, Prod.mk.injEq] at h <;>
        exact .inl h.1.1.symm
    | frame off =>
      simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
      obtain ⟨t, _, -, ⟨rfl, -⟩, -⟩ := h
      exact .inr ⟨_, _, rfl⟩

/-- Code that is `skip` or takes a frame address runs the same way over any memory. -/
theorem Reaches.memFree {w : Nat} {ctx : Flat.Ctx w} {code : Flat.Stmt} {st st' : Flat.State w}
    (shape : code = .skip ∨ ∃ t off, code = .frameAddr t off) (h : Reaches ctx code st st')
    (mem : Memory) : Reaches ctx code { st with mem } { st' with mem } := by
  rcases shape with rfl | ⟨t, off, rfl⟩
  · rw [h.skip_inv]; exact Reaches.skip _
  · obtain ⟨_ | fuel, e⟩ := h
    · simp [Flat.exec] at e
    · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e
      subst e; exact Reaches.frameAddr _ t off

/-! ## Writing the parts -/

/-- A value being built in memory: the run and the scope, the allocation state and the states
before its code, its type, the slot and offset of the destination's address, what the
destination stands for, and the checker's context. This is data. -/
structure Building (width : Width) where
  /-- the run -/
  run : Run width
  /-- the scope -/
  scope : Scope
  /-- the allocation state before the code -/
  alloc : Alloc
  /-- the Core state -/
  st : Core.State
  /-- the Flat state before the code -/
  fst : Flat.State width.bits
  /-- the value's type -/
  ty : Ty
  /-- the slot of the destination's address -/
  addr : Nat
  /-- the offset from it -/
  offset : Nat
  /-- what the destination stands for -/
  target : Target
  /-- the checker's context -/
  ctx : Check.Ctx

/-- The address the value is built at. -/
def Building.base {width : Width} (b : Building width) : Nat :=
  (b.fst.frame.slots b.addr).toNat + b.offset

/-- What building a value needs: the destination may receive it, and the checker's context
describes the scope. This is proof-only evidence. -/
structure Building.Ok {width : Width} (b : Building width) : Prop where
  /-- the destination may receive the value -/
  ready : StoreReady b.run b.scope b.alloc b.st b.fst b.ty (.mem b.addr b.offset) b.target
  /-- the checker's context describes the scope -/
  agrees : Agrees b.scope b.ctx

/-- The state `fst` holds the bytes `L` over the value's bytes and otherwise differs from the
state before only in temporaries. -/
def Building.At {width : Width} (b : Building width) (L : List UInt8)
    (fst : Flat.State width.bits) : Prop :=
  L.length = b.ty.size width ∧
    OnlyFresh b.alloc { b.fst with mem := b.fst.mem.writeBytes b.base L } fst

/-- A part of a value of type `ty`: its atom has the part's type, which holds no reference, is
part of `ty` and lies inside it at the part's offset. This is proof-only evidence. -/
structure PartOk (ctx : Check.Ctx) (width : Width) (ty : Ty) (part : (Ty × Nat) × Atom) :
    Prop where
  /-- the atom has the part's type -/
  typed : Check.atomTy ctx part.2 = .ok part.1.1
  /-- the part's type holds no reference -/
  noRef : Lower.Ty.holdsRef part.1.1 = false
  /-- the part's type is part of `ty` -/
  smaller : sizeOf part.1.1 < sizeOf ty
  /-- the part lies inside the value -/
  inside : part.1.2 + part.1.1.size width ≤ ty.size width

/-- The code that writes one part of a value built at the address in slot `a` plus `o`, as
`lowerExp` writes it. -/
def partWrite (scope : Scope) (a o : Nat) : (Ty × Nat) × Atom → M Flat.Stmt :=
  fun ((pty, poff), arg) => do
    let (c, src, _) ← atomSrc scope arg
    return .seq c (← copy scope.width pty src (.mem a (o + poff)))

theorem grows_partWrite (scope : Scope) (a o : Nat) (part : (Ty × Nat) × Atom) :
    Grows (partWrite scope a o part) := by unfold partWrite; grows

/-- A cell in memory of a type smaller than a destination's, with bytes, shares no byte with it:
a destination in fresh storage shares none with any cell, and one at a place lies in its root
cell, whose type is no smaller than the place's. -/
theorem StoreReady.apart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {ty : Ty} {a o : Nat} {target : Target}
    (ready : StoreReady run scope alloc st fst ty (.mem a o) target) (pos : 0 < ty.size width)
    {j : Nat} {c : Cell} {x : Nat} (cell : (cellsOf run scope)[j]? = some c)
    (place : c.place = .mem x) (smaller : sizeOf c.ty < sizeOf ty) (cpos : 0 < c.ty.size width) :
    x + c.ty.size width ≤ (fst.frame.slots a).toNat + o ∨
      (fst.frame.slots a).toNat + o + ty.size width ≤ x := by
  obtain ⟨inv, dest, -⟩ := ready
  have eff : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_ofNat (dest.noWrap a o rfl pos) rfl
  have cspan : c.span width = some ⟨x, c.ty.size width, c.writable⟩ := by
    simp [Cell.span, place]
  cases target with
  | fresh =>
    have := ((dest.fresh rfl).2 _ rfl _ rfl pos).2.2 c (List.mem_of_getElem? cell) _ cspan
    simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega
  | place path =>
    have home := (dest.place path rfl).1
    rw [eff] at home
    obtain ⟨i, ty₀, base, root, lo, hi, size⟩ := homeIn_within inv home
    by_cases same : i = j
    · subst same; rw [cell] at root; cases root; simp at smaller size; omega
    · have := inv.apart i j same ⟨base, ty₀.size width, true⟩ ⟨x, c.ty.size width, c.writable⟩
        (by simp [root, Cell.span]) (by simp [cell, cspan]) (by simp)
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this lo hi
      omega

/-- The code of one part copies the atom's value over the part's bytes and changes nothing else
but temporaries. The atom is found as if memory were as before the value's code, which differs
only inside the value, apart from the atom's bytes. -/
theorem part_written {width : Width} {b : Building width} (ok : b.Ok)
    {part : (Ty × Nat) × Atom} (pok : PartOk b.ctx width b.ty part) {v : Val}
    (value : part.2.eval width b.st.cells = some v) {L : List UInt8}
    {fst : Flat.State width.bits} (now : b.At L fst) {mid after : Alloc} {code : Flat.Stmt}
    (grows : Alloc.Grows b.alloc mid)
    (lowered : partWrite b.scope b.addr b.offset part mid = .ok (code, after)) :
    ∃ fst' bytes, Reaches b.run.flat code fst fst' ∧
      Ty.encodeIn width (homeIn b.run b.scope) part.1.1 v = some bytes ∧
      b.At (overlay L part.1.2 bytes) fst' := by
  obtain ⟨⟨pty, poff⟩, arg⟩ := part
  obtain ⟨typed, noRef, smaller, inside⟩ := pok
  dsimp only at typed noRef smaller inside value ⊢
  simp only [partWrite, M.bind_ok, M.pure_ok] at lowered
  obtain ⟨⟨c, src, aty⟩, m₁, srcOk, cp, m₂, copyOk, rfl, rfl⟩ := lowered
  have tyEq := atomSrc_typed ok.agrees typed srcOk
  subst aty
  obtain ⟨len, state⟩ := now
  have inv := ok.ready.inv
  have bits := inv.runOk.bits
  rw [inv.scopeWidth] at copyOk
  have aBelow : b.addr < b.alloc.nextSlot := ok.ready.dest.reads b.addr (by simp [destReads])
  have g₁ := grows_atomSrc _ _ _ _ _ srcOk
  -- the atom is found as if memory were as before the value's code
  have toV : OnlyFresh b.alloc b.fst { fst with mem := b.fst.mem } :=
    ⟨state.slots, state.dataAddr, rfl, state.world, state.cost⟩
  obtain ⟨V, found⟩ := atomSrc_found ((toV.inv inv).realloc (inv.allocated.grow grows)) srcOk
    value
  have reach : Reaches b.run.flat c fst { V with mem := fst.mem } :=
    Reaches.memFree (atomSrc_code srcOk) found.reach fst.mem
  have slotsV : ∀ n, n < b.alloc.nextSlot → V.frame.slots n = b.fst.frame.slots n :=
    fun n lt => (found.fresh.slots n (Nat.lt_of_lt_of_le lt grows.slots)).trans (state.slots n lt)
  have memV : V.mem = b.fst.mem := found.fresh.mem
  have room := fun pos => DestOk.room ok.ready (ty := b.ty) pos
  -- the atom's bytes, if it has any in memory, lie apart from the value's
  have apart : ∀ (j : Nat) (c' : Cell) (x : Nat), (cellsOf b.run b.scope)[j]? = some c' →
      c'.place = .mem x →
      c'.ty = pty → 0 < pty.size width →
      x + pty.size width ≤ b.base ∨ b.base + b.ty.size width ≤ x :=
    fun j c' x cell place cty pos => by
      have := StoreReady.apart ok.ready (by omega) cell place (cty ▸ smaller) (cty ▸ pos)
      rwa [cty] at this
  have holds : SrcAt (homeIn b.run b.scope) { V with mem := fst.mem } pty v src := by
    cases src with
    | mem t o' =>
      obtain ⟨bytes, enc, fits, readable, read⟩ := found.holds
      refine ⟨bytes, enc, fits, by rw [state.mem, readable_writeBytes, ← memV]; exact readable, ?_⟩
      rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
      obtain ⟨j, c', base, cell, cty, place, at_⟩ := found.memCell t o' rfl
      have blen := Ty.encodeIn_length width _ pty v bytes enc
      have := apart j c' base cell place cty (by omega)
      rw [at_ (by omega)] at read ⊢
      show (fst.mem).readBytes _ _ = _
      rw [state.mem, readBytes_writeBytes_apart _ _ (by rw [blen, len]; exact this), ← memV, read]
    | _ => exact found.holds
  obtain ⟨fst', reach', bytes, enc, fresh⟩ := copy_stored (ctx := b.run.flat) (alloc := m₁)
    { bits, grows := Nat.le_refl _, holds,
      srcBelow := found.below
      destBelow := fun n h => by
        simp only [destReads, List.mem_singleton] at h; subst h
        exact Nat.lt_of_lt_of_le aBelow (grows.trans g₁).slots
      fits := by cases pty <;> simp_all [destFits, Lower.Ty.holdsRef]
      room := fun a' o' h pos => by
        cases h
        obtain ⟨fits, writable⟩ := room (by omega)
        refine ⟨by rw [slotsV _ aBelow]; omega, ?_⟩
        show (fst.mem).writable _ _ = true
        rw [state.mem, writable_writeBytes, slotsV _ aBelow, ← Nat.add_assoc]
        exact writable_within writable inside
      pairApart := fun _ _ _ h => by cases h
      memApart := fun t o' b' p' hs hd => by
        cases hd
        obtain ⟨j, c', base, cell, cty, place, at_⟩ := found.memCell t o' hs
        rcases Nat.eq_zero_or_pos (pty.size width) with zero | pos
        · omega
        have := apart j c' base cell place cty pos
        simp only [Building.base] at this
        show (V.frame.slots t).toNat + o' + _ ≤ (V.frame.slots b.addr).toNat + _ ∨ _
        rw [at_ pos, slotsV _ aBelow]; omega } copyOk
  have blen := Ty.encodeIn_length width _ pty v bytes enc
  refine ⟨fst', bytes, reach.seq reach', enc,
    by simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega,
    fun n lt => (fresh.slots n (Nat.lt_of_lt_of_le lt (grows.trans g₁).slots)).trans
      (slotsV n lt), fresh.dataAddr.trans (found.fresh.dataAddr.trans state.dataAddr), ?_,
    fresh.world.trans (found.fresh.world.trans state.world),
    fresh.cost.trans (found.fresh.cost.trans state.cost)⟩
  rw [fresh.mem]
  show (fst.mem).writeBytes _ bytes = _
  rw [state.mem]
  rcases Nat.eq_zero_or_pos (pty.size width) with zero | pos
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (blen.trans zero)
    simp [overlay, writeBytes_nil]
  obtain ⟨fits, -⟩ := room (by omega)
  rw [slotsV _ aBelow, effectiveAddr_ofNat (by omega) rfl,
    show (b.fst.frame.slots b.addr).toNat + (b.offset + poff) = b.base + poff by
      simp [Building.base]; omega, writeBytes_inside _ _ _ _ _ (by omega)]
  rfl
