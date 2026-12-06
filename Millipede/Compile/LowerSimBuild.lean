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

/-- Bytes zero over `[lo, hi)` stay zero there when bytes are written before `lo`. -/
theorem overlay_zero {L b : List UInt8} {off lo hi : Nat}
    (zero : ∀ i (h : i < L.length), lo ≤ i → i < hi → L[i] = 0) (before : off + b.length ≤ lo) :
    ∀ i (h : i < (overlay L off b).length), lo ≤ i → i < hi → (overlay L off b)[i] = 0 := by
  intro i h lo' hi'
  simp only [overlay, List.getElem_append, List.getElem_take, List.getElem_drop,
    List.length_append, List.length_take, List.length_drop] at h ⊢
  repeat' split
  all_goals first | omega | (apply zero <;> omega)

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

/-- A structure has an offset for each field. -/
theorem fieldOffsets_length (width : Width) : ∀ (fields : TyList) (offset : Nat),
    (Layout.fieldOffsets (fields.shapes width) offset).length = fields.toList.length
  | .nil, _ => rfl
  | .cons _ ts, _ => by
    simp [TyList.shapes, Layout.fieldOffsets, TyList.toList, fieldOffsets_length width ts]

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

section

variable {width : Width} {homeOf : Path → Option PathHome}

/-- The fields of a structure, each written at its offset over zero bytes, leave the bytes that
`TyList.encodeFieldsIn` gives them. -/
theorem writeParts_fields : ∀ (fields : TyList) (vs : List Val) (offset : Nat)
    (L L' : List UInt8), vs.length = fields.toList.length →
    Layout.fieldsEnd (fields.shapes width) offset ≤ L.length →
    (∀ i (h : i < L.length), offset ≤ i → i < Layout.fieldsEnd (fields.shapes width) offset →
      L[i] = 0) →
    writeParts width homeOf ((fields.toList.zip
      (Layout.fieldOffsets (fields.shapes width) offset)).zip vs) L = some L' →
    ∃ bytes, TyList.encodeFieldsIn width homeOf fields vs offset = some bytes ∧
      L' = overlay L offset bytes
  | .nil, vs, offset, L, L', len, _, _, write => by
    cases vs <;> simp_all [TyList.toList, TyList.encodeFieldsIn, writeParts, overlay]
  | .cons t ts, [], _, _, _, len, _, _, _ => by simp [TyList.toList] at len
  | .cons t ts, v :: rest, offset, L, L', len, fits, zero, write => by
    simp only [TyList.toList, TyList.shapes, Layout.fieldOffsets, List.zip_cons_cons, writeParts,
      Option.bind_eq_some_iff] at write
    obtain ⟨here, hhere, write⟩ := write
    have hstart := Layout.roundUp_ge offset (t.shape width).align (Ty.align_pos width t)
    have hlen : here.length = (t.shape width).size := Ty.encodeIn_length width homeOf t v here hhere
    generalize hs : Layout.roundUp offset (t.shape width).align = start at *
    obtain ⟨gap, rfl⟩ : ∃ gap, start = offset + gap := ⟨start - offset, by omega⟩
    simp only [TyList.shapes, Layout.fieldsEnd, hs] at fits zero
    have past := fieldsEnd_ge width ts (offset + gap + (t.shape width).size)
    obtain ⟨later, hlater, rfl⟩ := writeParts_fields ts rest _ _ L'
      (by simpa [TyList.toList] using len)
      (by simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega)
      (overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have llen := TyList.encodeFieldsIn_length width homeOf ts rest _ later hlater
    refine ⟨Layout.zeros gap ++ here ++ later, ?_, ?_⟩
    · simp only [TyList.encodeFieldsIn, hhere, hlater, hs, Ty.align, Ty.size, Nat.add_sub_cancel_left]
    · rw [← hlen, overlay_overlay (by omega) (fun i h lo hi => zero i h lo (by omega))]

/-- The elements of an array, each written at its offset over zero bytes, leave the bytes of
their encodings in order. -/
theorem writeParts_elems {elem : Ty} : ∀ (vs : List Val) (off : Nat) (L L' : List UInt8),
    off + vs.length * elem.size width ≤ L.length →
    (∀ i (h : i < L.length), off ≤ i → i < off + vs.length * elem.size width → L[i] = 0) →
    writeParts width homeOf (((List.range vs.length).map fun i =>
      (elem, off + i * elem.size width)).zip vs) L = some L' →
    ∃ chunks, vs.mapM (Ty.encodeIn width homeOf elem) = some chunks ∧
      L' = overlay L off chunks.flatten
  | [], off, L, L', _, _, write => by
    simp_all [writeParts, overlay]
  | v :: rest, off, L, L', fits, zero, write => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zip_cons_cons, writeParts, Nat.zero_mul, Nat.add_zero, Option.bind_eq_some_iff]
      at write
    obtain ⟨c, hc, write⟩ := write
    have hlen := Ty.encodeIn_length width homeOf elem v c hc
    simp only [List.length_cons, Nat.succ_mul] at fits zero
    have shift : ((fun i => (elem, off + i * elem.size width)) ∘ Nat.succ) =
        (fun i => (elem, off + elem.size width + i * elem.size width)) := by
      funext i; simp [Nat.succ_mul]; omega
    rw [shift] at write
    obtain ⟨cs, hcs, rfl⟩ := writeParts_elems rest (off + elem.size width) _ L'
      (by simp only [overlay, List.length_append, List.length_take, List.length_drop]; omega)
      (overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have flen := mapM_flatten_length (Ty.encodeIn_length width homeOf elem) rest cs hcs
    have zero' := overlay_overlay (L := L) (b := c) (c := cs.flatten) (off := off) (gap := 0)
      (by omega) (fun i h lo hi => zero i h lo (by omega))
    simp only [Nat.add_zero, Layout.zeros, List.replicate_zero, List.nil_append] at zero'
    refine ⟨c :: cs, by simp [List.mapM_cons, hc, hcs], ?_⟩
    rw [← hlen, zero']
    rfl

end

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

/-- The code of the parts of a value, one after another, writes each part's encoding over the
bytes so far. -/
theorem parts_written {width : Width} {b : Building width} (ok : b.Ok) :
    ∀ (items : List ((Ty × Nat) × Atom)) (vs : List Val) {L : List UInt8}
      {fst : Flat.State width.bits} {mid after : Alloc} {codes : List Flat.Stmt},
      (∀ p ∈ items, PartOk b.ctx width b.ty p) →
      (items.map (·.2)).mapM (Atom.eval width b.st.cells) = some vs → b.At L fst →
      Alloc.Grows b.alloc mid →
      items.mapM (partWrite b.scope b.addr b.offset) mid = .ok (codes, after) →
      ∃ fst' L', Reaches b.run.flat (seqs codes) fst fst' ∧
        writeParts width (homeOf := homeIn b.run b.scope) ((items.map (·.1)).zip vs) L =
          some L' ∧ b.At L' fst'
  | [], vs, L, fst, _, _, _, _, values, now, _, lowered => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at values
    simp only [List.mapM_nil, M.pure_ok] at lowered
    obtain ⟨rfl, -⟩ := lowered
    exact ⟨fst, L, Reaches.skip fst, by simp [writeParts], now⟩
  | p :: items, vs, L, fst, mid, after, codes, oks, values, now, grows, lowered => by
    simp only [List.mapM_cons, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨c, m₁, pOk, cs, m₂, restOk, rfl, rfl⟩ := lowered
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at values
    obtain ⟨v, hv, vs', hvs, rfl⟩ := values
    obtain ⟨fst₁, bytes, reach, enc, now₁⟩ :=
      part_written ok (oks p (by simp)) hv now grows pOk
    obtain ⟨fst', L', reach', write, now'⟩ := parts_written ok items vs'
      (fun q hq => oks q (by simp [hq])) hvs now₁
      (grows.trans (grows_partWrite _ _ _ _ _ _ _ pOk)) restOk
    exact ⟨fst', L', Reaches.seqs_cons reach reach', by simp [writeParts, enc, write], now'⟩

/-! ## Structures and arrays -/

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; simp [← h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, hs, rfl⟩ := h
    simp [mapM_length hs]

theorem mem_zip_map {α β γ : Type} {f : α → β} :
    ∀ {xs : List α} {ys : List γ} {p : α × γ}, p ∈ xs.zip ys → (f p.1, p.2) ∈ (xs.map f).zip ys
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, p, h => by
    simp only [List.zip_cons_cons, List.mem_cons, List.map_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_zip_map h)

/-- A construction the types accept builds a structure or an array without references from atoms
of its parts' types. -/
theorem typed_mk {ctx : Check.Ctx} {ty : Ty} {args : List Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.mk ty args) = .ok t) :
    t = some ty ∧ Lower.Ty.holdsRef ty = false ∧ ∃ tys, Check.checkArgs ctx tys args = .ok () ∧
      ((∃ fields name, ty = .struct fields name ∧ tys = fields.toList) ∨
        ∃ elem n, ty = .arr elem n ∧ tys = List.replicate n elem) := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases ty <;> simp only [] at h <;> (repeat' split at h) <;> cases h
  all_goals simp_all [Lower.Ty.holdsRef]
  exact ⟨_, ‹_›, _, _, ⟨rfl, rfl⟩, rfl⟩

/-- Code that starts with a tick and then reaches a state that stores a value finishes as the
term does. -/
theorem finish_stored {width : Width} {run : Run width} {scope : Scope} {alloc after : Alloc}
    {st : Core.State} {fst fst' : Flat.State width.bits} {ty : Ty} {dest : Dest}
    {target : Target} {v : Val} {rest : Flat.Stmt}
    (start : TermStart run scope alloc after st.tick { fst with cost := fst.cost + 1 } ty dest
      target) (grows : Alloc.Grows alloc after) (unit : ty = .unit → v = .unit)
    (reach : Reaches run.flat rest { fst with cost := fst.cost + 1 } fst')
    (stored : Stored (homeIn run scope) alloc ty v { fst with cost := fst.cost + 1 } fst' dest) :
    ∃ fuel, Finish run scope alloc (some ty) dest target fst ⟨.normal v, st.tick⟩
      (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) :=
  finish_after_tick reach (stored_finish ⟨start.inv, start.dest,
    Nat.le_trans grows.size start.fits⟩ stored unit)

/-- A structure or an array built from atoms is encoded at the destination: its code writes
zeros over the value's bytes, then each part's encoding at its offset. -/
theorem mk_sim (width : Width) (ty : Ty) (args : List Atom) : ExpSim width (.mk ty args) := by
  intro run low chk target st fst out before eval
  obtain ⟨chkTy, noRef, tys, checked, shape⟩ := typed_mk before.typed
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨vs, values, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at values
  have start := before.start chkTy
  have growsAll := lowerExp_grows _ _ _ _ _ _ before.lowered
  have scopeWidth := before.inv.scopeWidth
  have notUnit : ty = .unit → Val.agg vs = .unit := by
    rcases shape with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  rw [chkTy]
  cases hd : low.dest with
  | none =>
    simp only [hd, M.pure_ok] at lowered
    obtain ⟨code, -⟩ := lowered
    rw [hd] at start
    obtain ⟨fuel, ran⟩ := Reaches.tick (ctx := run.flat) fst 1
    exact ⟨fuel, by
      rw [← code, ran]
      exact (stored_finish ⟨start.inv, start.dest, Nat.le_trans growsAll.size start.fits⟩
        (OnlyFresh.refl _ _) notUnit).restart rfl rfl⟩
  | slot n | pair n => simp [hd, memDest, refuse, throw, throwThe, MonadExceptOf.throw,
      StateT.lift, M.bind_ok, Functor.map, Except.map] at lowered
  | mem a o =>
  rw [hd] at start
  have vsLen := mapM_length values
  -- the parts, the code and the bytes the parts make, for a structure or an array
  obtain ⟨parts, zero, writes, a₃, a₄, len, oks, zeroOk, writesOk, code, encodes⟩ :
      ∃ (parts : List (Ty × Nat)) (zero : Flat.Stmt) (writes : List Flat.Stmt) (a₃ a₄ : Alloc),
        parts.length = args.length ∧
        (∀ p ∈ parts.zip args, PartOk chk.ctx width ty p) ∧
        zeroBytes (ty.size width) a o low.before = .ok (zero, a₃) ∧
        (parts.zip args).mapM (partWrite low.scope a o) a₃ = .ok (writes, a₄) ∧
        low.code = seqs ([.tick 1, zero] ++ writes) ∧
        ∀ L', writeParts width (homeIn run low.scope) (parts.zip vs)
          (Layout.zeros (ty.size width)) = some L' →
          Ty.encodeIn width (homeIn run low.scope) ty (.agg vs) = some L' := by
    rcases shape with ⟨fields, name, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
    · simp only [hd, memDest, M.pure_ok, M.bind_ok] at lowered
      obtain ⟨_, _, ⟨rfl, rfl⟩, parts, _, ⟨rfl, rfl⟩, rest⟩ := lowered
      split at rest
      · simp [M.bind_ok, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
          Except.map] at rest
      simp only [M.bind_ok, M.pure_ok] at rest
      obtain ⟨zero, a₃, zeroOk, writes, a₄, writesOk, code, -⟩ := rest
      rw [scopeWidth] at zeroOk
      have offsLen := fieldOffsets_length width fields 0
      have sizeEnd : Layout.fieldsEnd (fields.shapes width) 0 ≤ (Ty.struct fields name).size width :=
        Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)
      refine ⟨_, zero, writes, a₃, a₄, by omega, fun p hp => ?_, zeroOk, writesOk, code.symm,
        fun L' write => ?_⟩
      · have hp₁ := (List.of_mem_zip hp).1
        simp only [TyList.fieldOffsets, scopeWidth] at hp₁
        have hmem := (List.of_mem_zip hp₁).1
        have typed := mem_zip_map (f := Prod.fst) hp
        simp only [TyList.fieldOffsets, scopeWidth] at typed
        rw [List.map_fst_zip (by omega)] at typed
        have := TyList.sizeOf_mem hmem
        exact ⟨tysOk _ typed,
          Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using noRef) _ hmem,
          Nat.lt_of_lt_of_le this (by simp; omega),
          Nat.le_trans (fields_inside width fields 0 _ hp₁) sizeEnd⟩
      · simp only [TyList.fieldOffsets, scopeWidth] at write
        obtain ⟨bytes, enc, rfl⟩ := writeParts_fields fields vs 0 _ L' (by omega)
          (by simpa [Layout.zeros] using sizeEnd) (fun i h _ _ => by simp [Layout.zeros]) write
        simp [Ty.encodeIn, enc, overlay, Layout.zeros, List.drop_replicate, Ty.size, Ty.shape]
    · simp only [hd, memDest, M.pure_ok, M.bind_ok] at lowered
      obtain ⟨_, _, ⟨rfl, rfl⟩, parts, _, ⟨rfl, rfl⟩, rest⟩ := lowered
      split at rest
      · simp [M.bind_ok, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
          Except.map] at rest
      simp only [M.bind_ok, M.pure_ok] at rest
      obtain ⟨zero, a₃, zeroOk, writes, a₄, writesOk, code, -⟩ := rest
      rw [scopeWidth] at zeroOk
      simp only [List.length_map, List.length_range, ne_eq, Decidable.not_not] at *
      refine ⟨_, zero, writes, a₃, a₄, by simpa using tysLen, fun p hp => ?_, zeroOk, writesOk,
        code.symm, fun L' write => ?_⟩
      · obtain ⟨⟨pt, poff⟩, arg⟩ := p
        have typed := mem_zip_map (f := Prod.fst) hp
        obtain ⟨i, lt, hi⟩ := List.mem_map.1 (List.of_mem_zip hp).1
        simp only [Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simp only [List.map_map, Function.comp_def, List.map_const', List.length_range] at typed
        refine ⟨tysOk _ typed, by simpa [Lower.Ty.holdsRef] using noRef, by simp; omega, ?_⟩
        simp only [scopeWidth, Ty.size, Ty.shape]
        have := Nat.mul_le_mul_right (elem.shape width).size (show i + 1 ≤ n by have := List.mem_range.1 lt; omega)
        simpa [Nat.add_mul] using this
      · simp only [scopeWidth] at write
        have nLen : vs.length = n := by simp at tysLen; omega
        have fitsZ : 0 + vs.length * elem.size width ≤
            (Layout.zeros (Ty.size width (elem.arr n))).length := by
          simp only [Layout.zeros, List.length_replicate, Ty.size, Ty.shape, nLen]
          omega
        obtain ⟨chunks, hch, rfl⟩ := writeParts_elems (elem := elem) vs 0 _ L' fitsZ
          (fun i h _ _ => by simp [Layout.zeros]) (by simpa [nLen] using write)
        have flen := mapM_flatten_length (Ty.encodeIn_length width _ elem) vs chunks hch
        simp [Ty.encodeIn, nLen, hch, overlay, Layout.zeros, List.drop_replicate, flen, Ty.size,
          Ty.shape]
  -- zeros over the value's bytes, then its parts
  have ok : Building.Ok (width := width) ⟨run, low.scope, low.before, st.tick,
      { fst with cost := fst.cost + 1 }, ty, a, o, target, chk.ctx⟩ :=
    ⟨⟨start.inv, start.dest, Nat.le_trans growsAll.size start.fits⟩, before.agrees⟩
  have bits := start.inv.runOk.bits
  have room := fun pos => DestOk.room ok.ready (ty := ty) pos
  obtain ⟨fst₂, reach₂, fresh₂⟩ := zeroBytes_reaches (ctx := run.flat) zeroOk
    { bits, below := ok.ready.dest.reads a (by simp [destReads])
      fits := fun pos => by rw [← bits]; exact (room pos).1
      writable := by
        rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
        · simp [zero, Memory.writable]
        · exact (room pos).2 }
  obtain ⟨fst', L', reach', write, now'⟩ := parts_written ok (parts.zip args) vs oks
    (by rw [List.map_snd_zip (by omega)]; exact values) ⟨by simp [Layout.zeros], fresh₂⟩
    ((show Grows (zeroBytes (ty.size width) a o) by grows) _ _ _ zeroOk) writesOk
  rw [List.map_fst_zip (by omega)] at write
  have stored : Stored (homeIn run low.scope) low.before ty (.agg vs)
      { fst with cost := fst.cost + 1 } fst' (.mem a o) := by
    refine ⟨L', encodes L' write, ?_⟩
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · obtain rfl : L' = [] := List.eq_nil_of_length_eq_zero (now'.1.trans zero)
      simpa [writeBytes_nil] using now'.2
    · rw [effectiveAddr_ofNat (ok.ready.dest.noWrap a o rfl pos) rfl]; exact now'.2
  rw [code]
  exact finish_stored start growsAll notUnit (Reaches.seqs_cons reach₂ reach') stored

/-! ## Enum values -/

/-- A constructor the types accept builds an enum value without references from an atom of its
payload's type. -/
theorem typed_ctor {ctx : Check.Ctx} {ty : Ty} {tag : Nat} {payload : Atom} {t : Option Ty}
    (h : Check.typeOf ctx (.ctor ty tag payload) = .ok t) :
    t = some ty ∧ Lower.Ty.holdsRef ty = false ∧ ∃ payloads name pty, ty = .enum payloads name ∧
      payloads.get? tag = some pty ∧ Check.atomTy ctx payload = .ok pty := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases ty <;> simp only [] at h <;> (repeat' split at h) <;> cases h
  all_goals simp_all [Lower.Ty.holdsRef]
  exact Borrow.NoAlias.expectAtom_ok ‹_›

/-- The payload of constructor `tag` is encoded as its type. -/
theorem encodeAtIn_get {width : Width} {homeOf : Path → Option PathHome} :
    ∀ {payloads : TyList} {tag : Nat} {pty : Ty}, payloads.get? tag = some pty → ∀ v,
      TyList.encodeAtIn width homeOf payloads tag v = Ty.encodeIn width homeOf pty v
  | .nil, _, _, h, _ => by simp [TyList.get?] at h
  | .cons _ _, 0, _, h, _ => by simp only [TyList.get?, Option.some.injEq] at h; subst h; rfl
  | .cons _ ts, k + 1, _, h, v => encodeAtIn_get (payloads := ts) (tag := k) h v

/-- A tag written over zeros and then a payload at its offset leave an enum value's bytes. -/
theorem overlay_tag {n p : Nat} {t q : List UInt8} (tp : t.length ≤ p) (fits : p + q.length ≤ n) :
    overlay (overlay (Layout.zeros n) 0 t) p q =
      t ++ Layout.zeros (p - t.length) ++ q ++ Layout.zeros (n - p - q.length) := by
  apply List.ext_getElem
  · simp [overlay, Layout.zeros]; omega
  intro i h₁ h₂
  simp only [overlay, Layout.zeros, List.length_append, List.length_take, List.length_drop,
    List.length_replicate] at h₁ h₂ ⊢
  simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_append,
    List.length_take, List.length_drop, List.getElem_replicate, List.length_replicate]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega)

/-- An enum value built from a constructor and a payload atom is encoded at the destination: its
code writes zeros over the value's bytes, then the tag, then the payload's encoding at the
payload's offset. -/
theorem ctor_sim (width : Width) (ty : Ty) (tag : Nat) (payload : Atom) :
    ExpSim width (.ctor ty tag payload) := by
  intro run low chk target st fst out before eval
  obtain ⟨chkTy, noRef, payloads, name, pty, rfl, hpty, typed⟩ := typed_ctor before.typed
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have start := before.start chkTy
  have growsAll := lowerExp_grows _ _ _ _ _ _ before.lowered
  have scopeWidth := before.inv.scopeWidth
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  rw [chkTy]
  cases hd : low.dest with
  | none =>
    simp only [hd, M.pure_ok] at lowered
    obtain ⟨code, -⟩ := lowered
    rw [hd] at start
    obtain ⟨fuel, ran⟩ := Reaches.tick (ctx := run.flat) fst 1
    exact ⟨fuel, by
      rw [← code, ran]
      exact (stored_finish ⟨start.inv, start.dest, Nat.le_trans growsAll.size start.fits⟩
        (OnlyFresh.refl _ _) (by simp)).restart rfl rfl⟩
  | slot n | pair n => simp [hd, memDest, refuse, throw, throwThe, MonadExceptOf.throw,
      StateT.lift, M.bind_ok, Functor.map, Except.map] at lowered
  | mem a o =>
  rw [hd] at start
  simp only [hd, memDest, M.pure_ok, M.bind_ok] at lowered
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ := lowered
  simp only [hpty, M.bind_ok, M.pure_ok] at rest
  obtain ⟨_, _, ⟨rfl, rfl⟩, rest⟩ := rest
  split at rest
  · simp [M.bind_ok, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
      Except.map] at rest
  next tagFits =>
  simp only [M.bind_ok, M.pure_ok] at rest
  obtain ⟨zero, a₃, zeroOk, tagW, a₄, tagOk, ⟨c, src, aty⟩, a₅, srcOk, write, a₆, copyOk, code,
    -⟩ := rest
  have bits := start.inv.runOk.bits
  rw [scopeWidth] at zeroOk tagOk tagFits
  obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
  obtain rfl : tagW = .w8 := by cases tagW <;> simp_all [Flat.Width.bytes, Width.bytes]
  -- the layout of the enum: the tag word, then the payload at its offset
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  have payAfter : 8 ≤ Layout.payloadOffset width (payloads.shapes width) := by
    rw [← bytes8]; exact Layout.roundUp_ge _ _ (Layout.maxAlign_pos _)
  have payInside : Layout.payloadOffset width (payloads.shapes width) + pty.size width ≤
      (Ty.enum payloads name).size width := by
    have := maxSize_ge width payloads tag pty hpty
    refine Nat.le_trans (by omega) (Layout.roundUp_ge _ _ ?_)
    exact Nat.lt_of_lt_of_le (_root_.Millipede.Core.Width.bytes_pos width) (Nat.le_max_left _ _)
  have ok : Building.Ok (width := width) ⟨run, low.scope, low.before, st.tick,
      { fst with cost := fst.cost + 1 }, .enum payloads name, a, o, target, chk.ctx⟩ :=
    ⟨⟨start.inv, start.dest, Nat.le_trans growsAll.size start.fits⟩, before.agrees⟩
  have pos : 0 < (Ty.enum payloads name).size width := by omega
  obtain ⟨fits, writable⟩ := DestOk.room ok.ready pos
  dsimp only at fits writable
  have aBelow := ok.ready.dest.reads a (by simp [destReads])
  -- zeros over the value's bytes
  obtain ⟨fst₂, reach₂, fresh₂⟩ := zeroBytes_reaches (ctx := run.flat)
    (st := { fst with cost := fst.cost + 1 }) zeroOk
    { bits, below := aBelow, fits := fun _ => by rw [← bits]; exact fits, writable }
  -- the tag
  have store := Reaches.store (ctx := run.flat) (st := fst₂) (width := .w8) (base := .slot a)
    (offset := o) (src := .imm tag)
    (effectiveAddr_ofNat (base := (fst.frame.slots a).toNat) (by omega)
      (by simp [Flat.Operand.eval, fresh₂.slots a aBelow]))
    (by rw [fresh₂.mem, writable_writeBytes]
        exact writable_within (start := 0) (len := 8) (by simpa using writable) (by omega))
  have now₃ : Building.At (width := width) ⟨run, low.scope, low.before, st.tick,
      { fst with cost := fst.cost + 1 }, .enum payloads name, a, o, target, chk.ctx⟩
      (overlay (Layout.zeros ((Ty.enum payloads name).size width)) 0 (Memory.natBytes tag 8))
      { fst₂ with mem := (fst₂.mem.writeNat ((fst.frame.slots a).toNat + o) Flat.Width.w8.bytes
        ((Flat.Operand.imm tag).eval fst₂.frame).toNat) } := by
    refine ⟨by simp [overlay, Layout.zeros]; omega, fresh₂.slots, fresh₂.dataAddr, ?_,
      fresh₂.world, fresh₂.cost⟩
    have inside := writeBytes_inside fst.mem ((fst.frame.slots a).toNat + o) 0
      (Layout.zeros ((Ty.enum payloads name).size width)) (Memory.natBytes tag 8)
      (by simp [Layout.zeros]; omega)
    simp only [Nat.add_zero] at inside
    simp only [Memory.writeNat, Flat.Width.bytes, Operand.eval_imm, BitVec.toNat_ofNat, bits,
      Nat.mod_eq_of_lt (show tag < 2 ^ 64 by rw [← bits]; omega), fresh₂.mem]
    exact inside
  -- the payload
  obtain ⟨fst', bytes, reach', enc, now'⟩ := part_written ok
    (part := ((pty, Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)),
      payload))
    ⟨typed, Borrow.NoAlias.holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using noRef) hpty,
      Nat.lt_of_lt_of_le (TyList.sizeOf_get _ _ _ hpty) (by simp; omega),
      by rw [scopeWidth]; exact payInside⟩ value now₃
    ((show Grows (zeroBytes ((Ty.enum payloads name).size width) a o) by grows) _ _ _ zeroOk)
    (by simp only [partWrite, M.bind_ok, M.pure_ok]; exact ⟨_, _, srcOk, _, _, copyOk, rfl, rfl⟩)
  simp only [scopeWidth] at enc now'
  have blen := Ty.encodeIn_length width _ pty v bytes enc
  have stored : Stored (homeIn run low.scope) low.before (.enum payloads name) (.enum tag v)
      { fst with cost := fst.cost + 1 } fst' (.mem a o) := by
    refine ⟨_, ?_, by
      rw [effectiveAddr_ofNat (base := (fst.frame.slots a).toNat) (by omega) rfl]; exact now'.2⟩
    rw [overlay_tag (by simp; omega) (by omega)]
    simp [Ty.encodeIn, show tag < 2 ^ width.bits by omega, encodeAtIn_get hpty, enc,
      Layout.enumBytes, bytes8, Ty.size, Ty.shape]
  rw [← code]
  exact finish_stored start growsAll (by simp) (Reaches.seqs_cons reach₂
    (Reaches.seqs_cons store reach')) stored
