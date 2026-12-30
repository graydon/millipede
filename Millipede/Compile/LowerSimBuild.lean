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

/-- The bytes `L` with the encoding of each part written over them at its offset, or `none` when
a part has no encoding of its type. -/
private def writeParts (width : Width) (homeOf : Path → Option PathHome) :
    List ((Ty × Nat) × Val) → List UInt8 → Option (List UInt8)
  | [], L => some L
  | ((t, off), v) :: rest, L =>
    (Ty.encodeIn width homeOf t v).bind fun b =>
      writeParts width homeOf rest (Bytes.overlay L off b)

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
            L' = Bytes.overlay L offset bytes
  | .nil, [], offset, L, L', _, _, _, write => by
    simp only [TyList.toList, List.zip_nil_left, writeParts, Option.some.injEq] at write
    subst write
    exact ⟨[], rfl, by simp⟩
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
        (Bytes.overlay L (offset + gap) here).length := by
      rw [Bytes.overlay_length (by omega)]
      exact fits
    obtain ⟨later, hlater, rfl⟩ :=
      writeParts_fields ts rest _ _ L' (by simpa [TyList.toList] using len) hOvLen
        (Bytes.overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have llen := TyList.encodeFieldsIn_length width homeOf ts rest _ later hlater
    exact
      ⟨Layout.zeros gap ++ here ++ later, by
        simp only [TyList.encodeFieldsIn, hhere, hlater, hs, Ty.align, Ty.size,
          Nat.add_sub_cancel_left],
        by
        simpa [← hlen, Layout.zeros] using
          Bytes.overlay_overlay (L := L) (off := offset) (gap := gap) (b := here) (c := later)
            (gap' := 0) (by omega) (fun i h lo hi => zero i h lo (by omega))⟩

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
          vs.mapM (Ty.encodeIn width homeOf elem) = some chunks ∧
            L' = Bytes.overlay L off chunks.flatten
  | [], off, L, L', _, _, write => by
    simp only [List.length_nil, List.range_zero, List.map_nil, List.zip_nil_left, writeParts,
      Option.some.injEq] at write
    subst write
    exact ⟨[], rfl, by simp⟩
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
      off + elem.size width + rest.length * elem.size width ≤ (Bytes.overlay L off c).length := by
      rw [Bytes.overlay_length (by omega)]
      omega
    obtain ⟨cs, hcs, rfl⟩ :=
      writeParts_elems rest (off + elem.size width) _ L' hOvLen
        (Bytes.overlay_zero (fun i h _ _ => zero i h (by omega) (by omega)) (by omega)) write
    have flen := mapM_flatten_length (Ty.encodeIn_length width homeOf elem) rest cs hcs
    have hOv :=
      Bytes.overlay_overlay (L := L) (b := c) (c := cs.flatten) (off := off) (gap := 0) (gap' := 0)
        (by omega) fun i h lo hi => zero i h lo (by omega)
    simp only [Nat.add_zero, Layout.zeros, List.replicate_zero, List.nil_append] at hOv
    refine ⟨c :: cs, by simp [List.mapM_cons, hc, hcs], ?_⟩
    rw [← hlen, hOv]
    simp

end

/-! ## Code that keeps memory -/

/-- The code that finds an atom is `skip` or takes a frame address, so it runs the same way over
any memory. -/
private theorem atomSrc_memFree {w : Nat} {ctx : Flat.Ctx w} {scope : Scope} {atom : Atom} :
    ∀ {alloc mid : Alloc} {code : Flat.Stmt} {src : Src} {ty : Ty} {st st' : Flat.State w},
      atomSrc scope atom alloc = .ok ((code, src, ty), mid) →
        Reaches ctx code st st' →
        ∀ mem : Memory, Reaches ctx code { st with mem } { st' with mem } := by
  intro alloc mid code src ty st st' h reach mem
  have skip : code = .skip → Reaches ctx code { st with mem } { st' with mem } := fun hC => by
    rw [hC] at reach ⊢
    rw [reach.skip_inv]
    exact Reaches.skip _
  cases atom with
  | lit _ _ =>
    simp only [atomSrc] at h
    split at h <;> simp only [M.pure_ok, Prod.mk.injEq] at h <;> exact skip h.1.1.symm
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at h
    exact skip h.1.1.symm
  | var idx =>
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at h
    | some var =>
      simp only [atomSrc, varSrc, hv] at h
      cases home : var.home <;> simp only [home] at h
      · simp only [M.pure_ok, Prod.mk.injEq] at h
        exact skip h.1.1.symm
      · cases hty : var.ty <;> simp only [hty, M.pure_ok, Prod.mk.injEq] at h <;>
          exact skip h.1.1.symm
      · have hF := freshSlot_bind_ok h
        obtain ⟨hTriple, -⟩ := M.pure_ok.1 hF
        obtain ⟨hCode, -⟩ := Prod.mk.inj hTriple
        rw [← hCode] at reach ⊢
        obtain ⟨_ | fuel, e⟩ := reach
        · simp [Flat.exec] at e
        · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e
          rw [← e]
          exact Reaches.frameAddr _ alloc.nextSlot _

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

/-- A cell in memory with bytes shares no byte with a destination, which is fresh storage. -/
private theorem StoreReady.apart {alloc : Alloc} {a o x : Nat} {c : Cell}
    (ready : StoreReady run scope alloc st fst ty (.mem a o)) (pos : 0 < ty.size width)
    (cell : c ∈ cellsOf run scope ∧ c.place = .mem x ∧ 0 < c.ty.size width) :
    x + c.ty.size width ≤ (fst.frame.slots a).toNat + o ∨
      (fst.frame.slots a).toNat + o + ty.size width ≤ x := by
  have eff : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl
  have hDisj :=
    (ready.dest.fresh.2 _ rfl _ rfl pos).2.2 c cell.1 ⟨x, c.ty.size width, c.writable⟩
      (by simp [Cell.span, cell.2.1])
  have hCpos := cell.2.2
  simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj
  omega

/-- Transfers a found atom source from the initial memory to the partially written building
memory. -/
private theorem part_holds_over_mem {b : Building width} {part : (Ty × Nat) × Atom} {val : Val}
    {bytes : List UInt8} :
    ∀ {fst afterAtom : Flat.State width.bits} {mid m₁ : Alloc} {srcCode : Flat.Stmt} {src : Src},
      b.At bytes fst →
        AtomFound b.run b.scope mid m₁ srcCode { fst with mem := b.fst.mem } afterAtom part.1.1 val
          src →
        (∀ t o',
          src = .mem t o' →
            0 < part.1.1.size width →
            (afterAtom.frame.slots t).toNat + o' + part.1.1.size width ≤ b.base ∨
              b.base + b.ty.size width ≤ (afterAtom.frame.slots t).toNat + o') →
        SrcAt (homeIn b.run b.scope) { afterAtom with mem := fst.mem } part.1.1 val src := by
  intro fst afterAtom mid m₁ srcCode src now found apart
  cases hSrc : src with
  | mem t o' =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    obtain ⟨bs, hMem⟩ := MemSrcInfo.of_srcAt hHolds
    refine ⟨bs, hMem.enc, hMem.fits, ?_, ?_⟩
    · rw [now.2.mem, readable_writeBytes, ← found.fresh.mem]
      exact hMem.readable
    · rcases Nat.eq_zero_or_pos bs.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]
        simp [Memory.readBytes]
      · have blen := Ty.encodeIn_length width _ part.1.1 val bs hMem.enc
        have hApart := apart t o' hSrc (by omega)
        have hDisj :
          Span.disjoint ⟨(afterAtom.frame.slots t).toNat + o', bs.length, true⟩
              ⟨b.base, bytes.length, true⟩ =
            true := by
          simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, blen, now.1]
          omega
        show fst.mem.readBytes _ _ = _
        rw [now.2.mem, Memory.readBytes_writeBytes_disjoint hDisj, ← found.fresh.mem, hMem.read]
  | none
  | word _
  | pair _
  | wide _ _ =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    exact hHolds

/-- Builds `CopyReady` for one part of `part_written`. -/
private theorem part_copy_ready {b : Building width} {part : (Ty × Nat) × Atom} {val : Val}
    {bytes : List UInt8} :
    ∀ {fst afterAtom : Flat.State width.bits} {mid m₁ : Alloc} {srcCode : Flat.Stmt} {src : Src},
      b.Ok →
        PartOk b.ctx width b.ty part →
        b.At bytes fst →
        Alloc.Grows b.alloc mid →
        Alloc.Grows mid m₁ →
        AtomFound b.run b.scope mid m₁ srcCode { fst with mem := b.fst.mem } afterAtom part.1.1 val
          src →
        CopyReady (homeIn b.run b.scope) m₁ m₁ { afterAtom with mem := fst.mem } part.1.1 val src
          (.mem b.addr (b.offset + part.1.2)) := by
  intro fst afterAtom mid m₁ srcCode src ok pok now grows g₁ foundTy
  have aBelow := ok.ready.dest.reads b.addr (by simp [destReads])
  have slotsV : ∀ n, n < b.alloc.nextSlot → afterAtom.frame.slots n = b.fst.frame.slots n :=
    fun n lt => (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt grows.slots)).trans (now.2.slots n lt)
  have apart :
    ∀ t o',
      src = .mem t o' →
        0 < part.1.1.size width →
        (afterAtom.frame.slots t).toNat + o' + part.1.1.size width ≤ b.base ∨
          b.base + b.ty.size width ≤ (afterAtom.frame.slots t).toNat + o' :=
    fun t o' hs pos => by
    obtain ⟨j, c', hBaseEx⟩ := foundTy.memCell t o' hs
    obtain ⟨base, hLookup, hRest⟩ := hBaseEx
    rw [hRest.2.2 pos]
    have hInside := pok.inside
    have hCpos : 0 < c'.ty.size width := by
      rw [hRest.1]
      exact pos
    simpa [Building.base, hRest.1] using
      StoreReady.apart ok.ready (by omega) ⟨List.mem_of_getElem? hLookup, hRest.2.1, hCpos⟩
  have hNoRef := pok.noRef
  have hInside := pok.inside
  exact
    { grows := Nat.le_refl _
      holds := part_holds_over_mem now foundTy apart
      srcBelow := foundTy.below
      destBelow := fun n h => by
        simp only [destReads, List.mem_singleton] at h
        subst h
        exact Nat.lt_of_lt_of_le aBelow (grows.trans g₁).slots
      fits := by
        cases hPty : part.1.1 <;> simp only [destFits, Lower.Ty.holdsRef, hPty] at hNoRef ⊢
        all_goals
          first
          | rfl
          | exact hNoRef
          | cases hNoRef
      room := fun a' o' h pos => by
        cases h
        obtain ⟨fits, writable⟩ := DestOk.room ok.ready (ty := b.ty) (by omega)
        refine
          ⟨by
            rw [slotsV _ aBelow]
            omega, ?_⟩
        show fst.mem.writable _ _ = true
        rw [now.2.mem, writable_writeBytes, slotsV _ aBelow, ← Nat.add_assoc]
        exact writable_within writable hInside
      pairApart := by simp
      memApart := fun t o' b' p' hs hd => by
        cases hd
        rcases Nat.eq_zero_or_pos (part.1.1.size width) with zero | pos
        · omega
        · have hAp := apart t o' hs pos
          simp only [Building.base] at hAp
          dsimp only
          rw [slotsV _ aBelow]
          omega }

/-- Outcome of writing one part of a `Building`. This is a mix of data and proof obligations. -/
private structure PartWriteOut {width : Width} (b : Building width) (part : (Ty × Nat) × Atom)
    (v : Val) (L : List UInt8) (fst : Flat.State width.bits) (mid after : Alloc)
    (code : Flat.Stmt) where
  /-- Flat state after writing the part -/
  fst' : Flat.State width.bits
  /-- loop iterations charged by copying the part -/
  charged : Nat
  /-- encoded bytes of the part -/
  bytes : List UInt8
  /-- work budget accounts for `charged` -/
  workLe : mid.work + charged ≤ after.work
  /-- lowered part write reaches `fst'` with `charged` extra cost -/
  reach : Reaches b.run.flat code fst { fst' with cost := fst'.cost + charged }
  /-- part value encodes to `bytes` -/
  enc : Ty.encodeIn width (homeIn b.run b.scope) part.1.1 v = some bytes
  /-- `Building.At` holds with `bytes` overlaid at `part.1.2` -/
  atAfter : b.At (Bytes.overlay L part.1.2 bytes) fst'

/-- Shows that overlaying a copied part over `fst.mem` yields `Bytes.overlay L part.1.2 bytes`. -/
private theorem part_written_mem {b : Building width} {part : (Ty × Nat) × Atom} {val : Val}
    {L bytes : List UInt8} :
    ∀ {fst afterAtom fst' : Flat.State width.bits},
      b.Ok →
        PartOk b.ctx width b.ty part →
        b.At L fst →
        (∀ n, n < b.alloc.nextSlot → afterAtom.frame.slots n = b.fst.frame.slots n) →
        Ty.encodeIn width (homeIn b.run b.scope) part.1.1 val = some bytes →
        fst'.mem =
          fst.mem.writeBytes (effectiveAddr (afterAtom.frame.slots b.addr) (b.offset + part.1.2))
            bytes →
        fst'.mem = b.fst.mem.writeBytes b.base (Bytes.overlay L part.1.2 bytes) := by
  intro fst afterAtom fst' ok pok now slotsEq enc hMem
  have aBelow := ok.ready.dest.reads b.addr (by simp [destReads])
  have blen := Ty.encodeIn_length width _ part.1.1 val bytes enc
  rw [hMem]
  show fst.mem.writeBytes _ bytes = _
  rw [now.2.mem]
  rcases Nat.eq_zero_or_pos (part.1.1.size width) with zero | pos
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (blen.trans zero)
    simp [writeBytes_nil]
  · have hInside := pok.inside
    obtain ⟨fits, -⟩ := DestOk.room ok.ready (ty := b.ty) (by omega)
    have hBaseEq :
      (b.fst.frame.slots b.addr).toNat + (b.offset + part.1.2) = b.base + part.1.2 := by
      simp [Building.base]
      omega
    have hNowLen := now.1
    rw [slotsEq _ aBelow, effectiveAddr_ofNat (by omega) rfl, hBaseEq,
      Bytes.writeBytes_overlay b.fst.mem b.base part.1.2 L bytes (by omega)]

/-- The code of one part copies the atom's value over the part's bytes and changes nothing else
but temporaries. -/
private theorem part_written {b : Building width} {part : (Ty × Nat) × Atom} {val : Val}
    {bytes : List UInt8} :
    ∀ {fst : Flat.State width.bits} {mid after : Alloc} {code : Flat.Stmt},
      b.Ok →
        PartOk b.ctx width b.ty part →
        part.2.eval width b.st.cells = some val →
        b.At bytes fst →
        Alloc.Grows b.alloc mid →
        partWrite b.scope b.addr b.offset part mid = .ok (code, after) →
        Nonempty (PartWriteOut b part val bytes fst mid after code) := by
  intro fst mid after code ok pok value now grows lowered
  simp only [partWrite] at lowered
  obtain ⟨rSrc, stepSrc⟩ := BindStep.of_bind lowered
  obtain ⟨rCp, stepCp⟩ := BindStep.of_bind stepSrc.next
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 stepCp.next
  have tyEq : rSrc.val.2.2 = part.1.1 :=
    atomSrc_typed ok.agrees
      ⟨part.2, part.1.1, mid, rSrc.mid, rSrc.val.1, rSrc.val.2.1, rSrc.val.2.2⟩ pok.typed
      stepSrc.first
  have copyOk := stepCp.first
  rw [ok.ready.inv.scopeWidth] at copyOk
  have g₁ := grows_atomSrc b.scope part.2 mid rSrc.val rSrc.mid stepSrc.first
  have toV : OnlyFresh b.alloc b.fst { fst with mem := b.fst.mem } :=
    ⟨now.2.slots, now.2.dataAddr, rfl, now.2.world, now.2.cost⟩
  obtain ⟨afterAtom, found⟩ :=
    atomSrc_found ((toV.inv ok.ready.inv).realloc (ok.ready.inv.allocated.grow grows)) stepSrc.first
      value
  have foundTy :
    AtomFound b.run b.scope mid rSrc.mid rSrc.val.1 { fst with mem := b.fst.mem } afterAtom part.1.1
      val rSrc.val.2.1 := by
    rw [← tyEq]
    exact found
  have slotsV : ∀ n, n < b.alloc.nextSlot → afterAtom.frame.slots n = b.fst.frame.slots n :=
    fun n lt => (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt grows.slots)).trans (now.2.slots n lt)
  obtain ⟨fst', charged, hOut⟩ :=
    copy_stored (ctx := b.run.flat) (alloc := rSrc.mid)
      (part_copy_ready ok pok now grows g₁ foundTy) copyOk
  obtain ⟨bs, enc, fresh⟩ := hOut.2.2
  have blen := Ty.encodeIn_length width _ part.1.1 val bs enc
  have hWorkLe : mid.work + charged ≤ after.work := by
    have hW1 := g₁.work
    have hW2 := hOut.1
    rw [← hAfter]
    omega
  have hLenOv : (Bytes.overlay bytes part.1.2 bs).length = b.ty.size width := by
    have hNowLen := now.1
    have hInside := pok.inside
    rw [Bytes.overlay_length (by omega), hNowLen]
  have hSeqReach : Reaches b.run.flat code fst { fst' with cost := fst'.cost + charged } := by
    rw [← hCode]
    exact (atomSrc_memFree stepSrc.first found.reach fst.mem).seq hOut.2.1
  exact
    ⟨⟨fst', charged, bs, hWorkLe, hSeqReach, enc, hLenOv, fun n lt =>
        (fresh.slots n (Nat.lt_of_lt_of_le lt (grows.trans g₁).slots)).trans (slotsV n lt),
        fresh.dataAddr.trans (foundTy.fresh.dataAddr.trans now.2.dataAddr),
        part_written_mem ok pok now slotsV enc fresh.mem,
        fresh.world.trans (foundTy.fresh.world.trans now.2.world),
        fresh.cost.trans (foundTy.fresh.cost.trans now.2.cost)⟩⟩

/-- Outcome of writing all parts of a `Building`. This is a mix of data and proof obligations. -/
private structure PartsWriteOut {width : Width} (b : Building width)
    (items : List ((Ty × Nat) × Atom)) (vs : List Val) (L : List UInt8)
    (fst : Flat.State width.bits) (mid after : Alloc) (codes : List Flat.Stmt) where
  /-- Flat state after writing all parts -/
  fst' : Flat.State width.bits
  /-- resulting byte buffer -/
  bytes : List UInt8
  /-- total loop iterations charged -/
  charged : Nat
  /-- work budget accounts for `charged` -/
  workLe : mid.work + charged ≤ after.work
  /-- lowered statements reach `fst'` with `charged` extra cost -/
  reach : Reaches b.run.flat (seqs codes) fst { fst' with cost := fst'.cost + charged }
  /-- `writeParts` produces `bytes` -/
  written :
    writeParts width (homeOf := homeIn b.run b.scope) ((items.map (·.1)).zip vs) L = some bytes
  /-- `Building.At` holds for `bytes` and `fst'` -/
  atAfter : b.At bytes fst'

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
        Nonempty (PartsWriteOut b items vs L fst mid after codes)
  | [], vs, L, fst, _, _, _, _, values, now, _, lowered => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at values
    simp only [List.mapM_nil, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨⟨fst, L, 0, Nat.le_refl _, Reaches.skip fst, by simp [writeParts], now⟩⟩
  | p :: items, vs, L, fst, mid, after, codes, oks, values, now, grows, lowered => by
    simp only [List.mapM_cons] at lowered
    obtain ⟨rHead, stepHead⟩ := BindStep.of_bind lowered
    obtain ⟨rTail, stepTail⟩ := BindStep.of_bind stepHead.next
    obtain ⟨hCodes, hAfter⟩ := M.pure_ok.1 stepTail.next
    cases hv : p.2.eval width b.st.cells with
    | none => simp [hv] at values
    | some v =>
      cases hvs : (items.map (·.2)).mapM (Atom.eval width b.st.cells) with
      | none => simp [hv, hvs] at values
      | some vs' =>
        simp [hv, hvs] at values
        subst values
        obtain ⟨hOut₁⟩ := part_written ok (oks p (by simp)) hv now grows stepHead.first
        have hGrowsPart : Grows (partWrite b.scope b.addr b.offset p) := by
          unfold partWrite
          grows
        have hPartGrows : Alloc.Grows mid rHead.mid := hGrowsPart _ _ _ stepHead.first
        obtain ⟨hOut₂⟩ :=
          parts_written ok items vs' (fun q hq => oks q (by simp [hq])) hvs hOut₁.atAfter
            (grows.trans hPartGrows) stepTail.first
        have hWork : mid.work + (hOut₂.charged + hOut₁.charged) ≤ after.work := by
          have h1 := hOut₁.workLe
          have h2 := hOut₂.workLe
          rw [← hAfter]
          omega
        refine
          ⟨⟨hOut₂.fst', hOut₂.bytes, hOut₂.charged + hOut₁.charged, hWork, ?_, ?_, hOut₂.atAfter⟩⟩
        · rw [← hCodes]
          simpa [Nat.add_assoc] using
            Reaches.seqs_cons hOut₁.reach (hOut₂.reach.addCost hOut₁.charged)
        · simp [writeParts, hOut₁.enc, hOut₂.written]

/-! ## Structures and arrays -/

/-- Mapping a partial function over a list preserves its length when it succeeds. -/
private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp at h
    simp [← h]
  | x :: xs, ys, h => by
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp [hx, hxs] at h
        subst h
        simp [mapM_length hxs]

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

/-- Outcome of the memory branch of `Before.built`. This is a mix of data and proof obligations. -/
private structure BuiltMemOut {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (v : Val) (a o : Nat) where
  /-- code executed after the initial `.tick 1` -/
  rest : Flat.Stmt
  /-- Flat state before adding loop cost -/
  fst' : Flat.State width.bits
  /-- encoded bytes of the built value -/
  bytes : List UInt8
  /-- loop iterations charged after the tick -/
  charged : Nat
  /-- overall lowered statement is `.seq (.tick 1) rest` -/
  codeEq : low.code = .seq (.tick 1) rest
  /-- charged iterations fit in `low.after.work` -/
  workLe : charged ≤ low.after.work
  /-- `rest` reaches `fst'` with `charged` extra cost -/
  reach :
    Reaches run.flat rest { fst with cost := fst.cost + 1 }
      { fst' with cost := fst'.cost + charged }
  /-- value encodes to `bytes` -/
  enc : Ty.encodeIn width (homeIn run low.scope) ty v = some bytes
  /-- `Building.At` holds for `bytes` and `fst'` -/
  atAfter :
    Building.At
      ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o, chk.ctx⟩
      bytes fst'

/-- A term that builds its value in memory finishes with it: with no destination its code is
the tick, and at a destination in memory its code after the tick leaves the value's encoding over
the destination's bytes and changes nothing else but temporaries. -/
private theorem Before.built {low : Lowered} {chk : Checked} {e : Exp}
    (before : Before run low chk e st fst) :
    chk.ty = some ty →
      (ty = .unit → v = .unit) →
      ((∀ a o, low.dest ≠ .mem a o) → low.dest = .none ∧ low.code = .tick 1) →
      (∀ a o,
        low.dest = .mem a o →
          Building.Ok
            ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o,
              chk.ctx⟩ →
          Nonempty (BuiltMemOut run low chk st fst ty v a o)) →
      ∃ fuel,
        Finish run low.scope low.before chk.ty low.dest fst ⟨.normal v, st.tick⟩
          (Flat.exec run.flat fuel low.code fst) := by
  intro chkTy unit other mem
  have start := before.start chkTy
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
      obtain ⟨hMem⟩ := mem a o hd ⟨ready, before.agrees⟩
      have hCodeReach :
        Reaches run.flat low.code fst { hMem.fst' with cost := hMem.fst'.cost + hMem.charged } := by
        rw [hMem.codeEq]
        exact (Reaches.tick fst 1).seq hMem.reach
      refine ⟨hMem.fst', hMem.charged, hMem.workLe, hCodeReach, hMem.bytes, hMem.enc, ?_⟩
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
      · have hNil : hMem.bytes = [] := List.eq_nil_of_length_eq_zero (hMem.atAfter.1.trans zero)
        have hFresh := hMem.atAfter.2
        rw [hNil, writeBytes_nil] at hFresh ⊢
        exact hFresh
      · rw [effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl]
        exact hMem.atAfter.2
    · obtain ⟨hd, hCode⟩ := other fun a o h => isMem ⟨a, o, h⟩
      rw [hd, hCode]
      exact
        ⟨{ fst with cost := fst.cost + 1 }, 0, Nat.zero_le _, Reaches.tick fst 1,
          OnlyFresh.refl _ _⟩
  obtain ⟨fst', charged, hStep⟩ := hStored
  obtain ⟨fuel, ran⟩ := hStep.2.1
  have finish :=
    (stored_finish ready hStep.2.2 unit).charge (d := charged)
      (by
        simpa [hStep.2.2.cost, State.tick] using
          charge_le before.inv.cost (Nat.le_trans hStep.1 before.workFits))
  refine ⟨fuel, ?_⟩
  rw [ran, chkTy]
  exact finish.restart rfl rfl

/-- Zero-filling the destination bytes reaches `Building.At` of zeros, shared by `mk_sim` and
`ctor_sim`. -/
private theorem zero_built {width : Width} {b : Building width} (ok : b.Ok) {zero : Flat.Stmt}
    {a₃ : Alloc}
    (zeroOk : zeroBytes width.bytes (b.ty.size width) b.addr b.offset b.alloc = .ok (zero, a₃)) :
    ∃ fst₂ c₂,
      (c₂ ≤ a₃.work ∧ Reaches b.run.flat zero b.fst { fst₂ with cost := fst₂.cost + c₂ }) ∧
        b.At (Layout.zeros (b.ty.size width)) fst₂ := by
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
    ⟨fst₂, c₂, ⟨hWork, hZero.reaches⟩, by
      simpa [Layout.zeros, Building.At, Building.base] using hZero.fresh⟩

/-- Proof that `lowerMk` decomposed into parts, zero-fill, and writes whose overlay yields
`Ty.encodeIn`. This is a mix of data and proof obligations. -/
private structure MkPartsPlan {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (ty : Ty) (args : List Atom) (vs : List Val) (a o : Nat) where
  /-- `(type, offset)` list for each part -/
  parts : List (Ty × Nat)
  /-- zero-fill statement -/
  zero : Flat.Stmt
  /-- per-part copy statements -/
  writes : List Flat.Stmt
  /-- allocator state after zero-fill -/
  a₃ : Alloc
  /-- one part entry per argument -/
  lenEq : parts.length = args.length
  /-- every part satisfies `PartOk` -/
  oks : ∀ p ∈ parts.zip args, PartOk chk.ctx width ty p
  /-- destination zero-fill lowered to `zero` -/
  zeroOk : zeroBytes width.bytes (ty.size width) a o low.before = .ok (zero, a₃)
  /-- per-part writes lowered to `writes` -/
  writesOk : (parts.zip args).mapM (partWrite low.scope a o) a₃ = .ok (writes, low.after)
  /-- full lowered code -/
  codeEq : low.code = seqs ([.tick 1, zero] ++ writes)
  /-- overlaying all parts over zeros yields the aggregate encoding -/
  encodes :
    ∀ L',
      writeParts width (homeIn run low.scope) (parts.zip vs) (Layout.zeros (ty.size width)) =
          some L' →
        Ty.encodeIn width (homeIn run low.scope) ty (.agg vs) = some L'

/-- Verifies the `MkPartsPlan` obligations for a structure construction. -/
private theorem mk_parts_struct {low : Lowered} {chk : Checked} {fields : TyList} {linear : Bool} :
    ∀ {args : List Atom} {vs : List Val} {a o : Nat} {zero : Flat.Stmt} {writes : List Flat.Stmt}
      {a₃ : Alloc},
      low.scope.width = width →
        vs.length = args.length →
        Lower.Ty.holdsRef (.struct fields linear) = false →
        Check.checkArgs chk.ctx fields.toList args = .ok () →
        zeroBytes width.bytes ((Ty.struct fields linear).size width) a o low.before =
          .ok (zero, a₃) →
        ((fields.toList.zip (fields.fieldOffsets low.scope.width)).zip args).mapM
            (partWrite low.scope a o) a₃ =
          .ok (writes, low.after) →
        low.code = seqs ([.tick 1, zero] ++ writes) →
        Nonempty (MkPartsPlan run low chk (.struct fields linear) args vs a o) := by
  intro args vs a o zero writes a₃ scopeWidth vsLen noRef checked zeroOk writesOk codeEq
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  refine
    ⟨⟨_, zero, writes, a₃, by
        simpa [TyList.fieldOffsets, fieldOffsets_length, scopeWidth] using tysLen, fun p hp => ?_,
        zeroOk, writesOk, codeEq, fun L' write => ?_⟩⟩
  · have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
    have hp₁ := (List.of_mem_zip hp).1
    simp only [TyList.fieldOffsets, scopeWidth] at hp₁
    rw [← List.zip_map_left,
      List.map_fst_zip (by simp [TyList.fieldOffsets, fieldOffsets_length, scopeWidth])] at typedP
    exact
      ⟨tysOk _ typedP,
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
    simp [Ty.encodeIn, enc, Bytes.overlay, Layout.zeros, List.drop_replicate, Ty.size, Ty.shape]

/-- Verifies the `MkPartsPlan` obligations for an array construction. -/
private theorem mk_parts_arr {low : Lowered} {chk : Checked} {elem : Ty} {n : Nat} :
    ∀ {args : List Atom} {vs : List Val} {a o : Nat} {zero : Flat.Stmt} {writes : List Flat.Stmt}
      {a₃ : Alloc},
      low.scope.width = width →
        vs.length = args.length →
        Lower.Ty.holdsRef (.arr elem n) = false →
        Check.checkArgs chk.ctx (List.replicate n elem) args = .ok () →
        zeroBytes width.bytes ((Ty.arr elem n).size width) a o low.before = .ok (zero, a₃) →
        (((List.range n).map (fun i => (elem, i * elem.size low.scope.width))).zip args).mapM
            (partWrite low.scope a o) a₃ =
          .ok (writes, low.after) →
        low.code = seqs ([.tick 1, zero] ++ writes) →
        Nonempty (MkPartsPlan run low chk (.arr elem n) args vs a o) := by
  intro args vs a o zero writes a₃ scopeWidth vsLen noRef checked zeroOk writesOk codeEq
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  refine
    ⟨⟨_, zero, writes, a₃, by simpa [List.length_replicate] using tysLen, fun p hp => ?_, zeroOk,
        writesOk, codeEq, fun L' write => ?_⟩⟩
  · have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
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
    exact
      ⟨tysOk _ typedP, by simpa [Lower.Ty.holdsRef] using noRef, by
        simpa [scopeWidth, Ty.size, Ty.shape, Nat.add_mul] using hMul⟩
  · simp only [scopeWidth] at write
    have nLen : vs.length = n := by
      simp at tysLen
      omega
    have hLenOk :
      0 + vs.length * elem.size width ≤ (Layout.zeros ((Ty.arr elem n).size width)).length := by
      simp only [Layout.zeros, List.length_replicate, Ty.size, Ty.shape, nLen]
      omega
    obtain ⟨chunks, hch, rfl⟩ :=
      writeParts_elems (width := width) (elem := elem) vs 0
        (Layout.zeros ((Ty.arr elem n).size width)) L' hLenOk
        (fun i h _ _ => by simp [Layout.zeros]) (by simpa [nLen] using write)
    have flen := mapM_flatten_length (Ty.encodeIn_length width _ elem) vs chunks hch
    simp [Ty.encodeIn, nLen, hch, Bytes.overlay, Layout.zeros, List.drop_replicate, flen, Ty.size,
      Ty.shape]

/-- Extracts `MkPartsPlan` for a structure or array construction lowered to memory. -/
private theorem mk_parts_plan {low : Lowered} {chk : Checked} {ty : Ty} {args : List Atom} :
    ∀ {vs : List Val} {a o : Nat},
      low.scope.width = width →
        Check.typeOf chk.ctx (.mk ty args) = .ok chk.ty →
        vs.length = args.length →
        lowerMk low.scope ty args (.mem a o) low.before = .ok (low.code, low.after) →
        Nonempty (MkPartsPlan run low chk ty args vs a o) := by
  intro vs a o scopeWidth typed vsLen lowered
  have hRaw := typed_mk typed
  have hNoRef := hRaw.2.1
  obtain ⟨tys, hChecked, hShape⟩ := hRaw.2.2
  rcases hShape with ⟨fields, linear, hTy, hTys⟩ | ⟨elem, n, hTy, hTys⟩
  all_goals
    subst hTy
    subst hTys
    simp only [lowerMk, memDest] at lowered
    obtain ⟨_, s1⟩ := BindStep.of_bind lowered
    obtain ⟨hV1, hM1⟩ := M.pure_ok.1 s1.first
    have hN1 := s1.next
    rw [← hV1, ← hM1] at hN1
    obtain ⟨rParts, s2⟩ := BindStep.of_bind hN1
    have hRest := s2.next
    split at hRest
    · simp [M.bind_ok] at hRest
    obtain ⟨rZero, sZero⟩ := BindStep.of_bind hRest
    obtain ⟨rWr, sWr⟩ := BindStep.of_bind sZero.next
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sWr.next
    have hPartsEq : rParts.val = _ := (M.pure_ok.1 s2.first).1.symm
    have hA1 : rParts.mid = low.before := (M.pure_ok.1 s2.first).2.symm
    have zeroOk := sZero.first
    rw [hA1, scopeWidth] at zeroOk
    have writesOk := sWr.first
    rw [hAfter, hPartsEq] at writesOk
  · exact mk_parts_struct scopeWidth vsLen hNoRef hChecked zeroOk writesOk hCode.symm
  · exact mk_parts_arr scopeWidth vsLen hNoRef hChecked zeroOk writesOk hCode.symm

/-- A structure or an array built from atoms is encoded at the destination: its code writes
zeros over the value's bytes, then each part's encoding at its offset. -/
public theorem mk_sim (width : Width) (ty : Ty) (args : List Atom) :
    ExpSim width (.mk ty args) := by
  intro run low chk st fst out before eval
  have hTyped := typed_mk before.typed
  obtain ⟨vs, values, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  rw [before.inv.runOk.coreWidth] at values
  have lowered := before.lowered
  simp only [lowerExp_mk, lowerMk] at lowered
  have hUnit : ty = .unit → Val.agg vs = .unit := by
    obtain ⟨_, _, hShape⟩ := hTyped.2.2
    rcases hShape with ⟨_, _, hTy, _⟩ | ⟨_, _, hTy, _⟩ <;> simp [hTy]
  refine before.built hTyped.1 hUnit (fun notMem => notMem_tick notMem lowered) fun a o hd ok => ?_
  have hLoweredMem := before.lowered
  simp only [lowerExp_mk, hd] at hLoweredMem
  obtain ⟨plan⟩ :=
    mk_parts_plan (run := run) before.inv.scopeWidth before.typed (mapM_length values) hLoweredMem
  obtain ⟨fst₂, c₂, hZero⟩ := zero_built ok plan.zeroOk
  obtain ⟨hZeroWR, hAtZero⟩ := hZero
  have hPartsLen := plan.lenEq
  have hMapSnd : ((plan.parts.zip args).map (·.2)).mapM (Atom.eval width st.cells) = some vs := by
    rw [List.map_snd_zip (by omega)]
    exact values
  obtain ⟨hParts⟩ :=
    parts_written ok (plan.parts.zip args) vs plan.oks hMapSnd hAtZero
      (grows_zeroBytes width.bytes (ty.size width) a o _ _ _ plan.zeroOk) plan.writesOk
  have hWrite := hParts.written
  rw [List.map_fst_zip (by omega)] at hWrite
  have hWork : hParts.charged + c₂ ≤ low.after.work := by
    have h1 := hZeroWR.1
    have h2 := hParts.workLe
    dsimp only at h1 h2
    omega
  have hCodeEq : low.code = .seq (.tick 1) (seqs (plan.zero :: plan.writes)) := by
    rw [plan.codeEq]
    rfl
  refine
    ⟨⟨seqs (plan.zero :: plan.writes), hParts.fst', hParts.bytes, hParts.charged + c₂, hCodeEq,
        hWork, ?_, plan.encodes hParts.bytes hWrite, hParts.atAfter⟩⟩
  simpa [Nat.add_assoc] using Reaches.seqs_cons hZeroWR.2 (hParts.reach.addCost c₂)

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

/-- The payload of constructor `tag` is encoded as the payload type of that constructor. -/
public theorem encodeAtIn_eq {homeOf : Path → Option PathHome} :
    ∀ (payloads : TyList) (tag : Nat) (v : Val),
      TyList.encodeAtIn width homeOf payloads tag v =
        (payloads.get? tag).bind fun pty => Ty.encodeIn width homeOf pty v
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => rfl
  | .cons _ ts, k + 1, v => encodeAtIn_eq ts k v

/-- An enum's tag precedes its payload offset, and each constructor's payload fits inside the enum. -/
private theorem enum_payload_inside (width : Width) {payloads : TyList} {linear : Bool} {tag : Nat}
    {pty : Ty} (hpty : payloads.get? tag = some pty) :
    width.bytes ≤ Layout.payloadOffset width (payloads.shapes width) ∧
      Layout.payloadOffset width (payloads.shapes width) + pty.size width ≤
        (Ty.enum payloads linear).size width :=
  ⟨Layout.roundUp_ge _ _ (Layout.maxAlign_pos _),
    Nat.le_trans (Nat.add_le_add_left (maxSize_ge width payloads tag pty hpty) _)
      (Layout.roundUp_ge _ _
        (Nat.lt_of_lt_of_le (_root_.Millipede.Core.Width.bytes_pos width) (Nat.le_max_left _ _)))⟩

/-- Lowered pieces unpacked from `lowerCtor` for a memory destination. This is data. -/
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

/-- Proof that `lowerCtor` decomposed into `d`. Proof-only evidence. -/
private structure CtorLowerSplit (width : Width) (low : Lowered) (payloads : TyList) (linear : Bool)
    (tag : Nat) (payload : Atom) (pty : Ty) (addr off : Nat) (d : CtorLowerData) : Prop where
  /-- tag fits in machine word -/
  tagFits : tag < 2 ^ width.bits
  /-- zero-fill lowered to `d.zero` -/
  zeroOk :
    zeroBytes width.bytes ((Ty.enum payloads linear).size width) addr off low.before =
      .ok (d.zero, d.a₃)
  /-- tag access width equals `width.bytes` -/
  tagBytes : d.tagW.bytes = width.bytes
  /-- payload atom lowered -/
  srcOk : atomSrc low.scope payload d.a₃ = .ok ((d.srcCode, d.src, d.aty), d.a₅)
  /-- payload copy lowered -/
  copyOk :
    copy low.scope.width pty d.src
        (.mem addr (off + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)))
        d.a₅ =
      .ok (d.write, low.after)
  /-- overall lowered statement -/
  codeEq :
    low.code = seqs [.tick 1, d.zero, .store d.tagW (.slot addr) off (.imm tag), d.srcCode, d.write]

/-- Unpacks `lowerCtor` on a memory destination into `CtorLowerSplit`. -/
private theorem ctor_lower_split {low : Lowered} {payloads : TyList} {linear : Bool} :
    ∀ {tag addr off : Nat} {payload : Atom} {pty : Ty},
      low.scope.width = width →
        payloads.get? tag = some pty →
        lowerCtor low.scope (.enum payloads linear) tag payload (.mem addr off) low.before =
          .ok (low.code, low.after) →
        ∃ d, CtorLowerSplit width low payloads linear tag payload pty addr off d := by
  intro tag addr off payload pty scopeWidth hpty lowered
  simp only [lowerCtor, memDest] at lowered
  obtain ⟨_, s1⟩ := BindStep.of_bind lowered
  obtain ⟨hV1, hM1⟩ := M.pure_ok.1 s1.first
  have hN1 := s1.next
  rw [← hV1, ← hM1] at hN1
  obtain ⟨_, s2⟩ := BindStep.of_bind hN1
  obtain ⟨hV2, hM2⟩ := M.pure_ok.1 s2.first
  have hN2 := s2.next
  rw [← hV2, ← hM2, hpty] at hN2
  obtain ⟨_, s3⟩ := BindStep.of_bind hN2
  obtain ⟨hV3, hM3⟩ := M.pure_ok.1 s3.first
  have hRest := s3.next
  rw [← hV3, ← hM3] at hRest
  split at hRest
  · simp [M.bind_ok] at hRest
  next tagFits =>
    obtain ⟨rZero, sZero⟩ := BindStep.of_bind hRest
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind sZero.next
    obtain ⟨rSrc, sSrc⟩ := BindStep.of_bind sTag.next
    obtain ⟨rWr, sWr⟩ := BindStep.of_bind sSrc.next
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
    have tagLtBits : tag < 2 ^ width.bits := by
      rcases width.valid with hw | hw <;> simp [hw] at tagFits ⊢ <;> omega
    exact
      ⟨⟨rZero.val, rZero.mid, rTag.val, rSrc.val.1, rSrc.val.2.1, rSrc.val.2.2, rSrc.mid, rWr.val⟩,
        tagLtBits, zeroOk, tagBytes', srcOk, copyOk, hCode.symm⟩

/-- Zero-filling the enum destination and storing its tag word reaches `Building.At` with the tag
overlaid at offset 0. -/
private theorem ctor_write_tag {low : Lowered} {chk : Checked} {payloads : TyList} {linear : Bool} :
    ∀ {tag addr off : Nat} {payload : Atom} {pty : Ty} {d : CtorLowerData},
      let b : Building width :=
        ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 },
          .enum payloads linear, addr, off, chk.ctx⟩
      b.Ok →
        payloads.get? tag = some pty →
        CtorLowerSplit width low payloads linear tag payload pty addr off d →
        ∃ fst₃ c₂,
          (c₂ ≤ d.a₃.work ∧
              Reaches run.flat (seqs [d.zero, .store d.tagW (.slot addr) off (.imm tag)])
                { fst with cost := fst.cost + 1 } { fst₃ with cost := fst₃.cost + c₂ }) ∧
            b.At
              (Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
                (Memory.natBytes tag width.bytes))
              fst₃ := by
  intro tag addr off payload pty d b ok hpty split
  obtain ⟨payAfter, payInside⟩ := enum_payload_inside width (linear := linear) hpty
  have pos : 0 < (Ty.enum payloads linear).size width := by
    have := _root_.Millipede.Core.Width.bytes_pos width
    omega
  obtain ⟨fits, writable⟩ := DestOk.room ok.ready pos
  dsimp only [b] at fits writable
  have aBelow := ok.ready.dest.reads addr (by simp [b, destReads])
  obtain ⟨fst₂, c₂, hZero⟩ := zero_built ok split.zeroOk
  obtain ⟨hZeroWR, hAtZero⟩ := hZero
  have fresh₂ := hAtZero.2
  have tagLtBits := split.tagFits
  have hFitsAddr : (fst.frame.slots addr).toNat + off < 2 ^ width.bits := by
    rcases width.valid with hw | hw <;> simp [hw] at fits ⊢ <;> omega
  have hStoreWritable :
    fst₂.mem.writable ((fst.frame.slots addr).toNat + off) d.tagW.bytes = true := by
    rw [fresh₂.mem, writable_writeBytes, split.tagBytes]
    exact writable_within (start := 0) (len := width.bytes) writable (by omega)
  have store :=
    Reaches.store (ctx := run.flat) (st := fst₂) (width := d.tagW) (base := .slot addr) (offset :=
      off) (src := .imm tag)
      (effectiveAddr_ofNat (base := (fst.frame.slots addr).toNat) hFitsAddr
        (by
          have hSlot := fresh₂.slots addr aBelow
          dsimp only [b] at hSlot
          simp [Flat.Operand.eval, hSlot]))
      hStoreWritable
  have hTagLen :
    0 + (Memory.natBytes tag width.bytes).length ≤
      (Layout.zeros ((Ty.enum payloads linear).size width)).length := by
    simp [Layout.zeros]
    omega
  have hLenOv :
    (Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
          (Memory.natBytes tag width.bytes)).length =
      (Ty.enum payloads linear).size width := by
    rw [Bytes.overlay_length hTagLen]
    simp [Layout.zeros]
  have hMemTag :
    fst₂.mem.writeNat ((fst.frame.slots addr).toNat + off) d.tagW.bytes
        ((Flat.Operand.imm tag).eval fst₂.frame).toNat =
      fst.mem.writeBytes b.base
        (Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
          (Memory.natBytes tag width.bytes)) := by
    simpa [b, Building.base, Memory.writeNat, split.tagBytes, Operand.eval_imm, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt tagLtBits, fresh₂.mem] using
      Bytes.writeBytes_overlay fst.mem ((fst.frame.slots addr).toNat + off) 0
        (Layout.zeros ((Ty.enum payloads linear).size width)) (Memory.natBytes tag width.bytes)
        hTagLen
  exact
    ⟨_, c₂, ⟨hZeroWR.1, Reaches.seqs_cons (ss := [_]) hZeroWR.2 (store.addCost c₂)⟩, hLenOv,
      fresh₂.slots, fresh₂.dataAddr, hMemTag, fresh₂.world, fresh₂.cost⟩

/-- Shows that overlaying the enum tag and payload bytes over zeros equals `Ty.encodeIn`. -/
private theorem ctor_enum_encode {low : Lowered} {payloads : TyList} {linear : Bool} {tag : Nat} :
    ∀ {pty : Ty} {val : Val} {bytes : List UInt8},
      low.scope.width = width →
        tag < 2 ^ width.bits →
        payloads.get? tag = some pty →
        Ty.encodeIn width (homeIn run low.scope) pty val = some bytes →
        Ty.encodeIn width (homeIn run low.scope) (.enum payloads linear) (.enum tag val) =
          some
            (Bytes.overlay
              (Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
                (Memory.natBytes tag width.bytes))
              (Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)) bytes) := by
  intro pty val bytes scopeWidth tagFits getTag hEncPay
  obtain ⟨payAfter, payInside⟩ := enum_payload_inside width (linear := linear) getTag
  have blen := Ty.encodeIn_length width _ pty val bytes hEncPay
  have hOvBound :
    0 + 0 + (Memory.natBytes tag width.bytes).length +
        (Layout.payloadOffset width (payloads.shapes width) - width.bytes) +
        bytes.length ≤
      (Layout.zeros ((Ty.enum payloads linear).size width)).length := by
    simp [Layout.zeros]
    omega
  have ov :=
    Bytes.overlay_overlay (L := Layout.zeros ((Ty.enum payloads linear).size width)) (off := 0)
      (gap := 0) (b := Memory.natBytes tag width.bytes) (c := bytes) (gap' :=
      Layout.payloadOffset width (payloads.shapes width) - width.bytes) hOvBound
      (fun i h _ _ => by simp [Layout.zeros])
  simp only [Nat.zero_add, Memory.natBytes_length,
    show
        width.bytes + (Layout.payloadOffset width (payloads.shapes width) - width.bytes) =
          Layout.payloadOffset width (payloads.shapes width)
        by omega] at ov
  rw [scopeWidth, ov]
  simp [Ty.encodeIn, tagFits, encodeAtIn_eq, getTag, hEncPay, Layout.enumBytes, Ty.size, Ty.shape,
    Bytes.overlay, Layout.zeros, List.drop_replicate, Nat.sub_sub,
    show
        width.bytes +
            (Layout.payloadOffset width (payloads.shapes width) - width.bytes + bytes.length) =
          Layout.payloadOffset width (payloads.shapes width) + bytes.length
        by omega]

/-- An enum value built from a constructor and a payload atom is encoded at the destination: its
code writes zeros over the value's bytes, then the tag, then the payload's encoding at the
payload's offset. -/
public theorem ctor_sim (width : Width) (ty : Ty) (tag : Nat) (payload : Atom) :
    ExpSim width (.ctor ty tag payload) := by
  intro run low chk st fst out before eval
  have hTyped := typed_ctor before.typed
  obtain ⟨payloads, linear, hPay⟩ := hTyped.2.2
  obtain ⟨pty, hTyEq, hRest⟩ := hPay
  subst hTyEq
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have lowered := before.lowered
  simp only [lowerExp_ctor, lowerCtor] at lowered
  refine
    before.built hTyped.1 (by simp) (fun notMem => notMem_tick notMem lowered) fun a o hd ok => ?_
  have hLoweredMem := before.lowered
  simp only [lowerExp_ctor, hd] at hLoweredMem
  obtain ⟨d, hSplit⟩ := ctor_lower_split before.inv.scopeWidth hRest.1 hLoweredMem
  obtain ⟨fst₃, c₂, hTag⟩ := ctor_write_tag ok hRest.1 hSplit
  obtain ⟨hTagWR, hAtTag⟩ := hTag
  have hPayInsideS :
    Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width) + pty.size width ≤
      (Ty.enum payloads linear).size width := by
    rw [before.inv.scopeWidth]
    exact (enum_payload_inside width (linear := linear) hRest.1).2
  obtain ⟨hPart⟩ :=
    part_written (part :=
      ((pty, Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)), payload)) ok
      ⟨hRest.2,
        Borrow.NoAlias.holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hTyped.2.1) hRest.1,
        hPayInsideS⟩
      value hAtTag
      (grows_zeroBytes width.bytes ((Ty.enum payloads linear).size width) a o _ _ _ hSplit.zeroOk)
      (by
        simp only [partWrite, M.bind_ok, M.pure_ok]
        exact ⟨_, _, hSplit.srcOk, _, _, hSplit.copyOk, rfl, rfl⟩)
  have hWork : hPart.charged + c₂ ≤ low.after.work := by
    have h1 := hTagWR.1
    have h2 := hPart.workLe
    dsimp only at h1 h2
    omega
  have hCodeEq :
    low.code =
      .seq (.tick 1) (seqs [d.zero, .store d.tagW (.slot a) o (.imm tag), d.srcCode, d.write]) := by
    rw [hSplit.codeEq]
    rfl
  refine
    ⟨⟨seqs [d.zero, .store d.tagW (.slot a) o (.imm tag), d.srcCode, d.write], hPart.fst', _,
        hPart.charged + c₂, hCodeEq, hWork, ?_,
        ctor_enum_encode before.inv.scopeWidth hSplit.tagFits hRest.1 hPart.enc, hPart.atAfter⟩⟩
  have hPartSeq :
    Reaches run.flat (seqs [d.srcCode, d.write]) { fst₃ with cost := fst₃.cost + c₂ }
      { hPart.fst' with cost := hPart.fst'.cost + (hPart.charged + c₂) } := by
    simpa [seqs, Nat.add_assoc] using hPart.reach.addCost c₂
  simpa [seqs] using Reaches.seqs_append hTagWR.2 hPartSeq

end Millipede.Lower.Sim
