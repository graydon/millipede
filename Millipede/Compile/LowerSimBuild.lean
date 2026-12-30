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

section

variable {w : Nat} {ctx : Flat.Ctx w} {st st' : Flat.State w} {scope : Scope} {atom : Atom}
  {alloc mid : Alloc} {code : Flat.Stmt} {src : Src} {ty : Ty}

/-- The code that finds an atom is `skip` or takes a frame address, so it runs the same way over
any memory. -/
private theorem atomSrc_memFree (h : atomSrc scope atom alloc = .ok ((code, src, ty), mid))
    (reach : Reaches ctx code st st') (mem : Memory) :
    Reaches ctx code { st with mem } { st' with mem } := by
  have skip : code = .skip → Reaches ctx code { st with mem } { st' with mem } := fun hC => by
    rw [hC] at reach ⊢
    rw [reach.skip_inv]
    exact Reaches.skip _
  cases atom with
  | unit => exact skip (congrArg Prod.fst (M.pure_ok.1 h).1).symm
  | lit _ _ =>
    simp only [atomSrc] at h
    split at h <;> exact skip (congrArg Prod.fst (M.pure_ok.1 h).1).symm
  | var idx =>
    simp only [atomSrc, varSrc] at h
    cases hv : scope.vars[idx]? with
    | none => simp [hv] at h
    | some var =>
      simp only [hv] at h
      cases home : var.home <;> simp only [home] at h
      · exact skip (congrArg Prod.fst (M.pure_ok.1 h).1).symm
      · cases hty : var.ty <;> simp only [hty] at h <;>
          exact skip (congrArg Prod.fst (M.pure_ok.1 h).1).symm
      · obtain ⟨rF, stepF⟩ := BindStep.of_bind h
        have hCode : .frameAddr rF.val _ = code := congrArg Prod.fst (M.pure_ok.1 stepF.next).1
        rw [← hCode] at reach ⊢
        obtain ⟨_ | fuel, e⟩ := reach
        · simp [Flat.exec] at e
        · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e
          rw [← e]
          exact Reaches.frameAddr _ rF.val _

end

/-! ## Writing the parts -/

/-- A value being built in memory: the run and the scope, the allocation state and the states
before its code, its type, the slot and offset of the destination's address, and the checker's
context. This is data. -/
private structure Building (width : Width) where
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
private def Building.base {width : Width} (b : Building width) : Nat :=
  (b.fst.frame.slots b.addr).toNat + b.offset

/-- What building a value needs: the destination may receive it, and the checker's context
describes the scope. This is proof-only evidence. -/
private structure Building.Ok {width : Width} (b : Building width) : Prop where
  /-- the destination may receive the value -/
  ready : StoreReady b.run b.scope b.alloc b.st b.fst b.ty (.mem b.addr b.offset)
  /-- the checker's context describes the scope -/
  agrees : Agrees b.scope b.ctx

/-- The state `fst` holds the bytes `L` over the value's bytes and otherwise differs from the
state before only in temporaries. -/
private def Building.At {width : Width} (b : Building width) (L : List UInt8)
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

/-- Outcome of executing `code` from `fst` during a `Building`: lands in `fst'` holding `bytes`
at the destination with `charged` loop iterations bounded by `afterWork - midWork`. This is a mix
of data and proof obligations. -/
private structure BuildRun {width : Width} (b : Building width) (code : Flat.Stmt)
    (fst : Flat.State width.bits) (midWork afterWork : Nat) (bytes : List UInt8) where
  /-- Flat state after executing `code` -/
  fst' : Flat.State width.bits
  /-- loop iterations charged by `code` -/
  charged : Nat
  /-- loop charge fits in the work budget -/
  workLe : midWork + charged ≤ afterWork
  /-- `code` reaches `fst'` with `charged` extra cost -/
  reach : Reaches b.run.flat code fst { fst' with cost := fst'.cost + charged }
  /-- destination bytes hold `bytes` -/
  atBytes : b.At bytes fst'

/-- Prepends one `BuildRun` step before a `seqs` list of statements. -/
private def BuildRun.seqs_cons {b : Building width} {c : Flat.Stmt} {cs : List Flat.Stmt}
    {fst : Flat.State width.bits} {w₀ w₁ w₂ : Nat} {bs₁ bs₂ : List UInt8}
    (r₁ : BuildRun b c fst w₀ w₁ bs₁) (r₂ : BuildRun b (seqs cs) r₁.fst' w₁ w₂ bs₂) :
    BuildRun b (seqs (c :: cs)) fst w₀ w₂ bs₂
    where
  fst' := r₂.fst'
  charged := r₂.charged + r₁.charged
  workLe := by
    rw [Nat.add_comm r₂.charged, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right r₁.workLe _) r₂.workLe
  reach := by simpa [Nat.add_assoc] using Reaches.seqs_cons r₁.reach (r₂.reach.addCost r₁.charged)
  atBytes := r₂.atBytes

/-- Composes two `BuildRun` stages whose statements are lists combined by `seqs`. -/
private def BuildRun.seqs_append {b : Building width} {xs ys : List Flat.Stmt}
    {fst : Flat.State width.bits} {w₀ w₁ w₂ : Nat} {bs₁ bs₂ : List UInt8}
    (r₁ : BuildRun b (seqs xs) fst w₀ w₁ bs₁) (r₂ : BuildRun b (seqs ys) r₁.fst' w₁ w₂ bs₂) :
    BuildRun b (seqs (xs ++ ys)) fst w₀ w₂ bs₂
    where
  fst' := r₂.fst'
  charged := r₂.charged + r₁.charged
  workLe := by
    rw [Nat.add_comm r₂.charged, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right r₁.workLe _) r₂.workLe
  reach := by simpa [Nat.add_assoc] using Reaches.seqs_append r₁.reach (r₂.reach.addCost r₁.charged)
  atBytes := r₂.atBytes

/-- Evidence for `part_written`. Proof-only evidence. -/
private structure PartWriteReq {width : Width} (b : Building width) (part : (Ty × Nat) × Atom)
    (val : Val) (L : List UInt8) (fst : Flat.State width.bits) (mid after : Alloc)
    (code : Flat.Stmt) : Prop where
  /-- building destination is ready -/
  ok : b.Ok
  /-- part is well-typed, reference-free, and inside the value -/
  pok : PartOk b.ctx width b.ty part
  /-- atom evaluates to `val` -/
  value : part.2.eval width b.st.cells = some val
  /-- current state matches `L` -/
  now : b.At L fst
  /-- allocator grew from `b.alloc` to `mid` -/
  grows : Alloc.Grows b.alloc mid
  /-- `partWrite` lowered this part -/
  lowered : partWrite b.scope b.addr b.offset part mid = .ok (code, after)

section

variable {b : Building width} {part : (Ty × Nat) × Atom} {val : Val} {L : List UInt8}
  {fst afterAtom fst' : Flat.State width.bits} {mid m₁ after : Alloc} {code srcCode : Flat.Stmt}
  {src : Src} {bytes : List UInt8}

/-- Transfers a found atom source from the initial memory to the partially written building
memory. -/
private theorem part_holds_over_mem (req : PartWriteReq b part val L fst mid after code)
    (found :
      AtomFound b.run b.scope mid m₁ srcCode { fst with mem := b.fst.mem } afterAtom part.1.1 val
        src)
    (apart :
      ∀ t o',
        src = .mem t o' →
          0 < part.1.1.size width →
          (afterAtom.frame.slots t).toNat + o' + part.1.1.size width ≤ b.base ∨
            b.base + b.ty.size width ≤ (afterAtom.frame.slots t).toNat + o') :
    SrcAt (homeIn b.run b.scope) { afterAtom with mem := fst.mem } part.1.1 val src := by
  cases hSrc : src with
  | mem t o' =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    obtain ⟨bs, hMem⟩ := MemSrcInfo.of_srcAt hHolds
    refine ⟨bs, hMem.enc, hMem.fits, ?_, ?_⟩
    · rw [req.now.2.mem, readable_writeBytes, ← found.fresh.mem]
      exact hMem.readable
    · rcases Nat.eq_zero_or_pos bs.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]
        simp [Memory.readBytes]
      · have blen := Ty.encodeIn_length width _ part.1.1 val bs hMem.enc
        have hApart := apart t o' hSrc (by omega)
        have hDisj :
          Span.disjoint ⟨(afterAtom.frame.slots t).toNat + o', bs.length, true⟩
              ⟨b.base, L.length, true⟩ =
            true := by
          simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, blen, req.now.1]
          omega
        show fst.mem.readBytes _ _ = _
        rw [req.now.2.mem, Memory.readBytes_writeBytes_disjoint hDisj, ← found.fresh.mem, hMem.read]
  | none
  | word _
  | pair _
  | wide _ _ =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    exact hHolds

/-- Shows a memory-backed part source is byte-disjoint from the destination being built. -/
private theorem part_apart (req : PartWriteReq b part val L fst mid after code)
    (foundTy :
      AtomFound b.run b.scope mid m₁ srcCode { fst with mem := b.fst.mem } afterAtom part.1.1 val
        src) :
    ∀ t o',
      src = .mem t o' →
        0 < part.1.1.size width →
        (afterAtom.frame.slots t).toNat + o' + part.1.1.size width ≤ b.base ∨
          b.base + b.ty.size width ≤ (afterAtom.frame.slots t).toNat + o' :=
  fun t o' hs pos => by
  obtain ⟨j, c', hBaseEx⟩ := foundTy.memCell t o' hs
  obtain ⟨base, hLookup, hRest⟩ := hBaseEx
  have hTyEq := hRest.1
  have hPlaceEq := hRest.2.1
  rw [hRest.2.2 pos]
  have hInside := req.pok.inside
  have hCpos : 0 < c'.ty.size width := by
    rw [hTyEq]
    exact pos
  simpa [Building.base, hTyEq] using
    StoreReady.apart req.ok.ready (by omega) ⟨List.mem_of_getElem? hLookup, hPlaceEq, hCpos⟩

/-- Builds `CopyReady` for one part of `part_written`. -/
private theorem part_copy_ready (req : PartWriteReq b part val L fst mid after code)
    (g₁ : Alloc.Grows mid m₁)
    (foundTy :
      AtomFound b.run b.scope mid m₁ srcCode { fst with mem := b.fst.mem } afterAtom part.1.1 val
        src) :
    CopyReady (homeIn b.run b.scope) m₁ m₁ { afterAtom with mem := fst.mem } part.1.1 val src
      (.mem b.addr (b.offset + part.1.2)) := by
  have aBelow := req.ok.ready.dest.reads b.addr (by simp [destReads])
  have slotsV : ∀ n, n < b.alloc.nextSlot → afterAtom.frame.slots n = b.fst.frame.slots n :=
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
        cases hPty : part.1.1 <;> simp only [destFits, Lower.Ty.holdsRef, hPty] at hNoRef ⊢ <;>
          first
          | rfl
          | exact hNoRef
          | cases hNoRef
      room := fun a' o' h pos => by
        cases h
        obtain ⟨fits, writable⟩ := DestOk.room req.ok.ready (ty := b.ty) (by omega)
        refine
          ⟨by
            rw [slotsV _ aBelow]
            omega, ?_⟩
        show fst.mem.writable _ _ = true
        rw [req.now.2.mem, writable_writeBytes, slotsV _ aBelow, ← Nat.add_assoc]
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

/-- Shows that overlaying a copied part over `fst.mem` yields `Bytes.overlay L part.1.2 bytes`. -/
private theorem part_written_mem (req : PartWriteReq b part val L fst mid after code)
    (slotsEq : ∀ n, n < b.alloc.nextSlot → afterAtom.frame.slots n = b.fst.frame.slots n)
    (enc : Ty.encodeIn width (homeIn b.run b.scope) part.1.1 val = some bytes)
    (hMem :
      fst'.mem =
        fst.mem.writeBytes (effectiveAddr (afterAtom.frame.slots b.addr) (b.offset + part.1.2))
          bytes) :
    fst'.mem = b.fst.mem.writeBytes b.base (Bytes.overlay L part.1.2 bytes) := by
  have aBelow := req.ok.ready.dest.reads b.addr (by simp [destReads])
  have blen := Ty.encodeIn_length width _ part.1.1 val bytes enc
  rw [hMem]
  show fst.mem.writeBytes _ bytes = _
  rw [req.now.2.mem]
  rcases Nat.eq_zero_or_pos (part.1.1.size width) with zero | pos
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (blen.trans zero)
    simp [writeBytes_nil]
  · have hInside := req.pok.inside
    obtain ⟨fits, -⟩ := DestOk.room req.ok.ready (ty := b.ty) (by omega)
    have hBaseEq :
      (b.fst.frame.slots b.addr).toNat + (b.offset + part.1.2) = b.base + part.1.2 := by
      simp [Building.base]
      omega
    have hNowLen := req.now.1
    rw [slotsEq _ aBelow, effectiveAddr_ofNat (by omega) rfl, hBaseEq,
      Bytes.writeBytes_overlay b.fst.mem b.base part.1.2 L bytes (by omega)]

/-- The code of one part copies the atom's value over the part's bytes and changes nothing else
but temporaries. -/
private theorem part_written (req : PartWriteReq b part val L fst mid after code) :
    ∃ bytes,
      Ty.encodeIn width (homeIn b.run b.scope) part.1.1 val = some bytes ∧
        Nonempty (BuildRun b code fst mid.work after.work (Bytes.overlay L part.1.2 bytes)) := by
  have lowered := req.lowered
  simp only [partWrite] at lowered
  obtain ⟨rSrc, stepSrc⟩ := BindStep.of_bind lowered
  obtain ⟨rCp, stepCp⟩ := BindStep.of_bind stepSrc.next
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 stepCp.next
  have tyEq : rSrc.val.2.2 = part.1.1 :=
    atomSrc_typed req.ok.agrees
      ⟨part.2, part.1.1, mid, rSrc.mid, rSrc.val.1, rSrc.val.2.1, rSrc.val.2.2⟩ req.pok.typed
      stepSrc.first
  have copyOk := stepCp.first
  rw [req.ok.ready.inv.scopeWidth] at copyOk
  have g₁ := grows_atomSrc b.scope part.2 mid rSrc.val rSrc.mid stepSrc.first
  have toV : OnlyFresh b.alloc b.fst { fst with mem := b.fst.mem } :=
    ⟨req.now.2.slots, req.now.2.dataAddr, rfl, req.now.2.world, req.now.2.cost⟩
  obtain ⟨afterAtom, found⟩ :=
    atomSrc_found ((toV.inv req.ok.ready.inv).realloc (req.ok.ready.inv.allocated.grow req.grows))
      stepSrc.first req.value
  have foundTy :
    AtomFound b.run b.scope mid rSrc.mid rSrc.val.1 { fst with mem := b.fst.mem } afterAtom part.1.1
      val rSrc.val.2.1 := by
    rw [← tyEq]
    exact found
  have slotsV : ∀ n, n < b.alloc.nextSlot → afterAtom.frame.slots n = b.fst.frame.slots n :=
    fun n lt =>
    (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt req.grows.slots)).trans (req.now.2.slots n lt)
  obtain ⟨fst', charged, hOut⟩ :=
    copy_stored (ctx := b.run.flat) (alloc := rSrc.mid) (part_copy_ready req g₁ foundTy) copyOk
  obtain ⟨bs, enc, fresh⟩ := hOut.2.2
  have blen := Ty.encodeIn_length width _ part.1.1 val bs enc
  have hNowLen := req.now.1
  have hInside := req.pok.inside
  have hGWork := g₁.work
  have hOutW := hOut.1
  exact
    ⟨bs, enc,
      ⟨⟨fst', charged, by
          rw [← hAfter]
          omega, by
          rw [← hCode]
          exact (atomSrc_memFree stepSrc.first found.reach fst.mem).seq hOut.2.1, by
          rw [Bytes.overlay_length (by omega), hNowLen], fun n lt =>
          (fresh.slots n (Nat.lt_of_lt_of_le lt (req.grows.trans g₁).slots)).trans (slotsV n lt),
          fresh.dataAddr.trans (foundTy.fresh.dataAddr.trans req.now.2.dataAddr),
          part_written_mem req slotsV enc fresh.mem,
          fresh.world.trans (foundTy.fresh.world.trans req.now.2.world),
          fresh.cost.trans (foundTy.fresh.cost.trans req.now.2.cost)⟩⟩⟩

end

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
        ∃ bytes,
          writeParts width (homeOf := homeIn b.run b.scope) ((items.map (·.1)).zip vs) L =
              some bytes ∧
            Nonempty (BuildRun b (seqs codes) fst mid.work after.work bytes)
  | [], vs, L, fst, _, _, _, _, values, now, _, lowered => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at values
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa only [List.mapM_nil] using lowered)
    exact ⟨L, by simp [writeParts], ⟨⟨fst, 0, Nat.le_refl _, Reaches.skip fst, now⟩⟩⟩
  | p :: items, vs, L, fst, mid, after, codes, oks, values, now, grows, lowered => by
    simp only [List.mapM_cons] at lowered
    obtain ⟨rHead, stepHead⟩ := BindStep.of_bind lowered
    obtain ⟨rTail, stepTail⟩ := BindStep.of_bind stepHead.next
    obtain ⟨hCodes, hAfter⟩ := M.pure_ok.1 stepTail.next
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at values
    obtain ⟨v, hv, hRest⟩ := values
    obtain ⟨vs', hvs, rfl⟩ := hRest
    obtain ⟨bs₁, enc₁, ⟨hOut₁⟩⟩ :=
      part_written ⟨ok, oks p (by simp), hv, now, grows, stepHead.first⟩
    have hGrowsPart : Grows (partWrite b.scope b.addr b.offset p) := by
      unfold partWrite
      grows
    obtain ⟨bytes, hWritten, ⟨hOut₂⟩⟩ :=
      parts_written ok items vs' (fun q hq => oks q (by simp [hq])) hvs hOut₁.atBytes
        (grows.trans (hGrowsPart _ _ _ stepHead.first)) stepTail.first
    refine ⟨bytes, by simp [writeParts, enc₁, hWritten], ⟨?_⟩⟩
    rw [← hCodes, ← hAfter]
    exact hOut₁.seqs_cons hOut₂

/-! ## Structures and arrays -/

/-- Mapping a partial function over a list preserves its length when it succeeds. -/
private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by
    cases h
    rfl
  | _ :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, hRest⟩ := h
    obtain ⟨_, hxs, rfl⟩ := hRest
    exact congrArg Nat.succ (mapM_length hxs)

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

/-- `Building` context initialized after the leading tick of a lowered expression. -/
private abbrev tickBuilding {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (a o : Nat) : Building width :=
  ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }, ty, a, o, chk.ctx⟩

/-- Memory-branch outcome of `Before.built`: after the initial tick, `rest` runs as a `BuildRun`
producing the encoded bytes of `v`. Proof-only evidence. -/
private abbrev BuiltMemGoal {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (v : Val) (a o : Nat) : Prop :=
  ∃ rest,
    low.code = .seq (.tick 1) rest ∧
      ∃ bytes,
        Ty.encodeIn width (homeIn run low.scope) ty v = some bytes ∧
          Nonempty
            (BuildRun (tickBuilding run low chk st fst ty a o) rest
              { fst with cost := fst.cost + 1 } 0 low.after.work bytes)

/-- Obligations needed by `Before.built` to finish a value constructed in memory. Proof-only
evidence. -/
private structure BuildPlan {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (v : Val) : Prop where
  /-- checked type is `some ty` -/
  chkTy : chk.ty = some ty
  /-- unit type forces unit value -/
  unit : ty = .unit → v = .unit
  /-- non-memory destination reduces to `.none` with `.tick 1` -/
  other : (∀ a o, low.dest ≠ .mem a o) → low.dest = .none ∧ low.code = .tick 1
  /-- memory destination builds `v` via `BuiltMemGoal` -/
  mem :
    ∀ a o,
      low.dest = .mem a o →
        (tickBuilding run low chk st fst ty a o).Ok → BuiltMemGoal run low chk st fst ty v a o

/-- A term that builds its value in memory finishes with it: with no destination its code is
the tick, which `plan.other` gives, and at a destination in memory its code after the tick leaves
the value's encoding over the destination's bytes and changes nothing else but temporaries. -/
private theorem Before.built {low : Lowered} {chk : Checked} {e : Exp}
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
      obtain ⟨rest, hCodeEq, hRest⟩ := plan.mem a o hd ⟨ready, before.agrees⟩
      obtain ⟨bytes, hEnc, ⟨hMem⟩⟩ := hRest
      refine
        ⟨hMem.fst', hMem.charged, by simpa using hMem.workLe, by
          rw [hCodeEq]
          exact (Reaches.tick fst 1).seq hMem.reach, bytes, hEnc, ?_⟩
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
      · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (hMem.atBytes.1.trans zero)
        simpa [writeBytes_nil] using hMem.atBytes.2
      · rw [effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl]
        exact hMem.atBytes.2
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

/-- Zero-filling the destination bytes reaches `Building.At` of zeros, shared by `mk_sim` and
`ctor_sim`. -/
private theorem zero_built {width : Width} {b : Building width} (ok : b.Ok) {zero : Flat.Stmt}
    {a₃ : Alloc}
    (zeroOk : zeroBytes width.bytes (b.ty.size width) b.addr b.offset b.alloc = .ok (zero, a₃)) :
    Nonempty (BuildRun b zero b.fst 0 a₃.work (Layout.zeros (b.ty.size width))) := by
  obtain ⟨fst₂, c₂, hZero⟩ :=
    zeroBytes_reaches (ctx := b.run.flat) zeroOk
      ⟨width.valid, ok.ready.dest.reads b.addr (by simp [destReads]), fun pos =>
        (DestOk.room ok.ready pos).1, by
        rcases Nat.eq_zero_or_pos (b.ty.size width) with zero | pos
        · simp [zero, Memory.writable]
        · exact (DestOk.room ok.ready pos).2⟩
  have hG := (grows_zeroBytes width.bytes (b.ty.size width) b.addr b.offset _ _ _ zeroOk).work
  have hLe := hZero.workFits
  exact
    ⟨⟨fst₂, c₂, by omega, hZero.reaches, by
        simpa [Layout.zeros, Building.At, Building.base] using hZero.fresh⟩⟩

section

variable {run : Run width} {low : Lowered} {chk : Checked} {ty : Ty} {args : List Atom}
  {vs : List Val} {addr off : Nat} {homeOf : Path → Option PathHome}

/-- Verifies the part length, `PartOk`, and encoding obligations for a structure construction. -/
private theorem mk_parts_struct {fields : TyList} {linear : Bool}
    (noRef : Lower.Ty.holdsRef (.struct fields linear) = false)
    (checked : Check.checkArgs chk.ctx fields.toList args = .ok ())
    (vsLen : vs.length = args.length) :
    let parts := fields.toList.zip (fields.fieldOffsets width)
    parts.length = args.length ∧
      (∀ p ∈ parts.zip args, PartOk chk.ctx width (.struct fields linear) p) ∧
      ∀ L',
        writeParts width homeOf (parts.zip vs)
              (Layout.zeros ((Ty.struct fields linear).size width)) =
            some L' →
          Ty.encodeIn width homeOf (.struct fields linear) (.agg vs) = some L' := by
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  refine
    ⟨by simpa [TyList.fieldOffsets, fieldOffsets_length] using tysLen, fun p hp => ?_,
      fun L' write => ?_⟩
  · have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
    have hp₁ := (List.of_mem_zip hp).1
    simp only [TyList.fieldOffsets] at hp₁
    rw [← List.zip_map_left,
      List.map_fst_zip (by simp [TyList.fieldOffsets, fieldOffsets_length])] at typedP
    exact
      ⟨tysOk _ typedP,
        Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using noRef) _
          (List.of_mem_zip hp₁).1,
        Nat.le_trans (fields_inside width fields 0 _ hp₁)
          (Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))⟩
  · simp only [TyList.fieldOffsets] at write
    obtain ⟨bytes, enc, rfl⟩ :=
      writeParts_fields fields vs 0 _ L'
        (by simpa [fieldOffsets_length] using vsLen.trans tysLen.symm)
        (by
          simpa [Layout.zeros, Ty.size, Ty.shape, Layout.structShape] using
            Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))
        (fun i h _ _ => by simp [Layout.zeros]) write
    simp [Ty.encodeIn, enc, Bytes.overlay, Layout.zeros, List.drop_replicate, Ty.size, Ty.shape]

/-- Verifies the part length, `PartOk`, and encoding obligations for an array construction. -/
private theorem mk_parts_arr {elem : Ty} {n : Nat} (noRef : Lower.Ty.holdsRef (.arr elem n) = false)
    (checked : Check.checkArgs chk.ctx (List.replicate n elem) args = .ok ())
    (vsLen : vs.length = args.length) :
    let parts := (List.range n).map fun i => (elem, i * elem.size width)
    parts.length = args.length ∧
      (∀ p ∈ parts.zip args, PartOk chk.ctx width (.arr elem n) p) ∧
      ∀ L',
        writeParts width homeOf (parts.zip vs) (Layout.zeros ((Ty.arr elem n).size width)) =
            some L' →
          Ty.encodeIn width homeOf (.arr elem n) (.agg vs) = some L' := by
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  refine ⟨by simpa [List.length_replicate] using tysLen, fun p hp => ?_, fun L' write => ?_⟩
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
        simpa [Ty.size, Ty.shape, Nat.add_mul] using hMul⟩
  · have nLen : vs.length = n := by simpa [List.length_replicate] using vsLen.trans tysLen.symm
    obtain ⟨chunks, hch, rfl⟩ :=
      writeParts_elems (width := width) (elem := elem) vs 0
        (Layout.zeros ((Ty.arr elem n).size width)) L'
        (by simp [Layout.zeros, Ty.size, Ty.shape, nLen]) (fun i h _ _ => by simp [Layout.zeros])
        (by simpa [nLen] using write)
    have flen := mapM_flatten_length (Ty.encodeIn_length width _ elem) vs chunks hch
    simp [Ty.encodeIn, nLen, hch, Bytes.overlay, Layout.zeros, List.drop_replicate, flen, Ty.size,
      Ty.shape]

/-- Evaluates a `pure` bind directly into its continuation. -/
private theorem pure_bind_eq {α β : Type} {x : α} {f : α → M β} {alloc : Alloc} :
    (pure x >>= f) alloc = f x alloc :=
  rfl

/-- Builds the memory-destination outcome for a structure or array construction via `zero_built`
and `parts_written`. -/
private theorem mk_build_mem {st : State} {fst : Flat.State width.bits}
    (ok : (tickBuilding run low chk st fst ty addr off).Ok)
    (typed : Check.typeOf chk.ctx (.mk ty args) = .ok chk.ty)
    (values : args.mapM (Atom.eval width st.cells) = some vs)
    (lowered : lowerMk low.scope ty args (.mem addr off) low.before = .ok (low.code, low.after)) :
    BuiltMemGoal run low chk st fst ty (.agg vs) addr off := by
  have scopeWidth : low.scope.width = width := ok.ready.inv.scopeWidth
  have vsLen : vs.length = args.length := mapM_length values
  have hTyped := typed_mk typed
  have noRef := hTyped.2.1
  obtain ⟨tys, checked, hShape⟩ := hTyped.2.2
  rcases hShape with ⟨fields, linear, rfl, rfl⟩ | ⟨elem, n, rfl, rfl⟩
  all_goals
    simp only [lowerMk, memDest, pure_bind_eq] at lowered
    split at lowered
    · simp [M.bind_ok] at lowered
    obtain ⟨rZero, sZero⟩ := BindStep.of_bind lowered
    obtain ⟨rWr, sWr⟩ := BindStep.of_bind sZero.next
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sWr.next
    have zeroOk := sZero.first
    rw [scopeWidth] at zeroOk
    have writesOk := sWr.first
    rw [hAfter] at writesOk
    have hP := by
      first
      | exact mk_parts_struct (width := width) (homeOf := homeIn run low.scope) noRef checked vsLen
      | exact mk_parts_arr (width := width) (homeOf := homeIn run low.scope) noRef checked vsLen
    obtain ⟨hZero⟩ := zero_built ok zeroOk
    have hLenParts := hP.1
    obtain ⟨bytes, hWrite, ⟨hParts⟩⟩ :=
      parts_written ok _ vs hP.2.1
        (by
          rw [List.map_snd_zip (by omega)]
          exact values)
        hZero.atBytes (grows_zeroBytes width.bytes _ addr off _ _ _ zeroOk)
        (by
          show List.mapM (partWrite low.scope addr off) _ rZero.mid = .ok (rWr.val, low.after)
          rw [← scopeWidth]
          exact writesOk)
    rw [List.map_fst_zip (by omega)] at hWrite
    exact
      ⟨seqs (rZero.val :: rWr.val), by
        rw [← hCode]
        rfl, bytes, hP.2.2 bytes hWrite, ⟨hZero.seqs_cons hParts⟩⟩

end

/-- A structure or an array built from atoms is encoded at the destination: its code writes
zeros over the value's bytes, then each part's encoding at its offset. -/
public theorem mk_sim (width : Width) (ty : Ty) (args : List Atom) :
    ExpSim width (.mk ty args) := by
  intro run low chk st fst out before eval
  have hTyped := typed_mk before.typed
  obtain ⟨tys, -, hShape⟩ := hTyped.2.2
  obtain ⟨vs, values, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  rw [before.inv.runOk.coreWidth] at values
  have lowered := before.lowered
  simp only [lowerExp_mk, lowerMk] at lowered
  have hUnit : ty = .unit → Val.agg vs = .unit := by
    rcases hShape with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
  refine
    before.built ⟨hTyped.1, hUnit, fun notMem => notMem_tick notMem lowered, fun a o hd ok => ?_⟩
  have hLoweredMem := before.lowered
  simp only [lowerExp_mk, hd] at hLoweredMem
  exact mk_build_mem ok before.typed values hLoweredMem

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

/-- Unpacked `lowerCtor` pieces and proofs for a memory destination. This is a mix of data and
proof obligations. -/
private structure CtorLower {width : Width} (low : Lowered) (payloads : TyList) (linear : Bool)
    (tag : Nat) (payload : Atom) (pty : Ty) (addr off : Nat) where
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
  /-- allocator after `atomSrc` -/
  a₅ : Alloc
  /-- payload copy statement -/
  write : Flat.Stmt
  /-- tag fits in machine word -/
  tagFits : tag < 2 ^ width.bits
  /-- zero-fill lowered to `zero` -/
  zeroOk :
    zeroBytes width.bytes ((Ty.enum payloads linear).size width) addr off low.before =
      .ok (zero, a₃)
  /-- tag access width equals `width.bytes` -/
  tagBytes : tagW.bytes = width.bytes
  /-- payload atom lowered -/
  srcOk : ∃ aty, atomSrc low.scope payload a₃ = .ok ((srcCode, src, aty), a₅)
  /-- payload copy lowered -/
  copyOk :
    copy low.scope.width pty src
        (.mem addr (off + Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)))
        a₅ =
      .ok (write, low.after)
  /-- overall lowered statement -/
  codeEq : low.code = seqs [.tick 1, zero, .store tagW (.slot addr) off (.imm tag), srcCode, write]

section

variable {run : Run width} {low : Lowered} {chk : Checked} {st : State}
  {fst : Flat.State width.bits} {payloads : TyList} {linear : Bool} {tag : Nat} {payload : Atom}
  {pty : Ty} {val : Val} {addr off : Nat} {bytes : List UInt8} {homeOf : Path → Option PathHome}

/-- Unpacks `lowerCtor` on a memory destination into `CtorLower`. -/
private theorem ctor_lower_split (scopeWidth : low.scope.width = width)
    (hpty : payloads.get? tag = some pty)
    (lowered :
      lowerCtor low.scope (.enum payloads linear) tag payload (.mem addr off) low.before =
        .ok (low.code, low.after)) :
    Nonempty (CtorLower (width := width) low payloads linear tag payload pty addr off) := by
  simp only [lowerCtor, memDest, pure_bind_eq, hpty] at lowered
  split at lowered
  · simp [M.bind_ok] at lowered
  next tagFits =>
    obtain ⟨rZero, sZero⟩ := BindStep.of_bind lowered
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
      ⟨⟨rZero.val, rZero.mid, rTag.val, rSrc.val.1, rSrc.val.2.1, rSrc.mid, rWr.val, tagLtBits,
          zeroOk, tagBytes', ⟨_, srcOk⟩, copyOk, hCode.symm⟩⟩

/-- Zero-filling the enum destination and storing its tag word reaches `Building.At` with the tag
overlaid at offset 0. -/
private theorem ctor_write_tag
    (ok : (tickBuilding run low chk st fst (.enum payloads linear) addr off).Ok)
    (hpty : payloads.get? tag = some pty)
    (d : CtorLower (width := width) low payloads linear tag payload pty addr off) :
    Nonempty
      (BuildRun (tickBuilding run low chk st fst (.enum payloads linear) addr off)
        (seqs [d.zero, .store d.tagW (.slot addr) off (.imm tag)]) { fst with cost := fst.cost + 1 }
        0 d.a₃.work
        (Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
          (Memory.natBytes tag width.bytes))) := by
  obtain ⟨payAfter, payInside⟩ := enum_payload_inside width (linear := linear) hpty
  have hPos : 0 < (Ty.enum payloads linear).size width := by
    have := _root_.Millipede.Core.Width.bytes_pos width
    omega
  obtain ⟨fits, writable⟩ := DestOk.room ok.ready hPos
  dsimp only [tickBuilding] at fits writable
  obtain ⟨hZero⟩ := zero_built ok d.zeroOk
  have fresh₂ := hZero.atBytes.2
  have store :=
    Reaches.store (ctx := run.flat) (st := hZero.fst') (width := d.tagW) (base := .slot addr)
      (offset := off) (src := .imm tag)
      (effectiveAddr_ofNat (base := (fst.frame.slots addr).toNat)
        (by rcases width.valid with hw | hw <;> simp [hw] at fits ⊢ <;> omega)
        (by
          have hSlot := fresh₂.slots addr (ok.ready.dest.reads addr (by simp [destReads]))
          simp [Flat.Operand.eval, hSlot]))
      (by
        rw [fresh₂.mem, writable_writeBytes, d.tagBytes]
        exact writable_within (start := 0) (len := width.bytes) writable (by omega))
  have hTagLen :
    0 + (Memory.natBytes tag width.bytes).length ≤
      (Layout.zeros ((Ty.enum payloads linear).size width)).length := by
    simp [Layout.zeros]
    omega
  exact
    ⟨⟨_, hZero.charged, hZero.workLe,
        Reaches.seqs_cons (ss := [_]) hZero.reach (store.addCost hZero.charged), by
        rw [Bytes.overlay_length hTagLen]
        simp [Layout.zeros], fresh₂.slots, fresh₂.dataAddr, by
        simpa [Building.base, Memory.writeNat, d.tagBytes, Operand.eval_imm, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt d.tagFits, fresh₂.mem] using
          Bytes.writeBytes_overlay fst.mem ((fst.frame.slots addr).toNat + off) 0
            (Layout.zeros ((Ty.enum payloads linear).size width)) (Memory.natBytes tag width.bytes)
            hTagLen,
        fresh₂.world, fresh₂.cost⟩⟩

/-- Shows that overlaying the enum tag and payload bytes over zeros equals `Ty.encodeIn`. -/
private theorem ctor_enum_encode (tagFits : tag < 2 ^ width.bits)
    (getTag : payloads.get? tag = some pty)
    (hEncPay : Ty.encodeIn width homeOf pty val = some bytes) :
    Ty.encodeIn width homeOf (.enum payloads linear) (.enum tag val) =
      some
        (Bytes.overlay
          (Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
            (Memory.natBytes tag width.bytes))
          (Layout.payloadOffset width (payloads.shapes width)) bytes) := by
  obtain ⟨payAfter, payInside⟩ := enum_payload_inside width (linear := linear) getTag
  have blen := Ty.encodeIn_length width _ pty val bytes hEncPay
  have ov :=
    Bytes.overlay_overlay (L := Layout.zeros ((Ty.enum payloads linear).size width)) (off := 0)
      (gap := 0) (b := Memory.natBytes tag width.bytes) (c := bytes) (gap' :=
      Layout.payloadOffset width (payloads.shapes width) - width.bytes)
      (by
        simp [Layout.zeros]
        omega)
      (fun i h _ _ => by simp [Layout.zeros])
  simp only [Nat.zero_add, Memory.natBytes_length,
    show
        width.bytes + (Layout.payloadOffset width (payloads.shapes width) - width.bytes) =
          Layout.payloadOffset width (payloads.shapes width)
        by omega] at ov
  rw [ov]
  simp [Ty.encodeIn, tagFits, encodeAtIn_eq, getTag, hEncPay, Layout.enumBytes, Ty.size, Ty.shape,
    Bytes.overlay, Layout.zeros, List.drop_replicate, Nat.sub_sub,
    show
        width.bytes +
            (Layout.payloadOffset width (payloads.shapes width) - width.bytes + bytes.length) =
          Layout.payloadOffset width (payloads.shapes width) + bytes.length
        by omega]

/-- Completes the memory-writing branch of `ctor_sim` given an unpacked `CtorLower`. -/
private theorem ctor_write_mem
    (ok : (tickBuilding run low chk st fst (.enum payloads linear) addr off).Ok)
    (hTyOk :
      payloads.get? tag = some pty ∧
        Lower.Ty.holdsRef (.enum payloads linear) = false ∧ Check.atomTy chk.ctx payload = .ok pty)
    (value : payload.eval width st.cells = some val)
    (d : CtorLower (width := width) low payloads linear tag payload pty addr off) :
    BuiltMemGoal run low chk st fst (.enum payloads linear) (.enum tag val) addr off := by
  have scopeWidth : low.scope.width = width := ok.ready.inv.scopeWidth
  have payInside := (enum_payload_inside width (linear := linear) hTyOk.1).2
  obtain ⟨hTag⟩ := ctor_write_tag ok hTyOk.1 d
  obtain ⟨_, hSrcOk⟩ := d.srcOk
  obtain ⟨bs, hEncPay, ⟨hPart⟩⟩ :=
    part_written (b := tickBuilding run low chk st fst (.enum payloads linear) addr off) (part :=
      ((pty, Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width)), payload))
      (val := val) (L :=
      Bytes.overlay (Layout.zeros ((Ty.enum payloads linear).size width)) 0
        (Memory.natBytes tag width.bytes))
      (fst := hTag.fst') (mid := d.a₃) (after := low.after) (code := .seq d.srcCode d.write)
      ⟨ok,
        ⟨hTyOk.2.2,
          Borrow.NoAlias.holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hTyOk.2.1) hTyOk.1,
          by simpa only [scopeWidth] using payInside⟩,
        value, hTag.atBytes,
        grows_zeroBytes width.bytes ((Ty.enum payloads linear).size width) addr off _ _ _ d.zeroOk,
        by
        simp only [partWrite, M.bind_ok, M.pure_ok]
        exact ⟨_, _, hSrcOk, _, _, d.copyOk, rfl, rfl⟩⟩
  have hEnc := ctor_enum_encode (linear := linear) d.tagFits hTyOk.1 hEncPay
  have hPayEq :
    Layout.payloadOffset low.scope.width (payloads.shapes low.scope.width) =
      Layout.payloadOffset width (payloads.shapes width) := by
    rw [scopeWidth]
  rw [← hPayEq] at hEnc
  exact
    ⟨seqs [d.zero, .store d.tagW (.slot addr) off (.imm tag), d.srcCode, d.write], by
      rw [d.codeEq]
      rfl, _, hEnc, ⟨hTag.seqs_append (ys := [d.srcCode, d.write]) hPart⟩⟩

end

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
    before.built ⟨hTyped.1, by simp, fun notMem => notMem_tick notMem lowered, fun a o hd ok => ?_⟩
  have hLoweredMem := before.lowered
  simp only [lowerExp_ctor, hd] at hLoweredMem
  obtain ⟨d⟩ := ctor_lower_split before.inv.scopeWidth hRest.1 hLoweredMem
  exact ctor_write_mem ok ⟨hRest.1, hTyped.2.1, hRest.2⟩ value d

end Millipede.Lower.Sim
