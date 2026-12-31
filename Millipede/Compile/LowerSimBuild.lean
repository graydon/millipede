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
  {fst fst' : Flat.State width.bits} {v : Val} {ty : Ty}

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

/-- The fields of a structure, each written at its offset over zero bytes, leave the bytes that
`TyList.encodeFieldsIn` gives them. -/
private theorem writeParts_fields {homeOf : Path → Option PathHome} :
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
private theorem writeParts_elems {homeOf : Path → Option PathHome} {elem : Ty} :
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

/-! ## Code that keeps memory -/

/-- The code that finds an atom is `skip` or takes a frame address, so it runs the same way over
any memory. -/
private theorem atomSrc_memFree {atom : Atom} {alloc mid : Alloc} {res : Flat.Stmt × Src × Ty}
    (h : atomSrc scope atom alloc = .ok (res, mid)) (reach : Reaches run.flat res.1 fst fst')
    (mem : Memory) : Reaches run.flat res.1 { fst with mem } { fst' with mem } := by
  have skip : res.1 = .skip → Reaches run.flat res.1 { fst with mem } { fst' with mem } := fun hC =>
    by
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
        have hCode : .frameAddr rF.val _ = res.1 := congrArg Prod.fst (M.pure_ok.1 stepF.next).1
        rw [← hCode] at reach ⊢
        obtain ⟨_ | fuel, e⟩ := reach
        · simp [Flat.exec] at e
        · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at e
          rw [← e]
          exact Reaches.frameAddr _ rF.val _

/-! ## Writing the parts -/

/-- A value being built in memory: the invariant state before its code, its type, the slot and
offset of the destination's address, and the checker's context. This is data. -/
private structure Building (width : Width) where
  /-- invariant state before the building code -/
  inv : InvStateCtx width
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
  (b.inv.flatState.frame.slots b.addr).toNat + b.offset

/-- What building a value needs: the destination may receive it, and the checker's context
describes the scope. -/
private abbrev Building.Ok {width : Width} (b : Building width) : Prop :=
  StoreReady b.inv.run b.inv.scope b.inv.alloc b.inv.state b.inv.flatState b.ty
      (.mem b.addr b.offset) ∧
    Agrees b.inv.scope b.ctx

/-- The state `fst` holds the bytes `L` over the value's bytes and otherwise differs from the
state before only in temporaries. -/
private def Building.At {width : Width} (b : Building width) (L : List UInt8)
    (fst : Flat.State width.bits) : Prop :=
  L.length = b.ty.size width ∧
    OnlyFresh b.inv.alloc { b.inv.flatState with mem := b.inv.flatState.mem.writeBytes b.base L }
      fst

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
at the destination with `charged` loop iterations bounded by `afterWork - midWork`. This is
proof-only evidence. -/
private structure BuildRun {width : Width} (b : Building width) (code : Flat.Stmt)
    (fst fst' : Flat.State width.bits) (charged midWork afterWork : Nat) (bytes : List UInt8) :
    Prop where
  /-- loop charge fits in the work budget -/
  workLe : midWork + charged ≤ afterWork
  /-- `code` reaches `fst'` with `charged` extra cost -/
  reach : Reaches b.inv.run.flat code fst { fst' with cost := fst'.cost + charged }
  /-- destination bytes hold `bytes` -/
  atBytes : b.At bytes fst'

/-- Composes two existential `BuildRun` stages whose statement lists are concatenated by `seqs`. -/
private theorem BuildRun.seqs_append {b : Building width} {xs ys : List Flat.Stmt} {w₀ w₁ w₂ : Nat}
    {bs₁ bs₂ : List UInt8} (h₁ : ∃ fst₁ c₁, BuildRun b (seqs xs) fst fst₁ c₁ w₀ w₁ bs₁)
    (h₂ : ∀ fst₁, b.At bs₁ fst₁ → ∃ fst₂ c₂, BuildRun b (seqs ys) fst₁ fst₂ c₂ w₁ w₂ bs₂) :
    ∃ fst₂ c, BuildRun b (seqs (xs ++ ys)) fst fst₂ c w₀ w₂ bs₂ := by
  obtain ⟨fst₁, c₁, r₁⟩ := h₁
  obtain ⟨fst₂, c₂, r₂⟩ := h₂ fst₁ r₁.atBytes
  exact
    ⟨fst₂, c₂ + c₁, by
      rw [Nat.add_comm c₂, ← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right r₁.workLe _) r₂.workLe, by
      simpa [Nat.add_assoc] using Reaches.seqs_append r₁.reach (r₂.reach.addCost c₁), r₂.atBytes⟩

/-- Parameters and proof obligations for writing a single part of a value being built in memory.
This is a mix of data and proof obligations. -/
private structure PartStep (width : Width) where
  /-- building destination context -/
  b : Building width
  /-- part type, offset, and atom -/
  part : (Ty × Nat) × Atom
  /-- evaluated Core value of the part atom -/
  val : Val
  /-- destination bytes before writing this part -/
  L : List UInt8
  /-- Flat state before writing this part -/
  fst : Flat.State width.bits
  /-- allocator state before lowering this part -/
  mid : Alloc
  /-- allocator state after lowering this part -/
  after : Alloc
  /-- lowered statement for writing this part -/
  code : Flat.Stmt
  /-- building destination is ready -/
  ok : b.Ok
  /-- part is well-typed, reference-free, and inside the value -/
  pok : PartOk b.ctx width b.ty part
  /-- atom evaluates to `val` -/
  value : part.2.eval width b.inv.state.cells = some val
  /-- current state matches `L` -/
  now : b.At L fst
  /-- allocator grew from `b.inv.alloc` to `mid` -/
  grows : Alloc.Grows b.inv.alloc mid
  /-- `partWrite` lowered this part -/
  lowered : partWrite b.inv.scope b.addr b.offset part mid = .ok (code, after)

/-- Shows a memory-backed part cell is byte-disjoint from the destination being built. -/
private theorem part_apart {p : PartStep width} {c' : Cell} {base : Nat}
    (hMem : c' ∈ cellsOf p.b.inv.run p.b.inv.scope ∧ c'.ty = p.part.1.1)
    (hPlace : c'.place = .mem base ∧ 0 < p.part.1.1.size width) :
    base + p.part.1.1.size width ≤ p.b.base ∨ p.b.base + p.b.ty.size width ≤ base := by
  have hInside := p.pok.inside
  have hCpos : 0 < c'.ty.size width := by
    rw [hMem.2]
    exact hPlace.2
  simpa [Building.base, hMem.2] using StoreReady.apart p.ok.1 (by omega) ⟨hMem.1, hPlace.1, hCpos⟩

/-- A memory source returned by `atomSrc` for a non-empty part is disjoint from the building
buffer. -/
private theorem PartStep.memSrc_apart {p : PartStep width} {rSrc : BindRes (Flat.Stmt × Src × Ty)}
    {afterAtom : Flat.State width.bits}
    (found :
      AtomFound p.b.inv.run p.b.inv.scope p.mid rSrc.mid rSrc.val.1
        { p.fst with mem := p.b.inv.flatState.mem } afterAtom p.part.1.1 p.val rSrc.val.2.1)
    {t o' : Nat} (hMem : rSrc.val.2.1 = .mem t o' ∧ 0 < p.part.1.1.size width) :
    (afterAtom.frame.slots t).toNat + o' + p.part.1.1.size width ≤ p.b.base ∨
      p.b.base + p.b.ty.size width ≤ (afterAtom.frame.slots t).toNat + o' := by
  match found.memCell t o' hMem.1 with
  |
  ⟨_j, _c, _base, hLookup, hTy, hPlace,
      hAddr⟩ =>
    have hApart := part_apart (p := p) ⟨List.mem_of_getElem? hLookup, hTy⟩ ⟨hPlace, hMem.2⟩
    rwa [← hAddr hMem.2] at hApart

/-- Transfers a found atom source from the initial memory to the partially written building
memory. -/
private theorem part_holds_over_mem {p : PartStep width} {rSrc : BindRes (Flat.Stmt × Src × Ty)}
    {afterAtom : Flat.State width.bits}
    (found :
      AtomFound p.b.inv.run p.b.inv.scope p.mid rSrc.mid rSrc.val.1
        { p.fst with mem := p.b.inv.flatState.mem } afterAtom p.part.1.1 p.val rSrc.val.2.1) :
    SrcAt (homeIn p.b.inv.run p.b.inv.scope) { afterAtom with mem := p.fst.mem } p.part.1.1 p.val
      rSrc.val.2.1 := by
  cases hSrc : rSrc.val.2.1 with
  | mem t o' =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    obtain ⟨bs, hMem⟩ := MemSrcInfo.of_srcAt hHolds
    refine ⟨bs, hMem.enc, hMem.fits, ?_, ?_⟩
    · rw [p.now.2.mem, readable_writeBytes, ← found.fresh.mem]
      exact hMem.readable
    · rcases Nat.eq_zero_or_pos bs.length with zero | pos
      · rw [List.eq_nil_of_length_eq_zero zero]
        simp [Memory.readBytes]
      · have blen := Ty.encodeIn_length width _ p.part.1.1 p.val bs hMem.enc
        have hApart := p.memSrc_apart found ⟨hSrc, by omega⟩
        have hDisj :
          Span.disjoint ⟨(afterAtom.frame.slots t).toNat + o', bs.length, true⟩
              ⟨p.b.base, p.L.length, true⟩ =
            true := by
          simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, blen, p.now.1]
          omega
        show p.fst.mem.readBytes _ _ = _
        rw [p.now.2.mem, Memory.readBytes_writeBytes_disjoint hDisj, ← found.fresh.mem, hMem.read]
  | none
  | word _
  | pair _
  | wide _ _ =>
    have hHolds := found.holds
    rw [hSrc] at hHolds
    exact hHolds

/-- Builds `CopyReady` for one part of `part_written`. -/
private theorem part_copy_ready {p : PartStep width} {rSrc : BindRes (Flat.Stmt × Src × Ty)}
    {afterAtom : Flat.State width.bits}
    (hFound :
      Alloc.Grows p.mid rSrc.mid ∧
        AtomFound p.b.inv.run p.b.inv.scope p.mid rSrc.mid rSrc.val.1
          { p.fst with mem := p.b.inv.flatState.mem } afterAtom p.part.1.1 p.val rSrc.val.2.1) :
    CopyReady (homeIn p.b.inv.run p.b.inv.scope) rSrc.mid rSrc.mid
      { afterAtom with mem := p.fst.mem } p.part.1.1 p.val rSrc.val.2.1
      (.mem p.b.addr (p.b.offset + p.part.1.2)) := by
  obtain ⟨g₁, foundTy⟩ := hFound
  have aBelow := p.ok.1.dest.reads p.b.addr (by simp [destReads])
  have slotsV :
    ∀ n, n < p.b.inv.alloc.nextSlot → afterAtom.frame.slots n = p.b.inv.flatState.frame.slots n :=
    fun n lt =>
    (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt p.grows.slots)).trans (p.now.2.slots n lt)
  have hNoRef := p.pok.noRef
  have hInside := p.pok.inside
  exact
    { grows := Nat.le_refl _
      holds := part_holds_over_mem foundTy
      srcBelow := foundTy.below
      destBelow := fun n h => by
        simp only [destReads, List.mem_singleton] at h
        subst h
        exact Nat.lt_of_lt_of_le aBelow (p.grows.trans g₁).slots
      fits := by
        cases hPty : p.part.1.1 with
        | ref _ _
        | slice _ _ => simp [Lower.Ty.holdsRef, hPty] at hNoRef
        | struct _ _
        | enum _ _
        | arr _ _
        | slots _ _
        | unit
        | scalar _ => simp [destFits]
      room := fun a' o' h pos => by
        cases h
        obtain ⟨fits, writable⟩ := DestOk.room p.ok.1 (ty := p.b.ty) (by omega)
        refine
          ⟨by
            rw [slotsV _ aBelow]
            omega, ?_⟩
        show p.fst.mem.writable _ _ = true
        rw [p.now.2.mem, writable_writeBytes, slotsV _ aBelow, ← Nat.add_assoc]
        exact writable_within writable hInside
      pairApart := by simp
      memApart := fun t o' b' p' hs hd => by
        cases hd
        rcases Nat.eq_zero_or_pos (p.part.1.1.size width) with zero | pos
        · omega
        · have hAp := p.memSrc_apart foundTy ⟨hs, pos⟩
          simp only [Building.base] at hAp
          dsimp only
          rw [slotsV _ aBelow]
          omega }

/-- Shows that overlaying a copied part over `p.fst.mem` yields `Bytes.overlay p.L p.part.1.2 bytes`. -/
private theorem part_written_mem {p : PartStep width} {bytes : List UInt8}
    (enc : Ty.encodeIn width (homeIn p.b.inv.run p.b.inv.scope) p.part.1.1 p.val = some bytes)
    (hMem :
      fst'.mem =
        p.fst.mem.writeBytes
          (effectiveAddr (p.b.inv.flatState.frame.slots p.b.addr) (p.b.offset + p.part.1.2))
          bytes) :
    fst'.mem = p.b.inv.flatState.mem.writeBytes p.b.base (Bytes.overlay p.L p.part.1.2 bytes) := by
  have blen := Ty.encodeIn_length width _ p.part.1.1 p.val bytes enc
  rw [hMem]
  show p.fst.mem.writeBytes _ bytes = _
  rw [p.now.2.mem]
  rcases Nat.eq_zero_or_pos (p.part.1.1.size width) with zero | pos
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (blen.trans zero)
    simp [writeBytes_nil]
  · have hInside := p.pok.inside
    obtain ⟨fits, -⟩ := DestOk.room p.ok.1 (ty := p.b.ty) (by omega)
    have hBaseEq :
      (p.b.inv.flatState.frame.slots p.b.addr).toNat + (p.b.offset + p.part.1.2) =
        p.b.base + p.part.1.2 := by
      simp [Building.base]
      omega
    have hNowLen := p.now.1
    rw [effectiveAddr_ofNat (by omega) rfl, hBaseEq,
      Bytes.writeBytes_overlay p.b.inv.flatState.mem p.b.base p.part.1.2 p.L bytes (by omega)]

/-- The code of one part copies the atom's value over the part's bytes and changes nothing else
but temporaries. -/
private theorem part_written (p : PartStep width) :
    ∃ bytes,
      Ty.encodeIn width (homeIn p.b.inv.run p.b.inv.scope) p.part.1.1 p.val = some bytes ∧
        ∃ fst' charged,
          BuildRun p.b p.code p.fst fst' charged p.mid.work p.after.work
            (Bytes.overlay p.L p.part.1.2 bytes) := by
  have lowered := p.lowered
  simp only [partWrite] at lowered
  obtain ⟨rSrc, stepSrc⟩ := BindStep.of_bind lowered
  obtain ⟨rCp, stepCp⟩ := BindStep.of_bind stepSrc.next
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 stepCp.next
  have tyEq : rSrc.val.2.2 = p.part.1.1 :=
    atomSrc_typed p.ok.2
      ⟨p.part.2, p.part.1.1, p.mid, rSrc.mid, rSrc.val.1, rSrc.val.2.1, rSrc.val.2.2⟩ p.pok.typed
      stepSrc.first
  have copyOk := stepCp.first
  rw [p.ok.1.inv.scopeWidth] at copyOk
  have g₁ := grows_atomSrc p.b.inv.scope p.part.2 p.mid rSrc.val rSrc.mid stepSrc.first
  have toV :
    OnlyFresh p.b.inv.alloc p.b.inv.flatState { p.fst with mem := p.b.inv.flatState.mem } :=
    ⟨p.now.2.slots, p.now.2.dataAddr, rfl, p.now.2.world, p.now.2.cost⟩
  obtain ⟨afterAtom, found⟩ :=
    atomSrc_found ((toV.inv p.ok.1.inv).realloc (p.ok.1.inv.allocated.grow p.grows)) stepSrc.first
      p.value
  have foundTy :
    AtomFound p.b.inv.run p.b.inv.scope p.mid rSrc.mid rSrc.val.1
      { p.fst with mem := p.b.inv.flatState.mem } afterAtom p.part.1.1 p.val rSrc.val.2.1 := by
    rw [← tyEq]
    exact found
  have slotsV :
    ∀ n, n < p.b.inv.alloc.nextSlot → afterAtom.frame.slots n = p.b.inv.flatState.frame.slots n :=
    fun n lt =>
    (foundTy.fresh.slots n (Nat.lt_of_lt_of_le lt p.grows.slots)).trans (p.now.2.slots n lt)
  have aBelow := p.ok.1.dest.reads p.b.addr (by simp [destReads])
  obtain ⟨fst', charged, hOut⟩ :=
    copy_stored (ctx := p.b.inv.run.flat) (alloc := rSrc.mid)
      (part_copy_ready (p := p) ⟨g₁, foundTy⟩) copyOk
  obtain ⟨bs, enc, fresh⟩ := hOut.2.2
  have blen := Ty.encodeIn_length width _ p.part.1.1 p.val bs enc
  have hNowLen := p.now.1
  have hInside := p.pok.inside
  have hGWork := g₁.work
  have hOutW := hOut.1
  have hMemEq := fresh.mem
  rw [slotsV _ aBelow] at hMemEq
  exact
    ⟨bs, enc, fst', charged, by
      rw [← hAfter]
      omega, by
      rw [← hCode]
      exact (atomSrc_memFree stepSrc.first found.reach p.fst.mem).seq hOut.2.1, by
      rw [Bytes.overlay_length (by omega), hNowLen], fun n lt =>
      (fresh.slots n (Nat.lt_of_lt_of_le lt (p.grows.trans g₁).slots)).trans (slotsV n lt),
      fresh.dataAddr.trans (foundTy.fresh.dataAddr.trans p.now.2.dataAddr),
      part_written_mem (p := p) enc hMemEq,
      fresh.world.trans (foundTy.fresh.world.trans p.now.2.world),
      fresh.cost.trans (foundTy.fresh.cost.trans p.now.2.cost)⟩

/-- Parameters and proof obligations for writing a sequence of parts into a building destination.
This is a mix of data and proof obligations. -/
private structure PartsWrite (width : Width) (b : Building width) where
  /-- parts to write, each with its type, offset, and source atom -/
  items : List ((Ty × Nat) × Atom)
  /-- evaluated Core values of the part atoms -/
  vs : List Val
  /-- destination bytes before writing `items` -/
  L : List UInt8
  /-- Flat state before writing `items` -/
  fst : Flat.State width.bits
  /-- allocator state before lowering `items` -/
  mid : Alloc
  /-- allocator state after lowering `items` -/
  after : Alloc
  /-- lowered statements for writing `items` -/
  codes : List Flat.Stmt
  /-- each part is well-typed, reference-free, and inside the value -/
  oks : ∀ p ∈ items, PartOk b.ctx width b.ty p
  /-- part atoms evaluate to `vs` -/
  values : (items.map (·.2)).mapM (Atom.eval width b.inv.state.cells) = some vs
  /-- current Flat state matches `L` -/
  now : b.At L fst
  /-- allocator grew from `b.inv.alloc` to `mid` -/
  grows : Alloc.Grows b.inv.alloc mid
  /-- `partWrite` lowered all items to `codes` -/
  lowered : items.mapM (partWrite b.inv.scope b.addr b.offset) mid = .ok (codes, after)

/-- The code of the parts of a value, one after another, writes each part's encoding over the
bytes so far. -/
private theorem parts_written {b : Building width} (ok : b.Ok) (w : PartsWrite width b) :
    ∃ bytes,
      writeParts width (homeOf := homeIn b.inv.run b.inv.scope) ((w.items.map (·.1)).zip w.vs) w.L =
          some bytes ∧
        ∃ fst' charged,
          BuildRun b (seqs w.codes) w.fst fst' charged w.mid.work w.after.work bytes := by
  cases hItems : w.items with
  | nil =>
    have values := w.values
    have lowered := w.lowered
    rw [hItems] at values lowered
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at values
    obtain ⟨hCodes, hAfter⟩ := M.pure_ok.1 (by simpa only [List.mapM_nil] using lowered)
    rw [← hCodes, ← hAfter]
    exact ⟨w.L, by simp [← values, writeParts], w.fst, 0, Nat.le_refl _, Reaches.skip w.fst, w.now⟩
  | cons p items =>
    have values := w.values
    have lowered := w.lowered
    rw [hItems] at values lowered
    simp only [List.mapM_cons] at lowered
    obtain ⟨rHead, stepHead⟩ := BindStep.of_bind lowered
    obtain ⟨rTail, stepTail⟩ := BindStep.of_bind stepHead.next
    obtain ⟨hCodes, hAfter⟩ := M.pure_ok.1 stepTail.next
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at values
    obtain ⟨v, hv, hRest⟩ := values
    obtain ⟨vs', hvs, hVsEq⟩ := hRest
    obtain ⟨bs₁, enc₁, hRun₁⟩ :=
      part_written
        ⟨b, p, v, w.L, w.fst, w.mid, rHead.mid, rHead.val, ok, w.oks p (by simp [hItems]), hv,
          w.now, w.grows, stepHead.first⟩
    obtain ⟨fst₀, c₁, r₁⟩ := hRun₁
    have hGrowsPart : Grows (partWrite b.inv.scope b.addr b.offset p) := by
      unfold partWrite
      grows
    have hGrowsTail := w.grows.trans (hGrowsPart _ _ _ stepHead.first)
    have hOksTail : ∀ q ∈ items, PartOk b.ctx width b.ty q := fun q hq =>
      w.oks q (by simp [hItems, hq])
    obtain ⟨bytes, hWritten, _⟩ :=
      parts_written ok
        ⟨items, vs', Bytes.overlay w.L p.1.2 bs₁, fst₀, rHead.mid, rTail.mid, rTail.val, hOksTail,
          hvs, r₁.atBytes, hGrowsTail, stepTail.first⟩
    refine ⟨bytes, by simp [← hVsEq, writeParts, enc₁, hWritten], ?_⟩
    rw [← hCodes, ← hAfter]
    refine
      BuildRun.seqs_append (xs := [rHead.val]) (ys := rTail.val) ⟨fst₀, c₁, r₁⟩ fun fst₁ hAt₁ => ?_
    obtain ⟨bytes', hWritten', hRun₂⟩ :=
      parts_written ok
        ⟨items, vs', Bytes.overlay w.L p.1.2 bs₁, fst₁, rHead.mid, rTail.mid, rTail.val, hOksTail,
          hvs, hAt₁, hGrowsTail, stepTail.first⟩
    rw [hWritten] at hWritten'
    cases hWritten'
    exact hRun₂
termination_by w.items.length
decreasing_by all_goals simp [hItems]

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
private abbrev tickBuilding {width : Width} (b : ExpSimCtx width) (ty : Ty) (a o : Nat) :
    Building width :=
  ⟨⟨b.run, b.low.scope, b.low.before, b.state.tick,
      { b.flatState with cost := b.flatState.cost + 1 }⟩,
    ty, a, o, b.chk.ctx⟩

/-- Memory-branch outcome of `Before.built`: after the initial tick, `rest` runs as a `BuildRun`
producing the encoded bytes of `v`. -/
private abbrev BuiltMemGoal {width : Width} (b : ExpSimCtx width) (ty : Ty) (v : Val) (a o : Nat) :
    Prop :=
  ∃ rest,
    b.low.code = .seq (.tick 1) rest ∧
      ∃ bytes,
        Ty.encodeIn width (homeIn b.run b.low.scope) ty v = some bytes ∧
          ∃ fst' charged,
            BuildRun (tickBuilding b ty a o) rest { b.flatState with cost := b.flatState.cost + 1 }
              fst' charged 0 b.low.after.work bytes

/-- Type, unit-value, and non-memory-destination obligations for `Before.built`. This is
proof-only evidence. -/
private structure BuildHead {width : Width} (c : BeforeCtx width) (ty : Ty) (v : Val) : Prop where
  /-- checked type matches `some ty` -/
  chkTy : c.chk.ty = some ty
  /-- a `unit` type forces the Core value to be `.unit` -/
  unitImp : ty = .unit → v = .unit
  /-- non-memory destinations are `.none` and emit only `.tick 1` -/
  nonMem : (∀ a o, c.low.dest ≠ .mem a o) → c.low.dest = .none ∧ c.low.code = .tick 1

/-- A term that builds its value in memory finishes with it: with no destination its code is
the tick, and at a destination in memory its code after the tick leaves the value's encoding over
the destination's bytes and changes nothing else but temporaries. -/
private theorem Before.built {c : BeforeCtx width} {ty : Ty} {v : Val}
    (before : Before c.run c.low c.chk c.exp c.state c.flatState) (head : BuildHead c ty v)
    (hMem :
      ∀ a o,
        c.low.dest = .mem a o →
          (tickBuilding ⟨c.run, c.low, c.chk, c.state, c.flatState⟩ ty a o).Ok →
          BuiltMemGoal ⟨c.run, c.low, c.chk, c.state, c.flatState⟩ ty v a o) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.flatState
        ⟨.normal v, c.state.tick⟩ (Flat.exec c.run.flat fuel c.low.code c.flatState) := by
  have start := Before.start before head.chkTy
  have ready :
    StoreReady c.run c.low.scope c.low.before c.state.tick
      { c.flatState with cost := c.flatState.cost + 1 } ty c.low.dest :=
    ⟨start.inv, start.dest,
      Nat.le_trans
        (lowerExp_grows c.exp c.low.scope c.low.dest c.low.before c.low.code c.low.after
            before.lowered).size
        start.fits⟩
  have hStored :
    ∃ fst' charged,
      charged ≤ c.low.after.work ∧
        Reaches c.run.flat c.low.code c.flatState { fst' with cost := fst'.cost + charged } ∧
        Stored (homeIn c.run c.low.scope) c.low.before ty v
          { c.flatState with cost := c.flatState.cost + 1 } fst' c.low.dest := by
    by_cases isMem : ∃ a o, c.low.dest = .mem a o
    · obtain ⟨a, o, hd⟩ := isMem
      rw [hd] at ready ⊢
      obtain ⟨rest, hCodeEq, hRest⟩ := hMem a o hd ⟨ready, before.agrees⟩
      obtain ⟨bytes, hEnc, hRun⟩ := hRest
      obtain ⟨fst', charged, hBuilt⟩ := hRun
      refine
        ⟨fst', charged, by simpa using hBuilt.workLe, by
          rw [hCodeEq]
          exact (Reaches.tick c.flatState 1).seq hBuilt.reach, bytes, hEnc, ?_⟩
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
      · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (hBuilt.atBytes.1.trans zero)
        simpa [writeBytes_nil] using hBuilt.atBytes.2
      · rw [effectiveAddr_ofNat (ready.dest.noWrap a o rfl pos) rfl]
        exact hBuilt.atBytes.2
    · have notMem : ∀ a o, c.low.dest ≠ .mem a o := fun a o h => isMem ⟨a, o, h⟩
      rw [(head.nonMem notMem).1, (head.nonMem notMem).2]
      exact
        ⟨{ c.flatState with cost := c.flatState.cost + 1 }, 0, Nat.zero_le _,
          Reaches.tick c.flatState 1, OnlyFresh.refl _ _⟩
  obtain ⟨fst', charged, hStep⟩ := hStored
  obtain ⟨fuel, ran⟩ := hStep.2.1
  have finish :=
    (stored_finish ready hStep.2.2 head.unitImp).charge (d := charged)
      (by
        simpa [hStep.2.2.cost, State.tick] using
          charge_le before.inv.cost (Nat.le_trans hStep.1 before.workFits))
  refine ⟨fuel, ?_⟩
  rw [ran, head.chkTy]
  exact finish.restart rfl rfl

/-- Zero-filling the destination bytes reaches `Building.At` of zeros, shared by `mk_sim` and
`ctor_sim`. -/
private theorem zero_built {width : Width} {b : Building width} (ok : b.Ok) {zero : Flat.Stmt}
    {a₃ : Alloc}
    (zeroOk :
      zeroBytes width.bytes (b.ty.size width) b.addr b.offset b.inv.alloc = .ok (zero, a₃)) :
    ∃ fst₂ c₂,
      BuildRun b zero b.inv.flatState fst₂ c₂ 0 a₃.work (Layout.zeros (b.ty.size width)) := by
  obtain ⟨fst₂, c₂, hZero⟩ :=
    zeroBytes_reaches (ctx := b.inv.run.flat) zeroOk
      ⟨width.valid, ok.1.dest.reads b.addr (by simp [destReads]), fun pos =>
        (DestOk.room ok.1 pos).1, by
        rcases Nat.eq_zero_or_pos (b.ty.size width) with zero | pos
        · simp [zero, Memory.writable]
        · exact (DestOk.room ok.1 pos).2⟩
  have hG := (grows_zeroBytes width.bytes (b.ty.size width) b.addr b.offset _ _ _ zeroOk).work
  have hLe := hZero.workFits
  exact
    ⟨fst₂, c₂, by omega, hZero.reaches, by
      simpa [Layout.zeros, Building.At, Building.base] using hZero.fresh⟩

/-- Type-and-offset part list of a structure value. -/
private def structParts (width : Width) (fields : TyList) : List (Ty × Nat) :=
  fields.toList.zip (fields.fieldOffsets width)

/-- Type-and-offset part list of an array value. -/
private def arrParts (width : Width) (elem : Ty) (n : Nat) : List (Ty × Nat) :=
  (List.range n).map fun i => (elem, i * elem.size width)

/-- Parameters for building a structure or array into memory in `mk_sim`. This is data. -/
private structure MkBuildCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- constructed aggregate type -/
  ty : Ty
  /-- argument atoms -/
  args : List Atom
  /-- evaluated argument values -/
  vs : List Val
  /-- destination base slot -/
  addr : Nat
  /-- destination offset -/
  off : Nat

/-- Verified part-list properties for a structure or array construction: matching length, per-part
`PartOk`, and agreement of `writeParts` with `Ty.encodeIn`. This is proof-only evidence. -/
private structure MkPartsOk {width : Width} (m : MkBuildCtx width) (ty : Ty)
    (parts : List (Ty × Nat)) : Prop where
  /-- part list matches argument list length -/
  len : parts.length = m.args.length
  /-- every part is well-typed, reference-free, and in bounds -/
  partOk : ∀ p ∈ parts.zip m.args, PartOk m.base.chk.ctx width ty p
  /-- overlaying all encoded parts over zeros equals `Ty.encodeIn` -/
  encode :
    ∀ L',
      writeParts width (homeIn m.base.run m.base.low.scope) (parts.zip m.vs)
            (Layout.zeros (ty.size width)) =
          some L' →
        Ty.encodeIn width (homeIn m.base.run m.base.low.scope) ty (.agg m.vs) = some L'

/-- Verifies the part length, `PartOk`, and encoding obligations for a structure construction. -/
private theorem mk_parts_struct {m : MkBuildCtx width} {fields : TyList} {linear : Bool}
    (noRef : Lower.Ty.holdsRef (.struct fields linear) = false)
    (checked : Check.checkArgs m.base.chk.ctx fields.toList m.args = .ok ())
    (vsLen : m.vs.length = m.args.length) :
    MkPartsOk m (.struct fields linear) (structParts width fields) := by
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  refine
    ⟨by simpa [structParts, TyList.fieldOffsets, fieldOffsets_length] using tysLen, fun p hp => ?_,
      fun L' write => ?_⟩
  · have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
    have hp₁ := (List.of_mem_zip hp).1
    simp only [structParts, TyList.fieldOffsets] at hp₁ typedP
    rw [← List.zip_map_left, List.map_fst_zip (by simp [fieldOffsets_length])] at typedP
    exact
      ⟨tysOk _ typedP,
        Borrow.NoAlias.holdsRef_fields_false (by simpa [Lower.Ty.holdsRef] using noRef) _
          (List.of_mem_zip hp₁).1,
        Nat.le_trans (fields_inside width fields 0 _ hp₁)
          (Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))⟩
  · simp only [structParts, TyList.fieldOffsets] at write
    obtain ⟨bytes, enc, rfl⟩ :=
      writeParts_fields fields m.vs 0 _ L'
        (by simpa [fieldOffsets_length] using vsLen.trans tysLen.symm)
        (by
          simpa [Layout.zeros, Ty.size, Ty.shape, Layout.structShape] using
            Layout.roundUp_ge _ _ (Layout.maxAlign_pos _))
        (fun i h _ _ => by simp [Layout.zeros]) write
    simp [Ty.encodeIn, enc, Bytes.overlay, Layout.zeros, List.drop_replicate, Ty.size, Ty.shape]

/-- Verifies the part length, `PartOk`, and encoding obligations for an array construction. -/
private theorem mk_parts_arr {m : MkBuildCtx width} {elem : Ty} {n : Nat}
    (noRef : Lower.Ty.holdsRef (.arr elem n) = false)
    (checked : Check.checkArgs m.base.chk.ctx (List.replicate n elem) m.args = .ok ())
    (vsLen : m.vs.length = m.args.length) : MkPartsOk m (.arr elem n) (arrParts width elem n) := by
  obtain ⟨tysLen, tysOk⟩ := Borrow.NoAlias.checkArgs_ok checked
  refine
    ⟨by simpa [arrParts, List.length_replicate] using tysLen, fun p hp => ?_, fun L' write => ?_⟩
  · have typedP := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
    rw [← List.zip_map_left] at typedP
    obtain ⟨⟨pt, poff⟩, arg⟩ := p
    obtain ⟨i, lt, hi⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    simp only [arrParts, List.map_map, Function.comp_def, List.map_const',
      List.length_range] at typedP
    have hMul :=
      Nat.mul_le_mul_right (elem.shape width).size
        (show i + 1 ≤ n by
          have := List.mem_range.1 lt
          omega)
    exact
      ⟨tysOk _ typedP, by simpa [Lower.Ty.holdsRef] using noRef, by
        simpa [Ty.size, Ty.shape, Nat.add_mul] using hMul⟩
  · have nLen : m.vs.length = n := by simpa [List.length_replicate] using vsLen.trans tysLen.symm
    obtain ⟨chunks, hch, rfl⟩ :=
      writeParts_elems (width := width) (elem := elem) m.vs 0
        (Layout.zeros ((Ty.arr elem n).size width)) L'
        (by simp [Layout.zeros, Ty.size, Ty.shape, nLen]) (fun i h _ _ => by simp [Layout.zeros])
        (by simpa [arrParts, nLen] using write)
    have flen := mapM_flatten_length (Ty.encodeIn_length width _ elem) m.vs chunks hch
    simp [Ty.encodeIn, nLen, hch, Bytes.overlay, Layout.zeros, List.drop_replicate, flen, Ty.size,
      Ty.shape]

/-- Evaluates a `pure` bind directly into its continuation. -/
private theorem pure_bind_eq {α β : Type} {x : α} {f : α → M β} {alloc : Alloc} :
    (pure x >>= f) alloc = f x alloc :=
  rfl

/-- Shared memory-building step for `mk_build_mem` once the aggregate's parts are verified. -/
private theorem mk_build_mem_parts {m : MkBuildCtx width} {parts : List (Ty × Nat)}
    (ok : (tickBuilding m.base m.ty m.addr m.off).Ok)
    (values : m.args.mapM (Atom.eval width m.base.state.cells) = some m.vs)
    (hP : MkPartsOk m m.ty parts)
    (lowered :
      (do
            let zero ←
              zeroBytes m.base.low.scope.width.bytes (m.ty.size m.base.low.scope.width) m.addr m.off
            let writes ← (parts.zip m.args).mapM (partWrite m.base.low.scope m.addr m.off)
            pure (seqs (.tick 1 :: zero :: writes)))
          m.base.low.before =
        .ok (m.base.low.code, m.base.low.after)) :
    BuiltMemGoal m.base m.ty (.agg m.vs) m.addr m.off := by
  have scopeWidth : m.base.low.scope.width = width := ok.1.inv.scopeWidth
  obtain ⟨rZero, sZero⟩ := BindStep.of_bind lowered
  obtain ⟨rWr, sWr⟩ := BindStep.of_bind sZero.next
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sWr.next
  have zeroOk := sZero.first
  rw [scopeWidth] at zeroOk
  have writesOk := sWr.first
  rw [hAfter] at writesOk
  have hZero := zero_built ok zeroOk
  have hLenParts := hP.len
  have ⟨fst₀, _, rZero₀⟩ := hZero
  obtain ⟨bytes, hWrite, _⟩ :=
    parts_written ok
      ⟨parts.zip m.args, m.vs, Layout.zeros (m.ty.size width), fst₀, rZero.mid, m.base.low.after,
        rWr.val, hP.partOk, by
        rw [List.map_snd_zip (by omega)]
        exact values, rZero₀.atBytes, grows_zeroBytes width.bytes _ m.addr m.off _ _ _ zeroOk,
        writesOk⟩
  rw [List.map_fst_zip (by omega)] at hWrite
  refine
    ⟨seqs (rZero.val :: rWr.val), by
      rw [← hCode]
      rfl, bytes, hP.encode bytes hWrite,
      BuildRun.seqs_append (xs := [rZero.val]) (ys := rWr.val) hZero fun fst₁ hAt₁ => ?_⟩
  obtain ⟨bytes', hWrite₂, hRun₂⟩ :=
    parts_written ok
      ⟨parts.zip m.args, m.vs, Layout.zeros (m.ty.size width), fst₁, rZero.mid, m.base.low.after,
        rWr.val, hP.partOk, by
        rw [List.map_snd_zip (by omega)]
        exact values, hAt₁, grows_zeroBytes width.bytes _ m.addr m.off _ _ _ zeroOk, writesOk⟩
  rw [List.map_fst_zip (by omega)] at hWrite₂
  rw [hWrite] at hWrite₂
  cases hWrite₂
  exact hRun₂

/-- Builds the memory-destination outcome for a structure or array construction via `zero_built`
and `parts_written`. -/
private theorem mk_build_mem {m : MkBuildCtx width}
    (ok : (tickBuilding m.base m.ty m.addr m.off).Ok)
    (typed : Check.typeOf m.base.chk.ctx (.mk m.ty m.args) = .ok m.base.chk.ty)
    (values : m.args.mapM (Atom.eval width m.base.state.cells) = some m.vs)
    (lowered :
      lowerMk m.base.low.scope m.ty m.args (.mem m.addr m.off) m.base.low.before =
        .ok (m.base.low.code, m.base.low.after)) :
    BuiltMemGoal m.base m.ty (.agg m.vs) m.addr m.off := by
  have scopeWidth : m.base.low.scope.width = width := ok.1.inv.scopeWidth
  have vsLen : m.vs.length = m.args.length := mapM_length values
  have hTyped := typed_mk typed
  have noRef := hTyped.2.1
  obtain ⟨tys, checked, hShape⟩ := hTyped.2.2
  rcases hShape with ⟨fields, hRest⟩ | ⟨elem, hRest⟩
  · obtain ⟨linear, hTyEq, rfl⟩ := hRest
    have hP : MkPartsOk m m.ty (structParts width fields) := by
      rw [hTyEq]
      exact mk_parts_struct (by rwa [← hTyEq]) checked vsLen
    refine mk_build_mem_parts ok values hP ?_
    rw [hTyEq] at lowered
    simp only [lowerMk, memDest, pure_bind_eq] at lowered
    split at lowered
    · simp [M.bind_ok] at lowered
    unfold partWrite
    simpa only [hTyEq, structParts, scopeWidth, List.cons_append, List.nil_append] using lowered
  · obtain ⟨n, hTyEq, rfl⟩ := hRest
    have hP : MkPartsOk m m.ty (arrParts width elem n) := by
      rw [hTyEq]
      exact mk_parts_arr (by rwa [← hTyEq]) checked vsLen
    refine mk_build_mem_parts ok values hP ?_
    rw [hTyEq] at lowered
    simp only [lowerMk, memDest, pure_bind_eq] at lowered
    split at lowered
    · simp [M.bind_ok] at lowered
    unfold partWrite
    simpa only [hTyEq, arrParts, scopeWidth, List.cons_append, List.nil_append] using lowered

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
    rcases hShape with ⟨_, hR⟩ | ⟨_, hR⟩
    · obtain ⟨_, rfl, _⟩ := hR
      simp
    · obtain ⟨_, rfl, _⟩ := hR
      simp
  refine
    Before.built (c := ⟨run, low, chk, .mk ty args, st, fst⟩) before
      ⟨hTyped.1, hUnit, fun notMem => notMem_tick notMem lowered⟩ fun a o hd ok => ?_
  have hLoweredMem := before.lowered
  simp only [lowerExp_mk] at hLoweredMem
  rw [show low.dest = .mem a o from hd] at hLoweredMem
  exact
    mk_build_mem (m := ⟨⟨run, low, chk, st, fst⟩, ty, args, vs, a, o⟩) ok before.typed values
      hLoweredMem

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

/-- Context for lowering and simulating an enum constructor into a memory destination. This is
data. -/
private structure CtorCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- enum payload type list -/
  payloads : TyList
  /-- enum linearity flag -/
  linear : Bool
  /-- constructor tag -/
  tag : Nat
  /-- payload atom -/
  payload : Atom
  /-- payload type for `tag` -/
  pty : Ty
  /-- destination base slot -/
  addr : Nat
  /-- destination offset -/
  off : Nat

/-- Unpacked `lowerCtor` pieces and proofs for a memory destination. This is a mix of data and
proof obligations. -/
private structure CtorLower {width : Width} (c : CtorCtx width) where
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
  tagFits : c.tag < 2 ^ width.bits
  /-- zero-fill lowered to `zero` -/
  zeroOk :
    zeroBytes width.bytes ((Ty.enum c.payloads c.linear).size width) c.addr c.off
        c.base.low.before =
      .ok (zero, a₃)
  /-- tag access width equals `width.bytes` -/
  tagBytes : tagW.bytes = width.bytes
  /-- payload atom lowered -/
  srcOk : ∃ aty, atomSrc c.base.low.scope c.payload a₃ = .ok ((srcCode, src, aty), a₅)
  /-- payload copy lowered -/
  copyOk :
    copy c.base.low.scope.width c.pty src
        (.mem c.addr
          (c.off +
            Layout.payloadOffset c.base.low.scope.width (c.payloads.shapes c.base.low.scope.width)))
        a₅ =
      .ok (write, c.base.low.after)
  /-- overall lowered statement -/
  codeEq :
    c.base.low.code =
      seqs [.tick 1, zero, .store tagW (.slot c.addr) c.off (.imm c.tag), srcCode, write]

/-- Unpacks `lowerCtor` on a memory destination into `CtorLower`. -/
private theorem ctor_lower_split {c : CtorCtx width} (scopeWidth : c.base.low.scope.width = width)
    (hpty : c.payloads.get? c.tag = some c.pty)
    (lowered :
      lowerCtor c.base.low.scope (.enum c.payloads c.linear) c.tag c.payload (.mem c.addr c.off)
          c.base.low.before =
        .ok (c.base.low.code, c.base.low.after)) :
    Nonempty (CtorLower c) := by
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
    have tagLtBits : c.tag < 2 ^ width.bits := by
      rcases width.valid with hw | hw <;> simp [hw] at tagFits ⊢ <;> omega
    exact
      ⟨⟨rZero.val, rZero.mid, rTag.val, rSrc.val.1, rSrc.val.2.1, rSrc.mid, rWr.val, tagLtBits,
          zeroOk, tagBytes', ⟨_, srcOk⟩, copyOk, hCode.symm⟩⟩

/-- Zero-filling the enum destination and storing its tag word reaches `Building.At` with the tag
overlaid at offset 0. -/
private theorem ctor_write_tag {c : CtorCtx width}
    (ok : (tickBuilding c.base (.enum c.payloads c.linear) c.addr c.off).Ok)
    (hpty : c.payloads.get? c.tag = some c.pty) (d : CtorLower c) :
    ∃ fst' charged,
      BuildRun (tickBuilding c.base (.enum c.payloads c.linear) c.addr c.off)
        (seqs [d.zero, .store d.tagW (.slot c.addr) c.off (.imm c.tag)])
        { c.base.flatState with cost := c.base.flatState.cost + 1 } fst' charged 0 d.a₃.work
        (Bytes.overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
          (Memory.natBytes c.tag width.bytes)) := by
  obtain ⟨payAfter, payInside⟩ := enum_payload_inside width (linear := c.linear) hpty
  have hPos : 0 < (Ty.enum c.payloads c.linear).size width := by
    have := _root_.Millipede.Core.Width.bytes_pos width
    omega
  obtain ⟨fits, writable⟩ := DestOk.room ok.1 hPos
  dsimp only [tickBuilding] at fits writable
  obtain ⟨fst₂, c₂, hZero⟩ := zero_built ok d.zeroOk
  have fresh₂ := hZero.atBytes.2
  have store :=
    Reaches.store (ctx := c.base.run.flat) (st := fst₂) (width := d.tagW) (base := .slot c.addr)
      (offset := c.off) (src := .imm c.tag)
      (effectiveAddr_ofNat (base := (c.base.flatState.frame.slots c.addr).toNat)
        (by rcases width.valid with hw | hw <;> simp [hw] at fits ⊢ <;> omega)
        (by
          have hSlot := fresh₂.slots c.addr (ok.1.dest.reads c.addr (by simp [destReads]))
          simp [Flat.Operand.eval, hSlot]))
      (by
        rw [fresh₂.mem, writable_writeBytes, d.tagBytes]
        exact writable_within (start := 0) (len := width.bytes) writable (by omega))
  have hTagLen :
    0 + (Memory.natBytes c.tag width.bytes).length ≤
      (Layout.zeros ((Ty.enum c.payloads c.linear).size width)).length := by
    simp [Layout.zeros]
    omega
  exact
    ⟨_, c₂, hZero.workLe, Reaches.seqs_cons (ss := [_]) hZero.reach (store.addCost c₂), by
      rw [Bytes.overlay_length hTagLen]
      simp [Layout.zeros], fresh₂.slots, fresh₂.dataAddr, by
      simpa [Building.base, Memory.writeNat, d.tagBytes, Operand.eval_imm, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt d.tagFits, fresh₂.mem] using
        Bytes.writeBytes_overlay c.base.flatState.mem
          ((c.base.flatState.frame.slots c.addr).toNat + c.off) 0
          (Layout.zeros ((Ty.enum c.payloads c.linear).size width))
          (Memory.natBytes c.tag width.bytes) hTagLen,
      fresh₂.world, fresh₂.cost⟩

/-- Shows that overlaying the enum tag and payload bytes over zeros equals `Ty.encodeIn`. -/
private theorem ctor_enum_encode {c : CtorCtx width} {val : Val} {bytes : List UInt8}
    (tagFits : c.tag < 2 ^ width.bits) (getTag : c.payloads.get? c.tag = some c.pty)
    (hEncPay : Ty.encodeIn width (homeIn c.base.run c.base.low.scope) c.pty val = some bytes) :
    Ty.encodeIn width (homeIn c.base.run c.base.low.scope) (.enum c.payloads c.linear)
        (.enum c.tag val) =
      some
        (Bytes.overlay
          (Bytes.overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
            (Memory.natBytes c.tag width.bytes))
          (Layout.payloadOffset width (c.payloads.shapes width)) bytes) := by
  obtain ⟨payAfter, payInside⟩ := enum_payload_inside width (linear := c.linear) getTag
  have blen := Ty.encodeIn_length width _ c.pty val bytes hEncPay
  have ov :=
    Bytes.overlay_overlay (L := Layout.zeros ((Ty.enum c.payloads c.linear).size width)) (off := 0)
      (gap := 0) (b := Memory.natBytes c.tag width.bytes) (c := bytes) (gap' :=
      Layout.payloadOffset width (c.payloads.shapes width) - width.bytes)
      (by
        simp [Layout.zeros]
        omega)
      (fun i h _ _ => by simp [Layout.zeros])
  simp only [Nat.zero_add, Memory.natBytes_length,
    show
        width.bytes + (Layout.payloadOffset width (c.payloads.shapes width) - width.bytes) =
          Layout.payloadOffset width (c.payloads.shapes width)
        by omega] at ov
  rw [ov]
  simp [Ty.encodeIn, tagFits, encodeAtIn_eq, getTag, hEncPay, Layout.enumBytes, Ty.size, Ty.shape,
    Bytes.overlay, Layout.zeros, List.drop_replicate, Nat.sub_sub,
    show
        width.bytes +
            (Layout.payloadOffset width (c.payloads.shapes width) - width.bytes + bytes.length) =
          Layout.payloadOffset width (c.payloads.shapes width) + bytes.length
        by omega]

/-- Type-checking obligations for the enum constructor payload in `ctor_write_mem`. This is
proof-only evidence. -/
private structure CtorTyOk {width : Width} (c : CtorCtx width) : Prop where
  /-- constructor tag selects payload type `c.pty` -/
  payloadTy : c.payloads.get? c.tag = some c.pty
  /-- the enum type holds no references -/
  noRef : Lower.Ty.holdsRef (.enum c.payloads c.linear) = false
  /-- the payload atom checks at `c.pty` -/
  atomTy : Check.atomTy c.base.chk.ctx c.payload = .ok c.pty

/-- Completes the memory-writing branch of `ctor_sim` given an unpacked `CtorLower`. -/
private theorem ctor_write_mem {c : CtorCtx width} {val : Val}
    (ok : (tickBuilding c.base (.enum c.payloads c.linear) c.addr c.off).Ok) (tyOk : CtorTyOk c)
    (value : c.payload.eval width c.base.state.cells = some val) (d : CtorLower c) :
    BuiltMemGoal c.base (.enum c.payloads c.linear) (.enum c.tag val) c.addr c.off := by
  have scopeWidth : c.base.low.scope.width = width := ok.1.inv.scopeWidth
  have payInside := (enum_payload_inside width (linear := c.linear) tyOk.payloadTy).2
  have hTag := ctor_write_tag ok tyOk.payloadTy d
  obtain ⟨_, hSrcOk⟩ := d.srcOk
  have ⟨fst₀, _, rTag₀⟩ := hTag
  let mkPart (fst₁ : Flat.State width.bits)
    (hAt₁ :
      (tickBuilding c.base (.enum c.payloads c.linear) c.addr c.off).At
        (Bytes.overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
          (Memory.natBytes c.tag width.bytes))
        fst₁) :
    PartStep width :=
    ⟨tickBuilding c.base (.enum c.payloads c.linear) c.addr c.off,
      ((c.pty,
          Layout.payloadOffset c.base.low.scope.width (c.payloads.shapes c.base.low.scope.width)),
        c.payload),
      val,
      Bytes.overlay (Layout.zeros ((Ty.enum c.payloads c.linear).size width)) 0
        (Memory.natBytes c.tag width.bytes),
      fst₁, d.a₃, c.base.low.after, .seq d.srcCode d.write, ok,
      ⟨tyOk.atomTy,
        Borrow.NoAlias.holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using tyOk.noRef)
          tyOk.payloadTy,
        by simpa only [scopeWidth] using payInside⟩,
      value, hAt₁,
      grows_zeroBytes width.bytes ((Ty.enum c.payloads c.linear).size width) c.addr c.off _ _ _
        d.zeroOk,
      by
      simp only [partWrite, M.bind_ok, M.pure_ok]
      exact ⟨_, _, hSrcOk, _, _, d.copyOk, rfl, rfl⟩⟩
  obtain ⟨bs, hEncPay, _⟩ := part_written (mkPart fst₀ rTag₀.atBytes)
  have hEnc := ctor_enum_encode d.tagFits tyOk.payloadTy hEncPay
  have hPayEq :
    Layout.payloadOffset c.base.low.scope.width (c.payloads.shapes c.base.low.scope.width) =
      Layout.payloadOffset width (c.payloads.shapes width) := by
    rw [scopeWidth]
  rw [← hPayEq] at hEnc
  refine
    ⟨seqs [d.zero, .store d.tagW (.slot c.addr) c.off (.imm c.tag), d.srcCode, d.write], by
      rw [d.codeEq]
      rfl, _, hEnc, BuildRun.seqs_append (ys := [d.srcCode, d.write]) hTag fun fst₁ hAt₁ => ?_⟩
  obtain ⟨bs', hEncPay', hRun'⟩ := part_written (mkPart fst₁ hAt₁)
  rw [hEncPay] at hEncPay'
  cases hEncPay'
  exact hRun'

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
    Before.built (c := ⟨run, low, chk, .ctor (.enum payloads linear) tag payload, st, fst⟩) before
      ⟨hTyped.1, by simp, fun notMem => notMem_tick notMem lowered⟩ fun a o hd ok => ?_
  have hLoweredMem := before.lowered
  simp only [lowerExp_ctor] at hLoweredMem
  rw [show low.dest = .mem a o from hd] at hLoweredMem
  let c : CtorCtx width := ⟨⟨run, low, chk, st, fst⟩, payloads, linear, tag, payload, pty, a, o⟩
  obtain ⟨d⟩ := ctor_lower_split (c := c) before.inv.scopeWidth hRest.1 hLoweredMem
  exact ctor_write_mem ok ⟨hRest.1, hTyped.2.1, hRest.2⟩ value d

end Millipede.Lower.Sim
