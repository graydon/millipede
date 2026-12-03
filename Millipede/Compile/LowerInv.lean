module

public import Millipede.Compile.LowerProof
public import Millipede.Core.WfSound

@[expose] public section

/-!
# Invariants and hypotheses of the memory refinement

This module defines what the refinement theorem of `lower` is stated with. Every variable has a
static location `Loc` and, at run time, the absolute address of its value and possibly a hole,
which the structure `SI` records. A hole is the place that a variable has lent with `&mut`. The
lender is outside the borrow's block, so it is read-only while the hole exists. The theorem uses
four kinds of hypothesis:

* The layout `Lay bp n varTypes ρ S W` says that the variables' slots lie below the watermark `n` and are
  pairwise disjoint, that an owned variable's value is its slot, that a referenced value lies below
  `bp + n` and away from every reference slot, and that the storage of a writable variable overlaps
  no other variable's storage except inside that variable's hole. `HoleOK` records that a place of
  the lender whose path does not overlap the lent path is outside the hole.
* The representation `MEnvRel h bp env ρ S` says that the bytes at each variable's address
  represent its value, except inside its hole, and that each reference slot holds its address.
  Inside the hole the lent place lives on as the borrow binder's storage, and the lender's value
  there is stale until the borrow ends, which the borrow checker makes unobservable.
* The restraint `Exp.Restr e W` is the block rule as the lowering needs it. `W` marks the
  variables that `e` may write; a `let`'s bound term, a loop, a borrow body and a callee may not
  write variables bound outside them, and a `&` binder is never written. `Exp.check` implies it.
* The lawfulness `Exp.Lawful e` says that the building blocks of the term agree with the layouts.
  A lens reads and splices the field's bytes at `lensOff`, and its target's shape is the field's
  shape, so distinct fields are disjoint storage. A constructor's value is represented by any bytes
  that hold its arguments at its plan's offsets, and a split's tag test and payloads match the sum
  layout. `compile` refuses a building block without a certificate.

A run may access only the reachable blocks, the live ones and the lent ones, and
`LiveS bl free varTypes S` says that each piece of every variable's storage lies in one reachable
block of `bl` and outside the running block's free part, the
addresses from the watermark `free` to the block's end. A destination is a region away from every slot and every
value. The proof method is described in
doc/design/compiler.md.
-/

namespace Millipede.Flat

/-! ## Run-time knowledge of the variables -/

/-- The storage `[a, a + len)` of a place lent with `&mut`, which is a hole in the lender's value,
and the place's path. -/
structure Hole where
  a : Nat
  len : Nat
  path : List Sel

/-- What the refinement knows of a variable at run time: the address of its value, the lent place
while it is lent with `&mut`, and the extent of a slice view. A slice view is a pointer at the
machine, so only its first `e` bytes, its first `len` elements, are its storage, and the
rest of its nominal `Slots` layout belongs to others. -/
structure SI where
  A : Nat
  hole : Option Hole := none
  ext : Option Nat := none
  /-- For a reference to the pair of elements `p[i], p[j]` borrowed together, `some (f, A2)` says
  that the value's bytes from `f` on, its second component, live at `A2`, and its first `f` bytes
  at `A`. -/
  snd : Option (Nat × Nat) := none

instance : Inhabited SI := ⟨⟨0, none, none, none⟩⟩

/-- The bytes of a variable's storage, out of `n` nominal ones: all of them, or its extent. -/
def SI.lim (s : SI) (n : Nat) : Nat :=
  match s.ext with
  | none => n
  | some e => min e n


theorem SI.lim_le (s : SI) (n : Nat) : s.lim n ≤ n := by
  unfold SI.lim; split <;> omega

@[simp] theorem SI.lim_mk_none (A : Nat) (H : Option Hole) (P : Option (Nat × Nat)) (n : Nat) :
    (SI.mk A H none P).lim n = n := rfl

/-- The bytes of the storage of a variable of type `t`. -/
def SI.sz (s : SI) (t : Ty) : Nat := s.lim t.size

theorem SI.sz_le (s : SI) (t : Ty) : s.sz t ≤ t.size := s.lim_le t.size

theorem SI.sz_none {s : SI} (h : s.ext = none) (t : Ty) : s.sz t = t.size := by
  simp [SI.sz, SI.lim, h]

@[simp] theorem SI.sz_mk_none (A : Nat) (H : Option Hole) (P : Option (Nat × Nat)) (t : Ty) :
    (SI.mk A H none P).sz t = t.size := rfl

/-- The address of byte `k` of a variable's value: `A + k`, except for a reference to the pair
`p[i], p[j]` with `snd = some (f, A2)`, whose bytes from `f` on live at `A2`. -/
def SI.at (s : SI) (k : Nat) : Nat :=
  match s.snd with
  | none => s.A + k
  | some (f, A2) => if k < f then s.A + k else A2 + (k - f)

theorem SI.at_none {s : SI} (h : s.snd = none) (k : Nat) : s.at k = s.A + k := by
  simp [SI.at, h]

/-- A slice view's value with extent `e`, as a `Slots` value whose full cells are the viewed
elements. Its full cells are exactly its first `len`, which fill its first `e = len · size` bytes.
The statement goes through the type's `Data` instance only, so it means the same whatever the
element type is called where the view is used. -/
def ViewOK (t : Ty) (v : t.carrier) (e : Nat) : Prop :=
  ∃ (cnt len : Nat) (sh : Shape), t.data.shape = .slots cnt sh ∧ len ≤ cnt ∧ e = len * sh.size ∧
    Data.occs v = [some ((List.range cnt).map fun k => decide (k < len))]

/-- `x ∈ [a, a + len)`. -/
def InR (a len x : Nat) : Prop := a ≤ x ∧ x < a + len

instance (a len x : Nat) : Decidable (InR a len x) := inferInstanceAs (Decidable (_ ∧ _))

/-- `x` is in the variable's hole. -/
def SI.inHole (s : SI) (x : Nat) : Prop :=
  match s.hole with
  | none => False
  | some H => InR H.a H.len x

/-- `x` is in the storage of a variable of type `t`: it is the address of one of its bytes, or of
its extent for a view. -/
def SI.In (s : SI) (t : Ty) (x : Nat) : Prop := ∃ k, k < s.sz t ∧ s.at k = x

instance (s : SI) (t : Ty) (x : Nat) : Decidable (s.In t x) :=
  inferInstanceAs (Decidable (∃ k, k < s.sz t ∧ s.at k = x))

theorem SI.In_none {s : SI} (h : s.snd = none) {t : Ty} {x : Nat} :
    s.In t x ↔ InR s.A (s.sz t) x := by
  simp only [SI.In, SI.at_none h, InR]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hx; exact ⟨x - s.A, by omega, by omega⟩

@[simp] theorem SI.In_mk {A : Nat} {H : Option Hole} {E : Option Nat} {t : Ty} {x : Nat} :
    (SI.mk A H E none).In t x ↔ InR A ((SI.mk A H E none).sz t) x := SI.In_none rfl

theorem SI.In_at {s : SI} {t : Ty} {k : Nat} (hk : k < s.sz t) : s.In t (s.at k) := ⟨k, hk, rfl⟩

/-- The storage of a variable, both pieces for a pair reference, is away from `[a, a + len)`. -/
def SI.Out (s : SI) (t : Ty) (a len : Nat) : Prop :=
  match s.snd with
  | none => Disj a len s.A (s.sz t)
  | some (f, A2) => Disj a len s.A f ∧ Disj a len A2 (s.sz t - f)

theorem SI.Out_none {s : SI} (h : s.snd = none) {t : Ty} {a len : Nat} :
    s.Out t a len ↔ Disj a len s.A (s.sz t) := by
  simp [SI.Out, h]

@[simp] theorem SI.Out_mk {A : Nat} {H : Option Hole} {E : Option Nat} {t : Ty} {a len : Nat} :
    (SI.mk A H E none).Out t a len ↔ Disj a len A ((SI.mk A H E none).sz t) := Iff.rfl

theorem SI.Out.not_In {s : SI} {t : Ty} {a len x : Nat} (ho : s.Out t a len) (hx : InR a len x) :
    ¬ s.In t x := by
  rintro ⟨k, hk, rfl⟩
  unfold SI.Out at ho
  unfold SI.at at hx
  split at ho
  · rename_i hs; simp only [hs] at hx; unfold Disj at ho; unfold InR at hx; omega
  · rename_i f A2 hs
    simp only [hs] at hx
    split at hx
    · unfold Disj at ho; unfold InR at hx; omega
    · unfold Disj at ho; unfold InR at hx; omega

/-- The storage of a variable, both pieces for a pair reference, ends below `L`. -/
def SI.Below (s : SI) (t : Ty) (L : Nat) : Prop :=
  match s.snd with
  | none => s.A + s.sz t ≤ L
  | some (f, A2) => s.A + f ≤ L ∧ A2 + (s.sz t - f) ≤ L

theorem SI.Below.mono {s : SI} {t : Ty} {L L' : Nat} (h : s.Below t L) (hL : L ≤ L') :
    s.Below t L' := by
  unfold SI.Below at *; split at h <;> omega

theorem SI.Below.out {s : SI} {t : Ty} {L a len : Nat} (h : s.Below t L) (ha : L ≤ a) :
    s.Out t a len := by
  unfold SI.Below SI.Out Disj at *
  cases hs : s.snd with
  | none => simp only [hs] at h ⊢; omega
  | some p => obtain ⟨f, A2⟩ := p; simp only [hs] at h ⊢; omega

theorem SI.Below.lt {s : SI} {t : Ty} {L x : Nat} (h : s.Below t L) (hx : s.In t x) : x < L := by
  obtain ⟨k, hk, rfl⟩ := hx
  unfold SI.Below SI.at at *
  cases hs : s.snd with
  | none => simp only [hs] at h ⊢; omega
  | some p => obtain ⟨f, A2⟩ := p; simp only [hs] at h ⊢; split <;> omega

/-- Each piece of a variable's storage lies in one reachable block of `bl`, and every byte of it lies
below the watermark `free` or at or above the end of the running block, so outside the running
block's free part. Storage in the running block lies below the watermark, and storage in a caller's
block is apart from the running block. -/
def SI.Live (bl : Blocks) (free : Nat) (t : Ty) (s : SI) : Prop :=
  (match s.snd with
   | none => bl.Covers s.A (s.A + s.sz t)
   | some (f, A2) => bl.Covers s.A (s.A + f) ∧ bl.Covers A2 (A2 + (s.sz t - f))) ∧
  s.Out t free (bl.cur.base.toNat + bl.cur.size - free)

/-- Storage away from a range is away from every range inside it. -/
theorem SI.Out.sub {s : SI} {t : Ty} {a len a' len' : Nat} (h : s.Out t a len) (ha : a ≤ a')
    (hl : a' + len' ≤ a + len) : s.Out t a' len' := by
  unfold SI.Out Disj at *; split at h <;> omega

/-- Every variable's storage is live in `bl` and outside the running block's free part from `free`
on, as `SI.Live` says. -/
def LiveS (bl : Blocks) (free : Nat) : List Ty → List SI → Prop
  | t :: ts, s :: S => s.Live bl free t ∧ LiveS bl free ts S
  | _, _ => True

/-- A higher watermark keeps storage live and outside the free part. -/
theorem SI.Live.mono {bl : Blocks} {free free' : Nat} {t : Ty} {s : SI} (h : s.Live bl free t)
    (hf : free ≤ free') (hE : free' ≤ bl.cur.base.toNat + bl.cur.size) : s.Live bl free' t :=
  ⟨h.1, h.2.sub hf (by omega)⟩

/-- Liveness reads only the running, suspended and lent blocks. -/
theorem SI.Live.congr {b b' : Blocks} {free : Nat} {t : Ty} {s : SI} (hc : b'.cur = b.cur)
    (hs : b'.saved = b.saved) (hl : b'.lent = b.lent) (h : s.Live b free t) : s.Live b' free t := by
  refine ⟨?_, by rw [hc]; exact h.2⟩
  have h1 := h.1; split at h1
  · exact h1.congr hc hs hl
  · exact ⟨h1.1.congr hc hs hl, h1.2.congr hc hs hl⟩

/-- Storage at offset `o` of the running block, below the watermark, is live. -/
theorem SI.Live.own {bl : Blocks} {bp o n : Nat} {t : Ty} (hb : bl.cur.base.toNat = bp)
    (ho : o + t.size ≤ n) (hn : n ≤ bl.cur.size) :
    (⟨bp + o, none, none, none⟩ : SI).Live bl (bp + n) t := by
  have hsz : (⟨bp + o, none, none, none⟩ : SI).sz t = t.size := SI.sz_none rfl t
  refine ⟨?_, ?_⟩
  · show bl.Covers (bp + o) (bp + o + _); rw [hsz]; exact Blocks.Covers.cur (by omega) (by omega)
  · rw [SI.Out_mk, hsz]; unfold Disj; omega

theorem LiveS.mono {bl : Blocks} {free free' : Nat} (hf : free ≤ free')
    (hE : free' ≤ bl.cur.base.toNat + bl.cur.size) :
    ∀ {ts : List Ty} {S : List SI}, LiveS bl free ts S → LiveS bl free' ts S
  | _ :: _, _ :: _, h => ⟨h.1.mono hf hE, LiveS.mono hf hE h.2⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

theorem LiveS.congr {b b' : Blocks} {free : Nat} (hc : b'.cur = b.cur) (hs : b'.saved = b.saved)
    (hl : b'.lent = b.lent) :
    ∀ {ts : List Ty} {S : List SI}, LiveS b free ts S → LiveS b' free ts S
  | _ :: _, _ :: _, h => ⟨h.1.congr hc hs hl, LiveS.congr hc hs hl h.2⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

/-- The liveness of variable `m`, when there is run-time knowledge of every variable. -/
theorem LiveS.var {bl : Blocks} {free : Nat} {s : Ty} :
    ∀ {ts : List Ty} {S : List SI} (m : Mem s ts), LiveS bl free ts S → ts.length ≤ S.length →
      (S.getD m.idx default).Live bl free s
  | _ :: _, _ :: _, .here, h, _ => h.1
  | _ :: _, _ :: _, .there m, h, hl => by
    simp only [Mem.idx, List.getD_cons_succ]
    exact LiveS.var m h.2 (by simp at hl; omega)
  | _ :: _, [], _, _, hl => by simp at hl

/-- A byte of live storage is below the watermark or above the running block. -/
theorem SI.Live.lt {bl : Blocks} {free : Nat} {t : Ty} {s : SI} (h : s.Live bl free t) {x : Nat}
    (hx : s.In t x) : x < free ∨ bl.cur.base.toNat + bl.cur.size ≤ x := by
  refine Classical.byContradiction fun hc => h.2.not_In ?_ hx
  simp only [InR]; omega

/-- Live storage without a second piece is covered. -/
theorem SI.Live.covers {bl : Blocks} {free : Nat} {t : Ty} {s : SI} (h : s.Live bl free t)
    (hs : s.snd = none) : bl.Covers s.A (s.A + s.sz t) := by
  have := h.1; simp only [hs] at this; exact this

/-- Live storage is apart from a range of the running block's free part. -/
theorem SI.Live.out {bl : Blocks} {free : Nat} {t : Ty} {s : SI} (h : s.Live bl free t)
    {a len : Nat} (ha : free ≤ a) (hl : a + len ≤ bl.cur.base.toNat + bl.cur.size) :
    s.Out t a len := h.2.sub ha (by omega)

/-- `[a, a + len)` lies inside one piece of a variable's storage. -/
def SI.Holds (s : SI) (t : Ty) (a len : Nat) : Prop :=
  match s.snd with
  | none => s.A ≤ a ∧ a + len ≤ s.A + s.sz t
  | some (f, A2) => (s.A ≤ a ∧ a + len ≤ s.A + min f (s.sz t)) ∨ (A2 ≤ a ∧ a + len ≤ A2 + (s.sz t - f))

theorem SI.Out.holds {s : SI} {t : Ty} {a len b lb : Nat} (ho : s.Out t a len)
    (hh : s.Holds t b lb) : Disj a len b lb := by
  unfold SI.Out at ho; unfold SI.Holds at hh; unfold Disj at *
  cases hs : s.snd with
  | none => simp only [hs] at ho hh; omega
  | some q =>
    obtain ⟨f, A2⟩ := q
    simp only [hs] at ho hh
    rcases hh with hh | hh <;> omega

theorem SI.Holds.sub {s : SI} {t : Ty} {a len a' len' : Nat} (h : s.Holds t a len) (h1 : a ≤ a')
    (h2 : a' + len' ≤ a + len) : s.Holds t a' len' := by
  unfold SI.Holds at *
  cases hs : s.snd with
  | none => simp only [hs] at h ⊢; omega
  | some q => obtain ⟨f, A2⟩ := q; simp only [hs] at h ⊢; omega

theorem SI.Holds.In {s : SI} {t : Ty} {b lb x : Nat} (hh : s.Holds t b lb) (hx : InR b lb x) :
    s.In t x := by
  unfold SI.Holds at hh; unfold InR at hx
  cases hs : s.snd with
  | none =>
    simp only [hs] at hh
    exact ⟨x - s.A, by omega, by rw [SI.at_none hs]; omega⟩
  | some q =>
    obtain ⟨f, A2⟩ := q
    simp only [hs] at hh
    rcases hh with hh | hh
    · exact ⟨x - s.A, by omega, by simp only [SI.at, hs]; rw [ite_eq_left (by omega)]; omega⟩
    · exact ⟨f + (x - A2), by omega, by simp only [SI.at, hs]; rw [ite_eq_right (by omega)]; omega⟩

/-- The pointer slot of a location: none for an owned value, `8` bytes at its offset for a
reference, and `16` for a reference to a pair of elements. -/
def Loc.ptr : Loc → Option (Nat × Nat)
  | .own _ => none
  | .slot _ _ _ | .aref _ _ => none
  | .ref o => some (o, 8)
  | .ref2 o => some (o, 16)

@[simp] theorem Loc.ptr_own (o : Nat) : (Loc.own o).ptr = none := rfl
@[simp] theorem Loc.ptr_slot (o k n : Nat) : (Loc.slot o k n).ptr = none := rfl
@[simp] theorem Loc.ptr_aref (o k : Nat) : (Loc.aref o k).ptr = none := rfl
@[simp] theorem Loc.ptr_ref (o : Nat) : (Loc.ref o).ptr = some (o, 8) := rfl
@[simp] theorem Loc.ptr_ref2 (o : Nat) : (Loc.ref2 o).ptr = some (o, 16) := rfl

theorem Loc.ptr_size {l : Loc} {o w : Nat} (h : l.ptr = some (o, w)) (t : Ty) :
    l.off = o ∧ l.size t = w := by
  cases l <;> simp [Loc.ptr] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, rfl⟩

/-! ## Places: roots, offsets, alignment -/

/-- The type of the root variable of a place. -/
def _root_.Millipede.Place.rootTy {varTypes : List Ty} : {t : Ty} → Place varTypes t → Ty
  | t, .var _ => t
  | _, .field p _ => p.rootTy
  | _, .index (dflt := _) p _ => p.rootTy
  | _, .slot (dflt := _) p _ => p.rootTy
  | _, .range p _ _ => p.rootTy
  | _, .pair2 (dflt := _) p _ _ => p.rootTy
  | _, .rangeS (t := t) (n := n) _ _ _ => .slots t n
  | _, .pair2S (t := t) (n := n) (dflt := _) _ _ _ => .slots t n

/-- The offset of a contiguous place inside its root variable. -/
def _root_.Millipede.Place.off {varTypes : List Ty} : {t : Ty} → Place varTypes t → Env varTypes → Nat
  | _, .var _, _ => 0
  | _, .field p l, env => p.off env + lensOff l
  | _, .index (t := t) (dflt := _) p i, env => p.off env + (i.denote env).toNat * t.size
  | _, .slot (t := t) (dflt := _) p i, env => p.off env + (i.denote env).toNat * t.size
  | _, _, _ => 0

/-- A lens's target is its field: field number `index` of the structure has the target's shape. -/
def _root_.Millipede.Lens.Aligned {s t : Ty} (l : Lens s t) : Prop :=
  ∃ fs, s.data.shape = .prod fs ∧ fs[l.index]? = some t.data.shape

/-- `Lens.Aligned`, decided. -/
def _root_.Millipede.Lens.aligned {s t : Ty} (l : Lens s t) : Bool :=
  match s.data.shape with
  | .prod fs => match fs[l.index]? with
    | some sh => Shape.eqb sh t.data.shape
    | none => false
  | _ => false

theorem _root_.Millipede.Lens.aligned_spec {s t : Ty} (l : Lens s t) (h : l.aligned = true) :
    l.Aligned := by
  unfold Lens.aligned at h
  split at h
  · rename_i fs hfs
    split at h
    · rename_i sh hsh
      exact ⟨fs, hfs, by rw [hsh, Shape.eqb_spec _ _ h]⟩
    · cases h
  · cases h

/-! ## Lawful building blocks -/

/-- A lens agrees with the layout: the field is at `lensOff l` inside the struct, `get` reads
its bytes, `set` splices them, and the target's shape is the field's. -/
def _root_.Millipede.Lens.Lawful {s t : Ty} (l : Lens s t) : Prop :=
  (lensOff l + t.size ≤ s.size ∧
  (∀ (x : s.carrier) (bs : List UInt8), Data.reprBytes x bs →
    Data.reprBytes (l.get x) (slice bs (lensOff l) t.size)) ∧
  (∀ (x : s.carrier) (v : t.carrier) (bs vb : List UInt8), Data.reprBytes x bs →
    Data.reprBytes v vb → Data.reprBytes (l.set x v) (splice bs (lensOff l) vb))) ∧
  l.Aligned

/-- Every lens of a place is lawful. -/
def _root_.Millipede.Place.Lawful {varTypes : List Ty} : {t : Ty} → Place varTypes t → Prop
  | _, .var _ => True
  | _, .field p l => p.Lawful ∧ l.Lawful
  | _, .index (dflt := _) p _ => p.Lawful
  | _, .slot (dflt := _) p _ => p.Lawful
  | _, .range p _ _ => p.Lawful
  | _, .pair2 (dflt := _) p _ _ => p.Lawful
  | _, .rangeS _ _ _ => True
  | _, .pair2S (dflt := _) _ _ _ => True

/-- The argument places of a reference call are lawful. -/
def _root_.Millipede.RArgs.Lawful {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.Lawful
  | _, _, .shr p as => p.Lawful ∧ as.Lawful
  | _, _, .mut p as => p.Lawful ∧ as.Lawful

/-- The array places of an extern call's slices are lawful. -/
def _root_.Millipede.EArgs.Lawful {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Prop
  | _, .nil => True
  | _, .word _ as => as.Lawful
  | _, .bufIn (.const _) as => as.Lawful
  | _, .bufIn (.slice a _ _) as => a.Lawful ∧ as.Lawful
  | _, .bufOut as => as.Lawful
  | _, .sliceOut a _ _ as => a.Lawful ∧ as.Lawful
  | _, .wordOut p as => p.Lawful ∧ as.Lawful

/-- The roots of an extern call's mutable slices are writable. -/
def _root_.Millipede.EArgs.outW {varTypes : List Ty} (W : List Bool) : {ps : List ExtParam} → EArgs varTypes ps → Prop
  | _, .nil => True
  | _, .word _ as => as.outW W
  | _, .bufIn _ as => as.outW W
  | _, .bufOut as => as.outW W
  | _, .sliceOut a _ _ as => W.getD a.root false = true ∧ as.outW W
  | _, .wordOut p as => W.getD p.root false = true ∧ as.outW W

/-- A constructor agrees with the layout: its placements are inside the value, pairwise disjoint and
after the tag byte, and any bytes that hold the arguments and the tag represent the built value. -/
def _root_.Millipede.Ctor.Lawful {ps : List Ty} {t : Ty} (c : Ctor ps t) : Prop :=
  (∀ q ∈ placements ps c.plan.1, q.1 + q.2 ≤ t.size ∧ (c.plan.2.isSome → 1 ≤ q.1)) ∧
  (placements ps c.plan.1).Pairwise (fun a b => Disj a.1 a.2 b.1 b.2) ∧
  (c.plan.2.isSome → 1 ≤ t.size) ∧
  ∀ (env : Env ps) (bs : List UInt8), bs.length = t.size → TagAt c.plan.2 bs →
    ArgsAt c.plan.1 env bs → Data.reprBytes (c.build env) bs

/-- A split agrees with the sum layout: the tag byte decides the arm, the payload of the tested
variant is at the payload offset, and the rest is built by `RestOk`. -/
def _root_.Millipede.Split.Lawful {t p q : Ty} (sp : Split t p q) : Prop :=
  payloadOff t.data.shape + p.size ≤ t.size ∧ 1 ≤ t.size ∧
  (match sp.mode with
   | .payload => payloadOff t.data.shape + q.size ≤ t.size
   | .whole => q.size = t.size
   | .retag po' m => 1 ≤ po' ∧ po' + m ≤ q.size ∧ payloadOff t.data.shape + m ≤ t.size) ∧
  ∀ (x : t.carrier) (bs : List UInt8), Data.reprBytes x bs →
    (∀ a, sp.split x = .inl a → (bs.headD 0).toUInt64 = UInt64.ofNat sp.tag ∧
      Data.reprBytes a (slice bs (payloadOff t.data.shape) p.size)) ∧
    (∀ b, sp.split x = .inr b → (bs.headD 0).toUInt64 ≠ UInt64.ofNat sp.tag ∧
      ∀ qb, qb.length = q.size → RestOk sp.mode sp.tag (payloadOff t.data.shape) q.size bs qb →
        Data.reprBytes b qb)

/-- Every building block of a term, callees included, is lawful. -/
def _root_.Millipede.Exp.Lawful : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .atom _ => True
  | _, _, .let_ e₁ e₂ => e₁.Lawful ∧ e₂.Lawful
  | _, _, .ite _ e₁ e₂ => e₁.Lawful ∧ e₂.Lawful
  | _, _, .prim _ _ => True
  | _, _, .callB _ body _ => body.Lawful
  | _, _, .ok _ => True
  | _, _, .err _ => True
  | _, _, .match_ _ eE eO => eE.Lawful ∧ eO.Lawful
  | _, _, .ext _ args => args.Lawful
  | _, _, .extMut _ args k => args.Lawful ∧ k.Lawful
  | _, _, .mk c _ => c.Lawful
  | _, _, .read p => p.Lawful
  | _, _, .assign p _ k => p.Lawful ∧ k.Lawful
  | _, _, .case _ sp eP eQ => sp.Lawful ∧ eP.Lawful ∧ eQ.Lawful
  | _, _, .put p _ _ k => p.Lawful ∧ k.Lawful
  | _, _, .take (dflt := _) p _ k => p.Lawful ∧ k.Lawful
  | _, _, .borrowShr p body k => p.Lawful ∧ body.Lawful ∧ k.Lawful
  | _, _, .borrowMut p body k => p.Lawful ∧ body.Lawful ∧ k.Lawful
  | _, _, .callRefB _ _ body args k => args.Lawful ∧ body.Lawful ∧ k.Lawful
  | _, _, .guard g =>
    match g with
    | .valid p _ => p.Lawful
  | _, _, .loop _ _ _ c body k => c.Lawful ∧ body.Lawful ∧ k.Lawful

/-! ## Layout -/

/-- `x` is in the storage of a writable variable, where `W` marks the writable ones. -/
def InW : List Ty → List SI → List Bool → Nat → Prop
  | t :: ts, s :: S, W, x => (W.headD false = true ∧ s.In t x) ∨ InW ts S W.tail x
  | _, _, _, _ => False

/-- `[o, o + sz)`, relative to `bp`, is away from every slot and every value. -/
def Away (bp o sz : Nat) : List Ty → List Loc → List SI → Prop
  | t :: ts, l :: locs, s :: S =>
    Disj o sz l.off (l.size t) ∧ s.Out t (bp + o) sz ∧ Away bp o sz ts locs S
  | _, _, _ => True

/-- A hole's guarantee: every contiguous place of the lender, in any context and environment, whose
path does not overlap the lent path is outside the hole. -/
def HoleOK (s : SI) (T : Ty) (H : Hole) : Prop :=
  ∀ {varTypes' : List Ty} {t' : Ty} (q : Place varTypes' t') (env' : Env varTypes'), q.rootTy = T →
    q.contig = true → q.Lawful → q.ok env' → Sel.overlap H.path q.path = false →
    ∀ k, k < t'.size → ¬ InR H.a H.len (s.at (q.off env' + k))

/-- A reference to the pair of elements `p[i], p[j]`. Its type is a pair of two fields of one shape
`sh`, its first `sh.size` bytes are at `A` and the others at `A2`, in two disjoint pieces. It has an
extent, its whole size, so that it is used only through its fields, as a slice view is used only
through its elements. -/
def PairSI (t : Ty) (s : SI) : Prop :=
  ∃ (sh : Shape) (A2 : Nat), t.data.shape = .prod [sh, sh] ∧ s.snd = some (sh.size, A2) ∧
    s.ext = some t.size ∧ Disj s.A sh.size A2 sh.size

/-- The layout of a pair of two fields of one shape: the second field is at `sh.size` and the whole
has size `2 · sh.size`, with no padding because a shape's alignment divides its size. -/
theorem pairShape (sh : Shape) :
    Shape.fieldOffset [sh, sh] 1 = sh.size ∧ (Shape.prod [sh, sh]).size = 2 * sh.size := by
  have ha := Shape.align_pos sh
  have hd := Shape.align_dvd_size sh
  have e1 : alignUp sh.size sh.align = sh.size := alignUp_of_dvd hd ha
  have hm : Shape.alignMax [sh, sh] = sh.align := by
    simp only [Shape.alignMax]; omega
  have hd2 : sh.align ∣ sh.size + sh.size := Nat.dvd_add hd hd
  refine ⟨?_, ?_⟩
  · simp [Shape.fieldOffset, Shape.prodOffsets, alignUp_zero, e1]
  · simp only [Shape.size, Shape.prodEnd, alignUp_zero, Nat.zero_add, e1, hm]
    rw [alignUp_of_dvd hd2 ha]; omega

/-- A pair reference's facts, unfolded. -/
theorem PairSI.facts {t : Ty} {s : SI} (h : PairSI t s) :
    ∃ (f A2 : Nat), s.snd = some (f, A2) ∧ s.ext = some t.size ∧ t.size = 2 * f ∧
      Disj s.A f A2 f := by
  obtain ⟨sh, A2, hsh, hs, he, hd⟩ := h
  refine ⟨sh.size, A2, hs, he, ?_, hd⟩
  show t.data.shape.size = _
  rw [hsh]; exact (pairShape sh).2

/-- The storage of a pair reference is its whole size, since its extent is its size. -/
theorem PairSI.sz {t : Ty} {s : SI} (h : PairSI t s) : s.sz t = t.size := by
  obtain ⟨_, _, _, he, _⟩ := h.facts
  simp [SI.sz, SI.lim, he]

/-- A variable's run-time knowledge is well formed for its type: one piece, or a pair reference. -/
def SI.Ok (s : SI) (t : Ty) : Prop := s.snd = none ∨ PairSI t s

/-- Distinct bytes of a variable live at distinct addresses. -/
theorem SI.at_inj {s : SI} {t : Ty} (hs : s.Ok t) {i j : Nat} (hi : i < t.size) (hj : j < t.size)
    (h : s.at i = s.at j) : i = j := by
  rcases hs with hs | hs
  · rw [SI.at_none hs, SI.at_none hs] at h; omega
  · obtain ⟨f, A2, hsn, _, hsz, hd⟩ := hs.facts
    simp only [SI.at, hsn] at h
    unfold Disj at hd
    split at h <;> split at h <;> omega

/-- The address of the byte at offset `o` of a variable's value, reached through its field number
`fi` as the code computes it. A pair reference's second field is at `A2`. -/
def SI.addr (s : SI) (fi o : Nat) : Nat :=
  match s.snd with
  | none => s.A + o
  | some (f, A2) => if fi = 1 then A2 + (o - f) else s.A + o

/-- The facts about one variable, with slot `l`, run-time knowledge `s` and writable flag `w`. -/
def Single (bp n : Nat) (t : Ty) (l : Loc) (s : SI) (w : Bool) : Prop :=
  l.off + l.size t ≤ n ∧
  (match l with
   | .own o | .slot o _ _ => s.A = bp + o ∧ s.ext = none ∧ s.snd = none
   | .ref o | .aref o _ => s.snd = none ∧ Disj (bp + o) 8 s.A (s.sz t)
   | .ref2 o => PairSI t s ∧ s.Out t (bp + o) 16) ∧
  (w = true → s.hole = none) ∧
  (∀ H, s.hole = some H → (∀ x, InR H.a H.len x → s.In t x) ∧ HoleOK s t H)

/-- Two variables share one location: both are owned at the same offset, or both are references
whose address is in the same pointer slot. A borrow of a whole owned variable is bound at the
lender's location, so the binder and the lender share it. -/
def Loc.Alias : Loc → Loc → Prop
  | .own o, .own o' => o = o'
  | .ref o, .ref o' => o = o'
  | _, _ => False

theorem Loc.Alias.symm {l l' : Loc} (h : l.Alias l') : l'.Alias l := by
  cases l <;> cases l' <;> simp_all [Loc.Alias]

/-- The facts about two distinct variables: their slots are disjoint or they share one location, a
pointer slot is away from the other value, and a writable variable's storage overlaps the other's
only in the other's hole. -/
def Compat (bp : Nat) (t : Ty) (l : Loc) (s : SI) (w : Bool) (t' : Ty) (l' : Loc) (s' : SI)
    (w' : Bool) : Prop :=
  (Disj l.off (l.size t) l'.off (l'.size t') ∨ l.Alias l') ∧
  (∀ o w, l.ptr = some (o, w) → s'.Out t' (bp + o) w) ∧
  (∀ o w, l'.ptr = some (o, w) → s.Out t (bp + o) w) ∧
  (w = true → ∀ x, s.In t x → s'.In t' x → s'.inHole x) ∧
  (w' = true → ∀ x, s'.In t' x → s.In t x → s.inHole x)

/-- `Compat` of one variable with every later one. -/
def CompatAll (bp : Nat) (t : Ty) (l : Loc) (s : SI) (w : Bool) :
    List Ty → List Loc → List SI → List Bool → Prop
  | t' :: ts, l' :: locs, s' :: S, W =>
    Compat bp t l s w t' l' s' (W.headD false) ∧ CompatAll bp t l s w ts locs S W.tail
  | _, _, _, _ => True

/-- The layout invariant, described in the module doc. -/
def Lay (bp n : Nat) : List Ty → List Loc → List SI → List Bool → Prop
  | [], [], [], _ => True
  | t :: ts, l :: locs, s :: S, W =>
    Single bp n t l s (W.headD false) ∧ CompatAll bp t l s (W.headD false) ts locs S W.tail ∧
      Lay bp n ts locs S W.tail
  | _, _, _, _ => False

/-- The addresses that a term must not change: outside the running block's free part, the
addresses from the watermark `bp + n` up to the block's end `bp + cap`, outside its destination and
outside the storage of the variables it may write. -/
def Prot (bp n cap d sz : Nat) (varTypes : List Ty) (S : List SI) (W : List Bool) (a : Nat) : Prop :=
  (a < bp + n ∨ bp + cap ≤ a) ∧ ¬ InR (bp + d) sz a ∧ ¬ InW varTypes S W a

/-! ## Representation -/

/-- The variable's value is represented by the bytes of its storage outside its hole, which is its
extent for a view and its two pieces for a pair reference. A view's value is a view of its extent.
-/
def VarRel (h : Heap) (t : Ty) (v : t.carrier) (s : SI) : Prop :=
  ∃ B : List UInt8, Data.reprBytes v B ∧
    (∀ i, i < s.sz t → ¬ s.inHole (s.at i) → h (UInt64.ofNat (s.at i)) = B.getD i 0) ∧
    ∀ e, s.ext = some e → s.snd = none → ViewOK t v e

/-- A reference slot holds the address of the value, or for a pair reference the addresses of its
two pieces. -/
def PtrOk (h : Heap) (bp : Nat) (l : Loc) (s : SI) : Prop :=
  match l with
  | .own _ | .slot _ _ _ | .aref _ _ => True
  | .ref o => decodeLE (rd h (bp + o) 8) = UInt64.ofNat s.A
  | .ref2 o => decodeLE (rd h (bp + o) 8) = UInt64.ofNat s.A ∧
      ∀ f A2, s.snd = some (f, A2) → decodeLE (rd h (bp + o + 8) 8) = UInt64.ofNat A2

/-- Each variable in memory has its value represented at its address, and each reference slot
holds its address. A slot-resident variable's value is in its frame slots instead, and only a
variable of a type that can be slot-resident may be one. -/
def MEnvRel (h : Heap) (bp : Nat) : {varTypes : List Ty} → Env varTypes → List Loc → List SI → Prop
  | _, .nil, _, _ => True
  | _, .cons (t := t) v env, l :: locs, s :: S =>
    (l.isSlot = false ∨ t.slotTy = false → VarRel h t v s) ∧ PtrOk h bp l s ∧ MEnvRel h bp env locs S
  | _, .cons _ _, _, _ => False

/-! ## Slot-resident variables -/

/-- A word holds a value when it decodes some bytes that represent the value. The decoding is
little-endian, so the bytes past the value's size are zero. -/
def WordRel (t : Ty) (v : t.carrier) (w : UInt64) : Prop :=
  ∃ B : List UInt8, Data.reprBytes v B ∧ decodeLE B = w

/-- Frame slots hold the chunks of bytes `B`: slot `k + j` holds the little-endian word of bytes
`8j … 8j + 7` of `B`, for `j < n`. -/
def WordsAt (f : Frame) : Nat → List UInt8 → Nat → Prop
  | _, _, 0 => True
  | k, B, n + 1 => f k = decodeLE (B.take 8) ∧ WordsAt f (k + 1) (B.drop 8) n

/-- Frame slots hold a value: the `t.slotN` slots from `k` hold the chunks of bytes that represent
it. For a one-word scalar this is `WordRel` of slot `k`. -/
def WordsRel (t : Ty) (v : t.carrier) (f : Frame) (k : Nat) : Prop :=
  ∃ B : List UInt8, Data.reprBytes v B ∧ WordsAt f k B t.slotN

/-- A slot-resident variable has its value in its `t.slotN` frame slots, and a variable at `aref`
has the address of its referent in its frame slot. The variable's static facts `s` say where its
bytes are. -/
def SlotRel (f : Frame) (t : Ty) (v : t.carrier) (s : SI) : Loc → Prop
  | .slot _ k n => FR ≤ k ∧ t.slotTy = true ∧ n = t.slotN ∧ WordsRel t v f k
  | .aref _ k => FR ≤ k ∧ f k = UInt64.ofNat s.A
  | _ => True

/-- The frame represents the slot-resident variables, whose static facts are the list `S`. -/
def FEnvRel (f : Frame) : {varTypes : List Ty} → Env varTypes → List Loc → List SI → Prop
  | _, .nil, locs, _ => locs = []
  | _, .cons (t := t) v env, l :: locs, S => SlotRel f t v (S.headD default) l ∧ FEnvRel f env locs S.tail
  | _, .cons _ _, [], _ => False

/-- The frame slots that a term must not change: those of the slot-resident variables it may not
write, and the slot of every variable at `aref`, whose address never changes. -/
def SProt (locs : List Loc) (W : List Bool) (x : Nat) : Prop :=
  ∃ i, (locs.getD i default).holds x = true ∧
    (W.getD i false = false ∨ (locs.getD i default).isAref = true)

/-- The term respects every live hole's loan: it accesses no place of the lender that overlaps
the lent place. -/
def HoleAv {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (S : List SI) : Prop :=
  ∀ i H, (S.getD i default).hole = some H → e.Avoids i ⟨true, H.path⟩

/-! ## The block rule -/

/-- The writable flags of `ps`, all writable. -/
abbrev allW (ps : List Ty) : List Bool := ps.map fun _ => true

/-- No outer variable is writable, as on entering a block. -/
abbrev noW (W : List Bool) : List Bool := W.map fun _ => false

@[simp] theorem noW_getD (W : List Bool) (i : Nat) : (noW W).getD i false = false := by
  induction W generalizing i with
  | nil => rfl
  | cons b W ih => cases i <;> simp_all

/-- The writable flags of a callee's parameters: owned and `&mut` parameters are writable,
`&` parameters are not. -/
def _root_.Millipede.RArgs.modeW {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → List Bool
  | _, _, .nil => []
  | _, _, .own _ as => true :: as.modeW
  | _, _, .shr _ as => false :: as.modeW
  | _, _, .mut _ as => true :: as.modeW

/-- The roots of the `&mut` arguments are writable. -/
def _root_.Millipede.RArgs.mutW {varTypes : List Ty} (W : List Bool) : {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own _ as => as.mutW W
  | _, _, .shr _ as => as.mutW W
  | _, _, .mut p as => W.getD p.root false = true ∧ as.mutW W

/-- The writable flags inside a loop body that carries the variables `xs`, with flags numbered from
`k`: only the carried variables keep theirs. -/
def selW (xs : List Nat) : Nat → List Bool → List Bool
  | _, [] => []
  | k, b :: W => (b && xs.contains k) :: selW xs (k + 1) W

theorem getD_selW (xs : List Nat) :
    ∀ (k : Nat) (W : List Bool) (j : Nat),
      (selW xs k W).getD j false = (W.getD j false && xs.contains (k + j))
  | _, [], _ => rfl
  | k, b :: W, 0 => by simp [selW]
  | k, b :: W, j + 1 => by
    simp only [selW, List.getD_cons_succ]
    rw [getD_selW xs (k + 1) W j, show k + 1 + j = k + (j + 1) by omega]

/-- The restraint the lowering relies on, described in the module doc. -/
def _root_.Millipede.Exp.Restr : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List Bool → Prop
  | _, _, .atom _, _ => True
  | _, _, .let_ e₁ e₂, W => e₁.Restr (noW W) ∧ e₂.Restr (true :: W)
  | _, _, .ite _ e₁ e₂, W => e₁.Restr W ∧ e₂.Restr W
  | _, _, .prim _ _, _ => True
  | _, _, .callB (ps := ps) _ body _, _ => body.Restr (allW ps)
  | _, _, .ok _, _ => True
  | _, _, .err _, _ => True
  | _, _, .match_ _ eE eO, W => eE.Restr (true :: W) ∧ eO.Restr (true :: W)
  | _, _, .ext _ _, _ => True
  | _, _, .extMut _ args k, W => args.outW W ∧ k.Restr (true :: W)
  | _, _, .mk _ _, _ => True
  | _, _, .read _, _ => True
  | _, _, .assign p _ k, W => W.getD p.root false = true ∧ k.Restr W
  | _, _, .case _ _ eP eQ, W => eP.Restr (true :: W) ∧ eQ.Restr (true :: W)
  | _, _, .put p _ _ k, W => W.getD p.root false = true ∧ k.Restr W
  | _, _, .take (dflt := _) p _ k, W => W.getD p.root false = true ∧ k.Restr (true :: W)
  | _, _, .borrowShr _ body k, W => body.Restr (false :: noW W) ∧ k.Restr (true :: W)
  | _, _, .borrowMut p body k, W =>
    W.getD p.root false = true ∧ body.Restr (true :: noW W) ∧ k.Restr (true :: W)
  | _, _, .callRefB _ _ body args k, W =>
    args.mutW W ∧ body.Restr args.modeW ∧ k.Restr (true :: W)
  | _, _, .guard _, _ => True
  | _, _, .loop _ cs _ c body k, W =>
    (∀ x ∈ cs.idxs, W.getD x false = true) ∧ c.Restr (false :: false :: noW W) ∧
      body.Restr (true :: true :: selW cs.idxs 0 W) ∧ k.Restr (true :: W)

/-! ## The frame of a function -/

/-- The frame of a function at one point of its code: the five values that say where its
variables live. This is data, with no proof among the fields.
The lowering computes `locations` and `frameBytes` from the variable types while it lowers the
function. The other three fields describe one run and appear only in proofs. -/
structure FrameShape where
  /-- how each variable is stored: at an offset in the frame, by reference, or in frame slots -/
  locations : List Loc
  /-- what is known of each variable in this run, such as the address of its value; used only in
  proofs -/
  slotInfo : List SI
  /-- which variables the code may write; used only in proofs -/
  writable : List Bool
  /-- the address of the frame in memory in this run; used only in proofs -/
  frameBase : Nat
  /-- the size of the frame in bytes -/
  frameBytes : Nat

/-- The place in this frame where the code of a term writes its value at offset `dest`. -/
abbrev FrameShape.code (shape : FrameShape) (dest : Nat) : CodePos :=
  { locations := shape.locations, frameBytes := shape.frameBytes, dest }

/-! ## Live blocks across a call -/

/-- A covered range of the caller's blocks is covered after a call pushes a block. -/
theorem _root_.Millipede.Blocks.Covers.push {bl : Blocks} {x y : Nat} (d : Nat) (h : bl.Covers x y) :
    (bl.push d).Covers x y := by
  obtain ⟨blk, hm, h1⟩ := h
  exact ⟨blk, by rw [Blocks.reach_push]; exact List.mem_cons_of_mem _ hm, h1⟩

theorem InLive.push {bl : Blocks} {a : Nat} (d : Nat) (h : InLive bl a) : InLive (bl.push d) a :=
  Blocks.Covers.push d h

/-- `InLive` reads only the running, suspended and lent blocks. -/
theorem InLive.congr {b b' : Blocks} {a : Nat} (hc : b'.cur = b.cur) (hs : b'.saved = b.saved)
    (hl : b'.lent = b.lent) (h : InLive b a) : InLive b' a := Blocks.Covers.congr hc hs hl h

/-- A byte of a live block lies outside the callee's block when the pushed blocks are apart. -/
theorem outside_callee {bl : Blocks} {a d : Nat} (hs : (bl.push d).Sep) (h : InLive bl a) :
    a < (bl.calleeBase d).toNat ∨ (bl.calleeBase d).toNat + d ≤ a := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  have hap := (List.pairwise_cons.1 (Blocks.reach_push bl d ▸ hs.1)).1 blk hm
  simp only [Blocks.push, Block.Apart] at hap
  omega

theorem InLive.lt {bl : Blocks} {a : Nat} (hs : bl.Sep) (h : InLive bl a) : a < 2 ^ 64 := by
  have := Blocks.Covers.le hs h; omega

theorem _root_.Millipede.Blocks.Sep.of_push {bl : Blocks} {d : Nat} (hs : (bl.push d).Sep) :
    bl.Sep := by
  refine ⟨(List.pairwise_cons.1 (Blocks.reach_push bl d ▸ hs.1)).2, fun blk hm => hs.2 blk ?_⟩
  rw [Blocks.reach_push]; exact List.mem_cons_of_mem _ hm

/-- Filling a callee's block keeps every byte of the caller's live blocks, when the pushed blocks
are apart and none wraps. -/
theorem enterHeap_live {bl : Blocks} {d a : Nat} (h : Heap) (hs : (bl.push d).Sep)
    (ha : InLive bl a) : bl.enterHeap h d (UInt64.ofNat a) = h (UInt64.ofNat a) := by
  have ho := outside_callee hs ha
  have hlt := ha.lt hs.of_push
  have hcb : (bl.calleeBase d).toNat + d < 2 ^ 64 := hs.2 _ List.mem_cons_self
  have hb := (bl.calleeBase d).toNat_lt
  simp only [Blocks.enterHeap, Fill.initBlock]
  rw [ite_eq_right]
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  omega

/-- A caller's protected byte in a live block is protected in the callee whose block of `data`
bytes the call pushes, when the callee's destination lies in its block and its writable storage
lies in its block or in the caller's writable storage. The call site supplies these two facts. -/
theorem callee_prot {bl : Blocks} {data bp n cap d sz n' d' sz' a : Nat}
    {varTypes varTypes' : List Ty} {S S' : List SI} {W W' : List Bool}
    (hp : Prot bp n cap d sz varTypes S W a) (hl : InLive bl a) (hs : (bl.push data).Sep)
    (hd : d' + sz' ≤ data)
    (hW : ∀ x, InW varTypes' S' W' x → InW varTypes S W x ∨
      InR (bl.push data).cur.base.toNat data x) :
    Prot (bl.push data).cur.base.toNat n' data d' sz' varTypes' S' W' a := by
  have ho := outside_callee hs hl
  simp only [Blocks.push] at hW ⊢
  refine ⟨by omega, fun h => by simp only [InR] at h; omega, fun h => ?_⟩
  rcases hW a h with h | h
  · exact hp.2.2 h
  · simp only [InR] at h; omega

/-- The frame of a function whose variables have the types `varTypes` lies in memory as the layout
invariant says, at the start of the running block of `bl` and inside it, with the live blocks of
`bl` apart and unwrapped. This is proof-only evidence: each field is a fact that the memory
refinement's invariant provides at every statement of the function. -/
structure FrameLayout (bl : Blocks) (varTypes : List Ty) (shape : FrameShape) : Prop where
  /-- the variables' slots and storage obey the layout invariant `Lay` -/
  lay : Lay shape.frameBase shape.frameBytes varTypes shape.locations shape.slotInfo
    shape.writable
  /-- the frame starts at the running block's base -/
  base : bl.cur.base.toNat = shape.frameBase
  /-- the frame fits in the running block -/
  fits : shape.frameBytes ≤ bl.cur.size
  /-- the reachable blocks are apart and none wraps -/
  sep : bl.Sep
  /-- every variable's storage is live and outside the running block's free part -/
  live : LiveS bl (shape.frameBase + shape.frameBytes) varTypes shape.slotInfo

/-- The frame is covered by the running block. -/
theorem FrameLayout.inSpan {bl : Blocks} {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) :
    bl.Covers shape.frameBase (shape.frameBase + shape.frameBytes) :=
  Blocks.Covers.cur (by rw [layout.base]; exact Nat.le_refl _)
    (by rw [layout.base]; exact Nat.add_le_add_left layout.fits _)

/-- The running block does not wrap around `2^64`. -/
theorem FrameLayout.noWrap {bl : Blocks} {varTypes : List Ty} {shape : FrameShape}
    (layout : FrameLayout bl varTypes shape) :
    shape.frameBase + bl.cur.size ≤ UInt64.size := by
  have := layout.sep.2 bl.cur List.mem_cons_self; rw [layout.base] at this
  simp only [UInt64.size]; omega

end Millipede.Flat
