module

public import Millipede.Link.SrcPre

@[expose] public section

/-!
# The frame of an export at its entry

An export is entered with argument words, and each parameter's kind says how its value arrives.
This module gives the frame in which the export's lowered body starts. A word parameter has its
own storage in the callee's region, at consecutive offsets from the region base, and a reference
or slice parameter has an eight-byte pointer slot there and its value at the address it lends.
The parameters that the word-parameter predicate marks live in frame slots instead: a word
parameter's value, or a reference's or slice's address. A slice's cell-count word fixes only its
extent. Every reference is passed as one address, so no parameter takes the two-address pair
convention.

Lent ranges end at or below the region base, which `SrcPre` asks of the caller, and `&mut` ranges
are apart from every other lent range. From these the parameters' storage obeys the lowering's
layout invariant.

Theorem map:
- `ArgsDenote.kindsFit` and `ArgsDenote.ranges_in`: denoted arguments have their words in place,
  and their lent ranges lie in the data region.
- `MutDisjoint.mutSep`: the indexed disjointness of `SrcPre` in the pairwise form the layout
  induction consumes.
- `entryVar_head` (per kind) and `compat_entry` give `compatAll_kind`; with `Single` per kind they
  give `lay_kind`, the layout `Lay` of the entry frame, from which `Lay.away` gives `Away`.
- `above_kind`, `kindSI_hole`, `slotsOk_kind` and `vs_kind`: the other static parts of the
  lowering's hypotheses at the entry.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-! ## The parameters' storage -/

/-- The location of a parameter of this kind at offset `o` of the callee's region: a word
parameter's own storage, or a reference's or slice's pointer slot. This is data. -/
def ParamKind.loc : ParamKind → Nat → Loc
  | .word, o => .own o
  | _, o => .ref o

/-- The bytes a parameter of this kind and type `t` takes in the callee's region. -/
def ParamKind.bytes (t : Ty) : ParamKind → Nat
  | .word => t.size
  | _ => 8

/-- Whether the callee may write a parameter of this kind: a word parameter is its own copy, and a
reference or slice is writable when it is `&mut`. -/
def ParamKind.writable : ParamKind → Bool
  | .word => true
  | .ref m => m
  | .slice m => m

/-- What is known at run time about a parameter of kind `k` and type `t`, at offset `o` of the
callee's region at `bp`, whose argument words start with `ws`. A word parameter is at its own
storage, a reference at the address in its first word, and a slice at that address with the extent
of the cells its second word counts. This is data. -/
def ParamKind.si (bp : Nat) (t : Ty) : ParamKind → List UInt64 → Nat → SI
  | .word, _, o => ⟨bp + o, none, none, none⟩
  | .ref _, ws, _ => ⟨(ws.headD 0).toNat, none, none, none⟩
  | .slice _, ws, _ => ⟨(ws.headD 0).toNat, none, some (sliceBytes t (ws.getD 1 0).toNat), none⟩

/-- The locations of parameters `ps` of kinds `ks` from offset `o` of the callee's region. This is
data. -/
def kindLocs : List Ty → List ParamKind → Nat → List Loc
  | t :: ts, k :: ks, o => k.loc o :: kindLocs ts ks (o + k.bytes t)
  | _, _, _ => []

/-- The bytes the parameters `ps` of kinds `ks` take in the callee's region. -/
def kindFrame : List Ty → List ParamKind → Nat
  | t :: ts, k :: ks => k.bytes t + kindFrame ts ks
  | _, _ => 0

/-- What is known at run time about parameters `ps` of kinds `ks`, from offset `o` of the callee's
region at `bp`, with argument words `ws`. This is data. -/
def kindSI (bp : Nat) : List Ty → List ParamKind → List UInt64 → Nat → List SI
  | t :: ts, k :: ks, ws, o => k.si bp t ws o :: kindSI bp ts ks (ws.drop k.words) (o + k.bytes t)
  | _, _, _, _ => []

/-- Which parameters of kinds `ks` the callee may write. -/
def kindW (ks : List ParamKind) : List Bool := ks.map ParamKind.writable

/-- The words of the parameters numbered from `j` that `wp` marks, in parameter order: a word
parameter's word, or a reference's or slice's address. The entry frame holds them from slot `FR`
on, last first. This is data. -/
def slotWords (wp : Nat → Bool) : List ParamKind → List UInt64 → Nat → List UInt64
  | [], _, _ => []
  | k :: ks, ws, j => (if wp j then [ws.headD 0] else []) ++ slotWords wp ks (ws.drop k.words) (j + 1)

/-- The frame shape of an export with parameters `ps` of kinds `ks`, result type `r`, word
parameters `wp` and argument words `ws`, entered with region base `bp`. This is data. -/
def exportShape (ps : List Ty) (r : Ty) (ks : List ParamKind) (wp : Nat → Bool) (ws : List UInt64)
    (bp : Nat) : FrameShape :=
  { locations := slotW wp (kindLocs ps ks 0) 0
    slotInfo := kindSI bp ps ks ws 0
    writable := kindW ks
    frameBase := bp
    frameBytes := kindFrame ps ks + r.size }

/-- Every parameter has its argument words: one kind per parameter, and as many words as each kind
reads. -/
def KindsFit : List Ty → List ParamKind → List UInt64 → Prop
  | [], [], _ => True
  | _ :: ts, k :: ks, ws => k.words ≤ ws.length ∧ KindsFit ts ks (ws.drop k.words)
  | _, _, _ => False

/-- Every range the parameters lend ends at or below `bp`, the callee's region base. -/
def LentBelow (bp : Nat) (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) : Prop :=
  ∀ r ∈ refRanges ps ks ws, r.1 + r.2.1 ≤ bp

/-- Lent ranges, each with whether it is `&mut`, of which a `&mut` one is apart from every other.
This is the pairwise form of `MutDisjoint`. -/
def MutSep : List (Nat × Nat × Bool) → Prop
  | [] => True
  | r :: rs => (∀ r' ∈ rs, (r.2.2 = true ∨ r'.2.2 = true) → Disj r.1 r.2.1 r'.1 r'.2.1) ∧ MutSep rs

/-! ## From the denoted arguments -/

theorem ArgsDenote.kindsFit {D : UInt64} {M : Nat} {h : Heap} :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64),
      ArgsDenote D M h env ks ws → KindsFit ps ks ws
  | _, .nil, [], _, _ => trivial
  | _, .nil, _ :: _, _, hd => by simp [ArgsDenote] at hd
  | _, .cons _ _, [], _, hd => by simp [ArgsDenote] at hd
  | _, .cons (t := t) v env, k :: ks, ws, hd => by
    refine ⟨?_, ArgsDenote.kindsFit env ks _ hd.2⟩
    have h1 := hd.1
    cases k <;> rcases ws with _ | ⟨w1, _ | ⟨w2, ws⟩⟩ <;>
      simp_all [ParamDenotes, ParamKind.words]

/-- The ranges that denoted arguments lend lie in the data region. -/
theorem ArgsDenote.ranges_in {D : UInt64} {M : Nat} {h : Heap} :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64),
      ArgsDenote D M h env ks ws → ∀ r ∈ refRanges ps ks ws, RangeIn D M r.1 r.2.1
  | _, .nil, _, _, _ => by intro r hr; simp [refRanges] at hr
  | _, .cons _ _, [], _, hd => by simp [ArgsDenote] at hd
  | _, .cons (t := t) v env, k :: ks, ws, hd => by
    intro r hr
    simp only [refRanges, List.mem_append] at hr
    rcases hr with hr | hr
    · have h1 := hd.1
      cases k <;> (rcases ws with _ | ⟨w1, _ | ⟨w2, ws⟩⟩ <;>
        simp_all [ParamDenotes, ParamKind.range, ParamKind.words, Option.toList])
    · exact ArgsDenote.ranges_in env ks _ hd.2 r hr

theorem Disj.symm {a n b m : Nat} (h : Disj a n b m) : Disj b m a n := by
  unfold Disj at *; omega

/-- `MutDisjoint` in pairwise form. -/
theorem MutDisjoint.mutSep : ∀ {rs : List (Nat × Nat × Bool)}, MutDisjoint rs → MutSep rs
  | [], _ => trivial
  | r :: rs, hd => by
    refine ⟨fun r' hr' hm => ?_, MutDisjoint.mutSep fun i j a n b m mb hij hi hj =>
      hd (i + 1) (j + 1) a n b m mb (by omega) (by simpa using hi) (by simpa using hj)⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr'
    obtain ⟨a, n, w⟩ := r
    dsimp only at hm ⊢
    rcases hm with hm | hm
    · subst hm; exact hd 0 (j + 1) a n _ _ rs[j].2.2 (by omega) rfl (by simp [hj])
    · exact (hd (j + 1) 0 _ _ a n w (by omega) (by simp [hj, ← hm]) rfl).symm

/-! ## The layout -/

/-- One parameter's storage at the entry, with location `l`, run-time knowledge `s`, writable flag
`w` and lent range `lent`: one piece without a hole, a pointer slot that is the location itself,
and either own storage at the location or the lent range, below the region base `bp`. This is
proof-only evidence. -/
structure EntryVar (bp : Nat) (t : Ty) (l : Loc) (s : SI) (w : Bool)
    (lent : Option (Nat × Nat × Bool)) : Prop where
  /-- the storage is one piece -/
  snd : s.snd = none
  /-- the storage has no hole -/
  hole : s.hole = none
  /-- a pointer slot is the location -/
  ptr : ∀ o' w', l.ptr = some (o', w') → o' = l.off ∧ w' ≤ l.size t
  /-- the storage is the location's or the lent range below `bp` -/
  place : (lent = none ∧ s.A = bp + l.off ∧ s.sz t ≤ l.size t) ∨
    (∃ a len, lent = some (a, len, w) ∧ s.A = a ∧ s.sz t ≤ len ∧ a + len ≤ bp)

/-- A parameter's location, moved to a frame slot or not, starts at its offset and takes its
kind's bytes. -/
theorem ParamKind.loc_toW (wp : Nat → Bool) (t : Ty) (k : ParamKind) (o j K : Nat) :
    (if wp j then (k.loc o).toW K else k.loc o).off = o ∧
      (if wp j then (k.loc o).toW K else k.loc o).size t = k.bytes t := by
  cases k <;> split <;> exact ⟨rfl, rfl⟩

/-- Two parameters at the entry are compatible when the first's location ends before the second's
starts and their lent ranges are apart when either is writable. -/
theorem compat_entry {bp : Nat} {t t' : Ty} {l l' : Loc} {s s' : SI} {w w' : Bool}
    {lr lr' : Option (Nat × Nat × Bool)} (e : EntryVar bp t l s w lr) (e' : EntryVar bp t' l' s' w' lr')
    (hle : l.off + l.size t ≤ l'.off)
    (hd : ∀ a n b m, lr = some (a, n, w) → lr' = some (b, m, w') → (w = true ∨ w' = true) →
      Disj a n b m) :
    Compat bp t l s w t' l' s' w' := by
  have hp := e.ptr; have hp' := e'.ptr
  refine ⟨Or.inl (Or.inl hle), fun o x ho => ?_, fun o x ho => ?_, fun hw x hx hx' => ?_,
    fun hw x hx' hx => ?_⟩
  · have := hp o x ho; rw [SI.Out_none e'.snd]
    rcases e'.place with ⟨-, h1, h2⟩ | ⟨a, n, -, h1, h2, h3⟩ <;> unfold Disj <;> omega
  · have := hp' o x ho; rw [SI.Out_none e.snd]
    rcases e.place with ⟨-, h1, h2⟩ | ⟨a, n, -, h1, h2, h3⟩ <;> unfold Disj <;> omega
  all_goals
    rw [SI.In_none e.snd] at hx; rw [SI.In_none e'.snd] at hx'; unfold InR at hx hx'
    rcases e.place with ⟨-, h1, h2⟩ | ⟨a, n, hl, h1, h2, h3⟩ <;>
      rcases e'.place with ⟨-, h1', h2'⟩ | ⟨a', n', hl', h1', h2', h3'⟩
    all_goals first
      | omega
      | (have := hd _ _ _ _ hl hl' (by simp [hw]); unfold Disj at this; omega)

/-- The facts about the first parameter of a list at offset `o`, numbered `j`: its entry storage
and its `Single` fact for any watermark past its location. -/
theorem entryVar_head (wp : Nat → Bool) (bp : Nat) (t : Ty) (k : ParamKind) (ws : List UInt64)
    (o j K n : Nat) (hfit : k.words ≤ ws.length)
    (hbelow : ∀ r ∈ (k.range t (ws.take k.words)).toList, r.1 + r.2 ≤ bp)
    (hn : o + k.bytes t ≤ n) :
    EntryVar bp t (if wp j then (k.loc o).toW K else k.loc o) (k.si bp t ws o) k.writable
      ((k.range t (ws.take k.words)).map fun r => (r.1, r.2, k.isMut)) ∧
    Single bp n t (if wp j then (k.loc o).toW K else k.loc o) (k.si bp t ws o) k.writable := by
  cases k with
  | word =>
    refine ⟨⟨rfl, rfl, fun o' w' e => ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩, ?_⟩
    · by_cases hw : wp j <;> simp_all [ParamKind.loc, Loc.ptr]
    · split <;> simp [ParamKind.loc, ParamKind.si, Loc.off]
    · split <;> simp [ParamKind.loc, ParamKind.si, Loc.size]
    · split <;> refine ⟨by simp [ParamKind.loc, Loc.off, Loc.size, ParamKind.bytes] at hn ⊢; omega,
        by simp [ParamKind.si, ParamKind.loc], fun _ => rfl, fun H e => by simp [ParamKind.si] at e⟩
  | ref m =>
    obtain ⟨a, ws, rfl⟩ : ∃ a ws', ws = a :: ws' := by
      cases ws with | nil => simp [ParamKind.words] at hfit | cons a ws => exact ⟨a, ws, rfl⟩
    have hb := hbelow (a.toNat, t.size) (by simp [ParamKind.range, ParamKind.words])
    refine ⟨⟨rfl, rfl, fun o' w' e => ?_, Or.inr ⟨a.toNat, t.size, ?_, ?_, ?_, hb⟩⟩, ?_⟩
    · by_cases hw : wp j <;> simp_all [ParamKind.loc, Loc.ptr, Loc.off, Loc.size] <;> omega
    · simp [ParamKind.range, ParamKind.words, ParamKind.isMut, ParamKind.writable]
    · simp [ParamKind.si]
    · simp [ParamKind.si, SI.sz, SI.lim]
    · simp only [ParamKind.bytes] at hn
      split <;> refine ⟨by simp [ParamKind.loc, Loc.off, Loc.size]; omega, ?_, fun _ => rfl,
        fun H e => by simp [ParamKind.si] at e⟩ <;>
        simp [ParamKind.loc, ParamKind.si, SI.sz, SI.lim, Disj] <;> omega
  | slice m =>
    obtain ⟨a, c, ws, rfl⟩ : ∃ a c ws', ws = a :: c :: ws' := by
      rcases ws with _ | ⟨a, _ | ⟨c, ws⟩⟩ <;> simp [ParamKind.words] at hfit ⊢
    have hb := hbelow (a.toNat, sliceBytes t c.toNat) (by simp [ParamKind.range, ParamKind.words])
    have hsz : (ParamKind.si bp t (.slice m) (a :: c :: ws) o).sz t ≤ sliceBytes t c.toNat := by
      simp [ParamKind.si, SI.sz, SI.lim, Nat.min_le_left]
    refine ⟨⟨rfl, rfl, fun o' w' e => ?_, Or.inr ⟨a.toNat, sliceBytes t c.toNat, ?_, ?_, hsz, hb⟩⟩, ?_⟩
    · by_cases hw : wp j <;> simp_all [ParamKind.loc, Loc.ptr, Loc.off, Loc.size] <;> omega
    · simp [ParamKind.range, ParamKind.words, ParamKind.isMut, ParamKind.writable]
    · simp [ParamKind.si]
    · simp only [ParamKind.bytes] at hn
      split <;> refine ⟨by simp [ParamKind.loc, Loc.off, Loc.size]; omega, ?_, fun _ => rfl,
        fun H e => by simp [ParamKind.si] at e⟩ <;>
        simp only [ParamKind.loc, Loc.toW_ref, ParamKind.si, List.headD_cons, List.getD_cons_succ,
          List.getD_cons_zero] at hsz hb ⊢ <;>
        exact ⟨by simp, by omega, Or.inr (by omega)⟩

/-- A parameter whose location ends by offset `o` is compatible with the parameters from `o` on,
when its lent range is apart from theirs wherever either is writable. -/
theorem compatAll_kind (wp : Nat → Bool) {bp : Nat} {t : Ty} {l : Loc} {s : SI} {w : Bool}
    {lr : Option (Nat × Nat × Bool)} (e : EntryVar bp t l s w lr) :
    ∀ (ts : List Ty) (ks : List ParamKind) (ws : List UInt64) (o j : Nat),
      l.off + l.size t ≤ o → KindsFit ts ks ws → LentBelow bp ts ks ws →
      (∀ a n, lr = some (a, n, w) → ∀ r' ∈ refRanges ts ks ws, (w = true ∨ r'.2.2 = true) →
        Disj a n r'.1 r'.2.1) →
      CompatAll bp t l s w ts (slotW wp (kindLocs ts ks o) j) (kindSI bp ts ks ws o) (kindW ks)
  | [], _, _, _, _, _, _, _, _ => by simp [CompatAll]
  | _ :: _, [], _, _, _, _, hf, _, _ => hf.elim
  | t' :: ts, k :: ks, ws, o, j, hle, hf, hb, hd => by
    have hrr : refRanges (t' :: ts) (k :: ks) ws =
        ((k.range t' (ws.take k.words)).map fun r => (r.1, r.2, k.isMut)).toList ++
          refRanges ts ks (ws.drop k.words) := rfl
    obtain ⟨e', -⟩ := entryVar_head wp bp t' k ws o j (FR + slotsIn (slotW wp (kindLocs ts ks
      (o + k.bytes t')) (j + 1))) (o + k.bytes t') hf.1
      (fun r hr => hb (r.1, r.2, k.isMut) (by rw [hrr]; simp_all)) (Nat.le_refl _)
    simp only [kindLocs, slotW, kindSI, kindW, List.map_cons, CompatAll, List.headD_cons,
      List.tail_cons]
    refine ⟨compat_entry e e' ?_ fun a n b m h1 h2 hw => hd a n h1 (b, m, k.writable)
      (by rw [hrr]; simp [h2]) hw, ?_⟩
    · rw [(ParamKind.loc_toW wp t' k o j _).1]; exact hle
    · exact compatAll_kind wp e ts ks _ _ _ (by
        have : o ≤ o + k.bytes t' := Nat.le_add_right _ _; omega) hf.2
        (fun r hr => hb r (by rw [hrr]; simp [hr]))
        (fun a n h1 r' hr' hw => hd a n h1 r' (by rw [hrr]; simp [hr']) hw)

/-- The parameters of kinds `ks` from offset `o`, entered with region base `bp` and argument words
whose lent ranges end below `bp` and are apart where one is `&mut`, obey the layout invariant up to
the end of their storage. -/
theorem lay_kind (wp : Nat → Bool) (bp : Nat) :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (o j : Nat),
      KindsFit ps ks ws → LentBelow bp ps ks ws → MutSep (refRanges ps ks ws) →
      Lay bp (o + kindFrame ps ks) ps (slotW wp (kindLocs ps ks o) j) (kindSI bp ps ks ws o) (kindW ks)
  | [], [], _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, hf, _, _ => hf.elim
  | _ :: _, [], _, _, _, hf, _, _ => hf.elim
  | t :: ts, k :: ks, ws, o, j, hf, hb, hs => by
    have hrr : refRanges (t :: ts) (k :: ks) ws =
        ((k.range t (ws.take k.words)).map fun r => (r.1, r.2, k.isMut)).toList ++
          refRanges ts ks (ws.drop k.words) := rfl
    rw [hrr] at hs
    have hs2 : MutSep (refRanges ts ks (ws.drop k.words)) := by
      cases h : k.range t (ws.take k.words) <;> simp only [h, Option.map, Option.toList,
        List.nil_append, List.cons_append] at hs
      · exact hs
      · exact hs.2
    have ih := lay_kind wp bp ts ks (ws.drop k.words) (o + k.bytes t) (j + 1) hf.2
      (fun r hr => hb r (by rw [hrr]; simp [hr])) hs2
    simp only [kindFrame, ← Nat.add_assoc] at ih ⊢
    obtain ⟨e, hsingle⟩ := entryVar_head wp bp t k ws o j (FR + slotsIn (slotW wp (kindLocs ts ks
      (o + k.bytes t)) (j + 1))) (o + k.bytes t + kindFrame ts ks) hf.1
      (fun r hr => hb (r.1, r.2, k.isMut) (by rw [hrr]; simp_all)) (Nat.le_add_right _ _)
    simp only [kindLocs, slotW, kindSI, kindW, List.map_cons, Lay, List.headD_cons, List.tail_cons]
    refine ⟨?_, compatAll_kind wp e ts ks _ _ _ ?_ hf.2 (fun r hr => hb r (by rw [hrr]; simp [hr]))
      fun a n h1 r' hr' hw => ?_, ih⟩
    · exact hsingle.mono (by omega)
    · rw [(ParamKind.loc_toW wp t k o j _).1, (ParamKind.loc_toW wp t k o j _).2]; exact Nat.le_refl _
    · have hm : k.writable = k.isMut ∨ k = .word := by cases k <;> simp [ParamKind.writable, ParamKind.isMut]
      rcases hm with hm | rfl
      · cases h : k.range t (ws.take k.words) with
        | none => simp [h] at h1
        | some r =>
          simp only [h, Option.map, Option.toList, List.cons_append] at hs h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, -⟩ := h1
          exact hs.1 _ hr' (by rw [← hm]; exact hw)
      · simp [ParamKind.range] at h1

/-! ## The other static facts -/

/-- Every parameter's storage starts at or above `lo` when the region base and every lent range do. -/
theorem above_kind {lo bp : Nat} (hbp : lo ≤ bp) :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (o : Nat), KindsFit ps ks ws →
      (∀ r ∈ refRanges ps ks ws, lo ≤ r.1) → Above lo (kindSI bp ps ks ws o)
  | [], _, _, _, _, _ => by intro s hs; simp [kindSI] at hs
  | _ :: _, [], _, _, _, _ => by intro s hs; simp [kindSI] at hs
  | t :: ts, k :: ks, ws, o, hf, hr => by
    have hrr : refRanges (t :: ts) (k :: ks) ws =
        ((k.range t (ws.take k.words)).map fun r => (r.1, r.2, k.isMut)).toList ++
          refRanges ts ks (ws.drop k.words) := rfl
    simp only [kindSI]
    refine Above.cons ⟨?_, fun f A2 e => by cases k <;> simp [ParamKind.si] at e⟩
      (above_kind hbp ts ks _ _ hf.2 fun r h => hr r (by rw [hrr]; simp [h]))
    have hf1 := hf.1
    cases k with
    | word => simp [ParamKind.si]; omega
    | ref m =>
      rcases ws with _ | ⟨a, ws⟩
      · simp [ParamKind.words] at hf1
      · simpa [ParamKind.si] using hr (a.toNat, t.size, (ParamKind.ref m).isMut)
          (by rw [hrr]; simp [ParamKind.range, ParamKind.words])
    | slice m =>
      rcases ws with _ | ⟨a, _ | ⟨c, ws⟩⟩
      · simp [ParamKind.words] at hf1
      · simp [ParamKind.words] at hf1
      · simpa [ParamKind.si] using hr (a.toNat, sliceBytes t c.toNat, (ParamKind.slice m).isMut)
          (by rw [hrr]; simp [ParamKind.range, ParamKind.words])

/-- No parameter's storage has a hole at the entry. -/
theorem kindSI_hole (bp : Nat) :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (o i : Nat),
      ((kindSI bp ps ks ws o).getD i default).hole = none
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | t :: ts, k :: ks, ws, o, i => by
    cases i with
    | zero => cases k <;> rfl
    | succ i => simpa [kindSI] using kindSI_hole bp ts ks (ws.drop k.words) (o + k.bytes t) i

/-- Only a slice parameter has an extent at the entry. -/
theorem kindSI_ext (bp : Nat) :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (o i : Nat),
      ((kindSI bp ps ks ws o).getD i default).ext ≠ none → ∃ m, ks.getD i .word = .slice m
  | [], _, _, _, _, h => absurd rfl h
  | _ :: _, [], _, _, _, h => absurd rfl h
  | t :: ts, k :: ks, ws, o, i, h => by
    cases i with
    | zero => cases k <;> simp [kindSI, ParamKind.si] at h ⊢
    | succ i => simpa using kindSI_ext bp ts ks (ws.drop k.words) (o + k.bytes t) i (by simpa [kindSI] using h)

/-- A predicate that holds of every slice parameter holds of every parameter with an extent. -/
theorem vs_kind {bp : Nat} {ps : List Ty} {ks : List ParamKind} {ws : List UInt64} {o : Nat}
    {P : Nat → Bool} (h : ∀ i m, ks.getD i .word = .slice m → P i = true) :
    VS (kindSI bp ps ks ws o) P := fun i hi => by
  obtain ⟨m, hm⟩ := kindSI_ext bp ps ks ws o i hi; exact h i m hm

/-- No parameter location is a frame slot before `slotW` moves the marked ones there. -/
theorem kindLocs_base? : ∀ (ps : List Ty) (ks : List ParamKind) (o i : Nat),
    ((kindLocs ps ks o).getD i default).base? = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | t :: ts, k :: ks, o, i => by
    cases i with
    | zero => cases k <;> rfl
    | succ i => simpa [kindLocs] using kindLocs_base? ts ks (o + k.bytes t) i

/-- The entry's frame slots are numbered as the lowering requires. -/
theorem slotsOk_kind (wp : Nat → Bool) (ps : List Ty) (ks : List ParamKind) (o j : Nat) :
    SlotsOk (slotW wp (kindLocs ps ks o) j) :=
  SlotsOk.slotW wp _ j (kindLocs_base? ps ks o)

end Millipede.Comp.X64
