module

public import Millipede.Compile.LowerPair2

@[expose] public section

/-!
# Scoped borrows as pointers

A borrow `borrowShr p body k`, written `&p`, or `borrowMut p body k`, written `&mut p`, stores the
address of `p` in an 8-byte slot at the watermark. The binder's location is `Loc.ref` and its
storage is `p`'s storage, so nothing is copied when the borrow begins or ends. When `p` is a whole
variable that is owned in memory or is itself a reference, the binder shares that variable's
location instead, so nothing is stored when the borrow begins and the body reaches `p` exactly as
the lender does. Two such variables are the one case in which the layout lets two slots overlap.

Under `&p` the body reads `p` in place, and nothing writes `p` while the body runs. The lender is
outside the body's block and so read-only, the binder is a `&` binder and never written, and every
other writable variable's storage is disjoint from the lender's.

Under `&mut p` the body writes `p` in place through the binder, so the lender's source value at `p`
is stale until the write-back when the borrow ends. The refinement records the lent place as a hole
in the lender, whose value is then represented by its bytes outside the hole only. Every access the
body makes to the lender avoids the hole, because the borrow checker forbids the use of an
overlapping place and places with non-overlapping paths have disjoint storage. The body hands back
the binder itself in place, so when the borrow ends the bytes of the place represent the
handed-back value, and the memory represents the write-back `p.set env v` without any copy.

The design of references is described in doc/design/memory.md.
-/

namespace Millipede.Flat

/-! ## Reference slots -/

/-- `x` is in some variable's pointer slot. -/
def RefSlot (bp : Nat) : List Ty → List Loc → Nat → Prop
  | _ :: ts, l :: locs, x => (∃ o w, l.ptr = some (o, w) ∧ InR (bp + o) w x) ∨ RefSlot bp ts locs x
  | _, _, _ => False

/-- The root variable of a place. -/
def _root_.Millipede.Place.rootMem {varTypes : List Ty} : {t : Ty} → (p : Place varTypes t) → Mem p.rootTy varTypes
  | _, .var m => m
  | _, .field p _ => p.rootMem
  | _, .index (dflt := _) p _ => p.rootMem
  | _, .slot (dflt := _) p _ => p.rootMem
  | _, .range p _ _ => p.rootMem
  | _, .pair2 (dflt := _) p _ _ => p.rootMem
  | _, .rangeS m _ _ => m
  | _, .pair2S (dflt := _) m _ _ => m

@[simp] theorem _root_.Millipede.Place.rootMem_idx {varTypes : List Ty} {t : Ty} (p : Place varTypes t) :
    p.rootMem.idx = p.root := by
  induction p with
  | var m => rfl
  | field p _ ih => exact ih
  | index p _ ih => exact ih
  | slot p _ ih => exact ih
  | range p _ _ ih => exact ih
  | pair2 p _ _ ih => exact ih
  | rangeS => rfl
  | pair2S => rfl

/-! ## Pushing a reference binder -/

/-- Every pointer slot is away from `[A, A + sz)`. -/
def RefsAway (bp A sz : Nat) : List Ty → List Loc → Prop
  | _ :: ts, l :: locs => (∀ o w, l.ptr = some (o, w) → Disj (bp + o) w A sz) ∧ RefsAway bp A sz ts locs
  | _, _ => True

theorem RefsAway.of_get {bp A sz : Nat} : ∀ {varTypes : List Ty} {locs : List Loc},
    (∀ (T : Ty) (m : Mem T varTypes) (o w : Nat), (locs.getD m.idx default).ptr = some (o, w) →
      Disj (bp + o) w A sz) →
    RefsAway bp A sz varTypes locs
  | t :: ts, l :: locs, h => ⟨fun o w e => h t .here o w (by simpa [Mem.idx] using e),
      RefsAway.of_get fun T m o w e => h T (.there m) o w (by simpa [Mem.idx] using e)⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

/-- Storage inside one piece of a variable's storage is away from every pointer slot. -/
theorem Lay.refsAway {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool}
    {T : Ty} (hl : Lay bp n varTypes locs S W) (m : Mem T varTypes) {A sz : Nat}
    (hh : (S.getD m.idx default).Holds T A sz) : RefsAway bp A sz varTypes locs := by
  refine RefsAway.of_get fun T' m' o w e => ?_
  by_cases he : m'.idx = m.idx
  · exact ((hl.var m).ptrOut o w (by rw [← he]; exact e)).holds hh
  · exact ((hl.pair m' m he).2.1 o w e).holds hh

/-- A reference binder for the storage `[A, A + sz)` below the watermark, with its slot at `o ≥ n`.
The storage is all of a value of type `s`, or the extent `E` of a slice view. The layout extends
when every pointer slot is away from that storage and, if the binder is writable, that storage is
no variable's visible storage. -/
theorem Lay.pushRefE {bp n : Nat} (s : Ty) (b : Bool) (E : Option Nat) {varTypes : List Ty} {locs : List Loc}
    {S : List SI} {W : List Bool} {o m A : Nat} (hl : Lay bp n varTypes locs S (Flat.noW W)) (ho : n ≤ o)
    (hom : o + 8 ≤ m) {bl : Blocks} (hbase : bl.cur.base.toNat = bp) (hc : o + 8 ≤ bl.cur.size)
    (hv : LiveS bl (bp + n) varTypes S) (hAl : (SI.mk A none E none).Live bl (bp + n) s)
    (hrs : RefsAway bp A ((SI.mk A none E none).sz s) varTypes locs)
    (hw : b = true → ∀ x, InR A ((SI.mk A none E none).sz s) x → ¬ Vis bp varTypes locs S x) :
    Lay bp m (s :: varTypes) (.ref o :: locs) (⟨A, none, E, none⟩ :: S) (b :: Flat.noW W) := by
  refine ⟨⟨by simp [Loc.off, Loc.size]; omega, ⟨rfl, (SI.Out_mk.1 (hAl.out (by omega) (by omega)))⟩, fun _ => rfl,
    fun H h => by cases h⟩, ?_, hl.mono (by omega)⟩
  show CompatAll bp s (.ref o) ⟨A, none, E, none⟩ b varTypes locs S (Flat.noW W)
  induction varTypes generalizing locs S W with
  | nil => trivial
  | cons t ts ih =>
    cases locs with
    | nil => trivial
    | cons l locs =>
      cases S with
      | nil => trivial
      | cons s' S =>
        have h1 := hl.1.slotLe
        have h2 := hv.1
        have hrest := hl.2.2
        rw [noW_tail] at hrest
        refine ⟨⟨.inl (Or.inr (show l.off + l.size t ≤ o by omega)), (fun o' w e => ?_),
          (fun o' w e => by rw [SI.Out_mk]; exact hrs.1 o' w e),
          (fun hb x hx hx' => ?_), (fun hb x hx hx' => ?_)⟩, ?_⟩
        · simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact h2.out (by omega) (by omega)
        · rw [SI.In_mk] at hx
          exact Classical.byContradiction fun hc => hw hb x hx (Or.inl ⟨hx', hc⟩)
        · rw [noW_headD] at hb; cases hb
        · rw [noW_tail]
          exact ih hrest hv.2 hrs.2 (fun hb x hx hv => hw hb x hx (Or.inr (Or.inr hv)))

/-- A reference binder for the storage `[A, A + s.size)`, which is `Lay.pushRefE` without an
extent. -/
theorem Lay.pushRef {bp n : Nat} (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {o m A : Nat} (hl : Lay bp n varTypes locs S (Flat.noW W)) (ho : n ≤ o) (hom : o + 8 ≤ m)
    {bl : Blocks} (hbase : bl.cur.base.toNat = bp) (hc : o + 8 ≤ bl.cur.size)
    (hv : LiveS bl (bp + n) varTypes S) (hAl : (SI.mk A none none none).Live bl (bp + n) s)
    (hrs : RefsAway bp A s.size varTypes locs)
    (hw : b = true → ∀ x, InR A s.size x → ¬ Vis bp varTypes locs S x) :
    Lay bp m (s :: varTypes) (.ref o :: locs) (⟨A, none, none, none⟩ :: S) (b :: Flat.noW W) :=
  Lay.pushRefE s b none hl ho hom hbase hc hv hAl (by simpa using hrs) (by simpa using hw)

/-! ## Holes -/

/-- Give variable number `i` the hole `H`. -/
def setHoleAt : List SI → Nat → Hole → List SI
  | [], _, _ => []
  | s :: S, 0, H => { s with hole := some H } :: S
  | s :: S, i + 1, H => s :: setHoleAt S i H

/-- A hole changes neither where a variable's storage is nor its extent, so storage stays live. -/
theorem LiveS.setHoleAt {bl : Blocks} {free : Nat} : ∀ {varTypes : List Ty} {S : List SI} (i : Nat)
    (H : Hole), LiveS bl free varTypes S → LiveS bl free varTypes (setHoleAt S i H)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | _ :: _, _ :: _, 0, _, h => ⟨h.1, h.2⟩
  | _ :: _, _ :: _, i + 1, H, h => ⟨h.1, LiveS.setHoleAt i H h.2⟩

theorem setHoleAt_getD_A : ∀ (S : List SI) (i j : Nat) (H : Hole),
    ((setHoleAt S i H).getD j default).A = (S.getD j default).A
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, _ => rfl
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: S, i + 1, j + 1, H => by simpa [setHoleAt] using setHoleAt_getD_A S i j H

theorem setHoleAt_getD_ext : ∀ (S : List SI) (i j : Nat) (H : Hole),
    ((setHoleAt S i H).getD j default).ext = (S.getD j default).ext
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, _ => rfl
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: S, i + 1, j + 1, H => by simpa [setHoleAt] using setHoleAt_getD_ext S i j H

theorem setHoleAt_getD_snd : ∀ (S : List SI) (i j : Nat) (H : Hole),
    ((setHoleAt S i H).getD j default).snd = (S.getD j default).snd
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, _ => rfl
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: S, i + 1, j + 1, H => by simpa [setHoleAt] using setHoleAt_getD_snd S i j H

theorem setHoleAt_getD_at (S : List SI) (i j : Nat) (H : Hole) (k : Nat) :
    ((setHoleAt S i H).getD j default).at k = (S.getD j default).at k := by
  simp only [SI.at, setHoleAt_getD_snd, setHoleAt_getD_A]

theorem setHoleAt_getD_In (S : List SI) (i j : Nat) (H : Hole) (T : Ty) (x : Nat) :
    ((setHoleAt S i H).getD j default).In T x ↔ (S.getD j default).In T x := by
  simp only [SI.In, setHoleAt_getD_at, SI.sz, SI.lim, setHoleAt_getD_ext]

theorem VS.setHole {S : List SI} {P : Nat → Bool} (i : Nat) (H : Hole) (h : VS S P) :
    VS (setHoleAt S i H) P := fun j hj => h j (by rwa [setHoleAt_getD_ext] at hj)

theorem setHoleAt_getD_same : ∀ (S : List SI) (i : Nat) (H : Hole), i < S.length →
    ((setHoleAt S i H).getD i default).hole = some H
  | _ :: _, 0, _, _ => rfl
  | _ :: S, i + 1, H, h => by simpa [setHoleAt] using setHoleAt_getD_same S i H (by simp at h; omega)
  | [], _, _, h => by simp at h

theorem setHoleAt_getD_ne : ∀ (S : List SI) (i j : Nat) (H : Hole), j ≠ i →
    (setHoleAt S i H).getD j default = S.getD j default
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: S, i + 1, j + 1, H, h => by
    simpa [setHoleAt] using setHoleAt_getD_ne S i j H (by omega)

theorem CompatAll.setHole_noW {bp : Nat} {t : Ty} {l : Loc} {s : SI} {w : Bool} :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} (i : Nat) (H : Hole),
    CompatAll bp t l s w ts locs S W → CompatAll bp t l s false ts locs (setHoleAt S i H) (noW W)
  | _ :: _, _ :: _, s' :: S, W, i, H, h => by
    cases i with
    | zero =>
      refine ⟨?_, by rw [noW_tail]; exact h.2.mono_noW⟩
      rw [noW_headD]
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, (fun e => by cases e), (fun e => by cases e)⟩
    | succ i =>
      refine ⟨by rw [noW_headD]; exact h.1.noW, ?_⟩
      rw [noW_tail]; exact CompatAll.setHole_noW i H h.2
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, _, _ => trivial

theorem CompatAll.headHole_noW {bp : Nat} {t : Ty} {l : Loc} {s : SI} {w : Bool} (H : Option Hole) :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    CompatAll bp t l s w ts locs S W → CompatAll bp t l { s with hole := H } false ts locs S (Flat.noW W)
  | _ :: _, _ :: _, _ :: _, W, h => by
    refine ⟨by rw [noW_headD]; exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, (fun e => by cases e),
      (fun e => by cases e)⟩, ?_⟩
    rw [noW_tail]; exact CompatAll.headHole_noW H h.2
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial

/-- Lending a place of a writable variable with `&mut`. Inside the borrow, the variable is
read-only and the place is its hole. -/
theorem Lay.setHole {bp n : Nat} : ∀ {T : Ty} {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} (m : Mem T varTypes) (H : Hole), Lay bp n varTypes locs S W →
    (∀ x, InR H.a H.len x → (S.getD m.idx default).In T x) →
    HoleOK (S.getD m.idx default) T H →
    Lay bp n varTypes locs (setHoleAt S m.idx H) (Flat.noW W)
  | _, _ :: _, _ :: _, s :: S, W, .here, H, hl, h1, hok => by
    refine ⟨?_, ?_, by rw [noW_tail]; exact hl.2.2.noW⟩
    · rw [noW_headD]
      exact ⟨hl.1.1, hl.1.2.1, (fun e => by cases e), fun H' e => by
        simp only [Option.some.injEq] at e; subst e
        exact ⟨h1, hok⟩⟩
    · rw [noW_headD, noW_tail]
      exact CompatAll.headHole_noW (some H) hl.2.1
  | _, _ :: _, _ :: _, s :: S, W, .there m, H, hl, h1, hok => by
    simp only [Mem.idx] at h1 hok ⊢
    refine ⟨by rw [noW_headD]; exact hl.1.noW, ?_, ?_⟩
    · rw [noW_headD, noW_tail]
      exact CompatAll.setHole_noW m.idx H hl.2.1
    · rw [noW_tail]
      have e : ((s :: S).getD (m.idx + 1) default) = S.getD m.idx default := by simp
      rw [e] at h1 hok
      exact Lay.setHole m H hl.2.2 h1 hok
  | _, _ :: _, [], _, _, _, _, hl, _, _ => hl.elim
  | _, _ :: _, _ :: _, [], _, _, _, hl, _, _ => hl.elim

/-- A representation without the hole is one with it. -/
theorem MEnvRel.setHole {h : Heap} {bp : Nat} : ∀ {varTypes : List Ty} {env : Env varTypes} {locs : List Loc}
    {S : List SI} (i : Nat) (H : Hole), (S.getD i default).hole = none →
    MEnvRel h bp env locs S → MEnvRel h bp env locs (setHoleAt S i H)
  | _, .nil, _, _, _, _, _, _ => trivial
  | _, .cons _ _, _ :: _, s :: S, 0, H, hs, hr => by
    obtain ⟨hv, hp, hr⟩ := hr
    have hs' : s.hole = none := hs
    refine ⟨fun hns => ?_, hp, hr⟩
    obtain ⟨B, hB, hm, hx⟩ := hv hns
    exact ⟨B, hB, fun i hi _ => hm i (by simpa [SI.sz, SI.lim] using hi) (by simp [SI.inHole, hs']),
      fun e he hsn => hx e he hsn⟩
  | _, .cons _ _, _ :: _, s :: S, i + 1, H, hs, hr =>
    ⟨hr.1, hr.2.1, MEnvRel.setHole i H (by simpa using hs) hr.2.2⟩
  | _, .cons _ _, [], _, _, _, _, hr => hr.elim
  | _, .cons _ _, _ :: _, [], _, _, _, hr => hr.elim

/-! ## Visible storage, by variable -/

theorem Vis.mem {bp : Nat} : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {x : Nat},
    Vis bp varTypes locs S x →
    (∃ (T : Ty) (m : Mem T varTypes), (S.getD m.idx default).In T x ∧
      ¬ (S.getD m.idx default).inHole x) ∨ RefSlot bp varTypes locs x
  | t :: _, _ :: _, _ :: _, _, Or.inl h => Or.inl ⟨t, .here, h⟩
  | _ :: _, _ :: _, _ :: _, _, Or.inr (Or.inl h) => Or.inr (Or.inl h)
  | _ :: _, _ :: _, _ :: _, _, Or.inr (Or.inr h) => by
    rcases Vis.mem h with ⟨T, m, hm⟩ | hr
    · exact Or.inl ⟨T, .there m, by simpa [Mem.idx] using hm⟩
    · exact Or.inr (Or.inr hr)
  | [], _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem RefsAway.not_refSlot {bp A sz : Nat} : ∀ {varTypes : List Ty} {locs : List Loc} {x : Nat},
    RefsAway bp A sz varTypes locs → InR A sz x → ¬ RefSlot bp varTypes locs x
  | _ :: _, _ :: _, x, ha, hx, Or.inl ⟨o, w, e, h⟩ => by
    have := ha.1 o w e; unfold InR Disj at *; omega
  | _ :: _, _ :: _, x, ha, hx, Or.inr h => RefsAway.not_refSlot ha.2 hx h
  | [], _, _, _, _, h => h
  | _ :: _, [], _, _, _, h => h

theorem Vis.of_mem {bp : Nat} : ∀ {varTypes : List Ty} {locs : List Loc} {S : List SI} {x : Nat} {T : Ty}
    (m : Mem T varTypes), locs.length = varTypes.length → S.length = varTypes.length →
    (S.getD m.idx default).In T x → ¬ (S.getD m.idx default).inHole x → Vis bp varTypes locs S x
  | _ :: _, _ :: _, _ :: _, _, _, .here, _, _, h1, h2 => Or.inl ⟨h1, h2⟩
  | _ :: _, _ :: _, _ :: _, _, _, .there m, hρ, hS, h1, h2 =>
    Or.inr (Or.inr (Vis.of_mem m (by simpa using hρ) (by simpa using hS) h1 h2))
  | _ :: _, [], _, _, _, _, hρ, _, _, _ => by simp at hρ
  | _ :: _, _ :: _, [], _, _, _, _, hS, _, _ => by simp at hS

/-! ## Binding a borrow at the lender's location -/

theorem CompatAll.of_get {bp : Nat} {t : Ty} {l : Loc} {s : SI} {w : Bool} :
    ∀ {ts : List Ty} {locs : List Loc} {S : List SI} {W : List Bool},
    locs.length = ts.length → S.length = ts.length →
    (∀ (T : Ty) (m : Mem T ts), Compat bp t l s w T (locs.getD m.idx default) (S.getD m.idx default)
      (W.getD m.idx false)) →
    CompatAll bp t l s w ts locs S W
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, W, hρ, hS, h =>
    ⟨by rw [headD_eq_getD]; exact h _ .here,
     CompatAll.of_get (by simpa using hρ) (by simpa using hS) fun T m => by
       rw [tail_getD]; exact h T (.there m)⟩
  | _ :: _, [], _, _, hρ, _, _ => by simp at hρ
  | _ :: _, _ :: _, [], _, _, hS, _ => by simp at hS

theorem _root_.Millipede.Place.alias?_some {varTypes : List Ty} {t : Ty} {p : Place varTypes t} {locs : List Loc}
    {l : Loc} (h : p.alias? locs = some l) :
    ∃ m : Mem t varTypes, p = .var m ∧ locs.getD m.idx default = l ∧ ((∃ o, l = .own o) ∨ ∃ o, l = .ref o) := by
  cases p with
  | var m =>
    refine ⟨m, rfl, ?_⟩
    unfold Place.alias? at h
    cases hl : locs.getD m.idx default <;> simp only [hl] at h <;> cases h <;> simp
  | _ => simp [Place.alias?] at h

theorem _root_.Millipede.Place.bindLoc_none {varTypes : List Ty} {t : Ty} {p : Place varTypes t} {locs : List Loc}
    (h : p.alias? locs = none) (o : Nat) : p.bindLoc locs o = p.refLoc o := by
  simp [Place.bindLoc, h]

theorem _root_.Millipede.Place.bindLoc_some {varTypes : List Ty} {t : Ty} {p : Place varTypes t} {locs : List Loc}
    {l : Loc} (h : p.alias? locs = some l) (o : Nat) : p.bindLoc locs o = l := by
  simp [Place.bindLoc, h]

theorem _root_.Millipede.Place.bindLoc_slotRel {varTypes : List Ty} {t : Ty} (p : Place varTypes t)
    (locs : List Loc) (o : Nat) (f : Frame) (T : Ty) (v : T.carrier)
    (s : SI) : SlotRel f T v s (p.bindLoc locs o) := by
  rcases p.bindLoc_cases locs o with ⟨_, e⟩ | ⟨_, e⟩ | e <;> rw [e] <;> trivial

/-- The type of a variable is determined by its position. -/
theorem _root_.Millipede.Mem.ty_eq : ∀ {t t' : Ty} {varTypes : List Ty} (m : Mem t varTypes) (m' : Mem t' varTypes),
    m.idx = m'.idx → t = t'
  | _, _, _ :: _, .here, .here, _ => rfl
  | _, _, _ :: _, .there m, .there m', h => Mem.ty_eq m m' (by simpa [Mem.idx] using h)
  | _, _, _ :: _, .here, .there _, h => by simp [Mem.idx] at h
  | _, _, _ :: _, .there _, .here, h => by simp [Mem.idx] at h

theorem SI.Out_iff_mk {s : SI} {t : Ty} {a len : Nat} (hE : s.ext = none) (hP : s.snd = none) :
    s.Out t a len ↔ (SI.mk s.A none none none).Out t a len := by
  unfold SI.Out SI.sz SI.lim; simp only [hP, hE]

/-- A binder at the location `.own o` of the whole owned variable `mv` it borrows. Its storage is
the variable's, every other slot is disjoint from it or shares it as the lender's does, and when the
binder is writable no variable sees that storage. -/
theorem Lay.pushOwn {bp n : Nat} (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc} {S : List SI}
    {W : List Bool} {m' o : Nat} (hl : Lay bp n varTypes locs S (Flat.noW W)) (mv : Mem s varTypes)
    (hm : locs.getD mv.idx default = .own o) (hnm : n ≤ m')
    (hw : b = true → ∀ x, InR (bp + o) s.size x → ¬ Vis bp varTypes locs S x) :
    Lay bp m' (s :: varTypes) (.own o :: locs) (⟨bp + o, none, none, none⟩ :: S) (b :: Flat.noW W) := by
  have hv := hl.var mv
  rw [hm] at hv
  obtain ⟨hv1, ⟨hA, hE, hP⟩, -, -⟩ := hv
  simp only [Loc.off, Loc.size] at hv1
  have hlen := hl.length
  have hOut : ∀ a len, (S.getD mv.idx default).Out s a len →
      (SI.mk (bp + o) none none none).Out s a len := fun a len h => by
    rw [← hA]; exact (SI.Out_iff_mk hE hP).1 h
  have hvis : ∀ T (m : Mem T varTypes) x, b = true → (SI.mk (bp + o) none none none).In s x →
      (S.getD m.idx default).In T x → (S.getD m.idx default).inHole x := fun T m x hb hx hx' =>
    Classical.byContradiction fun hc =>
      hw hb x (by simpa using hx) (Vis.of_mem m hlen.1 hlen.2 hx' hc)
  refine ⟨⟨by simp only [Loc.off, Loc.size]; omega, ⟨rfl, rfl, rfl⟩, fun _ => rfl,
    fun H h => by cases h⟩, CompatAll.of_get hlen.1 hlen.2 fun T m => ?_, hl.mono hnm⟩
  rw [List.headD_cons, List.tail_cons, noW_getD]
  by_cases he : m.idx = mv.idx
  · rw [he, hm]
    exact ⟨.inr rfl, (fun _ _ e => by cases e), (fun _ _ e => by cases e),
      fun hb x hx hx' => by have := hvis T m x hb hx; rw [he] at this; exact this hx',
      fun e => by cases e⟩
  · have hc := hl.pair mv m (Ne.symm he)
    rw [hm] at hc
    exact ⟨hc.1, (fun _ _ e => by cases e), fun o' w e => hOut _ _ (hc.2.2.1 o' w e),
      fun hb x hx hx' => hvis T m x hb hx hx', fun e => by cases e⟩

/-- A binder at the location `.ref o` of the whole reference variable `mv` it borrows, which has no
extent. Its storage is the variable's, every other slot is disjoint from its pointer slot or shares
it as the lender's does, and when the binder is writable no variable sees that storage. -/
theorem Lay.pushRefAlias {bp n : Nat} (s : Ty) (b : Bool) {varTypes : List Ty} {locs : List Loc}
    {S : List SI} {W : List Bool} {m' o : Nat} (hl : Lay bp n varTypes locs S (Flat.noW W)) (mv : Mem s varTypes)
    (hm : locs.getD mv.idx default = .ref o) (hE : (S.getD mv.idx default).ext = none) (hnm : n ≤ m')
    (hw : b = true → ∀ x, InR (S.getD mv.idx default).A s.size x → ¬ Vis bp varTypes locs S x) :
    Lay bp m' (s :: varTypes) (.ref o :: locs)
      (⟨(S.getD mv.idx default).A, none, none, none⟩ :: S) (b :: Flat.noW W) := by
  have hv := hl.var mv
  rw [hm] at hv
  obtain ⟨hv1, ⟨hP, hD⟩, -, -⟩ := hv
  simp only [Loc.off, Loc.size] at hv1
  rw [SI.sz_none hE] at hD
  have hlen := hl.length
  have hvis : ∀ T (m : Mem T varTypes) x, b = true →
      (SI.mk (S.getD mv.idx default).A none none none).In s x →
      (S.getD m.idx default).In T x → (S.getD m.idx default).inHole x := fun T m x hb hx hx' =>
    Classical.byContradiction fun hc =>
      hw hb x (by simpa using hx) (Vis.of_mem m hlen.1 hlen.2 hx' hc)
  refine ⟨⟨by simp only [Loc.off, Loc.size]; omega, ⟨rfl, by simpa using hD⟩,
    fun _ => rfl, fun H h => by cases h⟩, CompatAll.of_get hlen.1 hlen.2 fun T m => ?_, hl.mono hnm⟩
  rw [List.headD_cons, List.tail_cons, noW_getD]
  by_cases he : m.idx = mv.idx
  · obtain rfl := Mem.ty_eq m mv he
    rw [he, hm]
    have hO : (S.getD mv.idx default).Out T (bp + o) 8 := (SI.Out_iff_mk hE hP).2 (by simpa using hD)
    refine ⟨.inr rfl, fun o' w e => ?_, fun o' w e => ?_,
      fun hb x hx hx' => by have := hvis T m x hb hx; rw [he] at this; exact this hx',
      fun e => by cases e⟩
    · simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact hO
    · simp only [Loc.ptr, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      simpa using hD
  · have hc := hl.pair mv m (Ne.symm he)
    rw [hm] at hc
    exact ⟨hc.1, hc.2.1, fun o' w e => (SI.Out_iff_mk hE hP).1 (hc.2.2.1 o' w e),
      fun hb x hx hx' => hvis T m x hb hx hx', fun e => by cases e⟩

section
variable {run : RunSetting} {bl : Blocks}

/-- Storing the address in `RA` into the slot at `bp + n`. -/
theorem store_ptr {n bp A : Nat} {f : Frame} {h : Heap} (hf : f BP = UInt64.ofNat bp)
    (hRA : f RA = UInt64.ofNat A) (hL : bl.Covers (bp + n) (bp + n + 8))
    (hU : bp + n + 8 ≤ UInt64.size) :
    Runs run bl (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RA)) f h f
      (wr h (bp + n) (natBytes 8 (UInt64.ofNat A).toNat)) :=
  Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (b := 8) hL (by omega) hf)) rfl (by
    simp only [eval_slot, hf, hRA, ofNat_add_ofNat]; rw [store64_eq])

theorem ptr_bytes (h : Heap) (bp n A : Nat) (hU : bp + n + 8 ≤ UInt64.size) :
    decodeLE (rd (wr h (bp + n) (natBytes 8 (UInt64.ofNat A).toNat)) (bp + n) 8) = UInt64.ofNat A := by
  have := rd_wr h (bp + n) (natBytes 8 (UInt64.ofNat A).toNat) (by simp; omega)
  rw [natBytes_length] at this
  rw [this, decodeLE_natBytes8]

theorem _root_.Millipede.Place.slotW_contig {varTypes : List Ty} {t : Ty} (p : Place varTypes t)
    (hc : p.contig = true) : p.slotW = 8 := by
  cases p <;> first | rfl | simp [Place.contig] at hc

theorem refStore_contig {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (n : Nat)
    (hc : p.contig = true) :
    refStore p locs n = .store .w64 (.slot BP) (UInt64.ofNat n) (.slot RA) := by
  cases p <;> first | rfl | simp [Place.contig] at hc

theorem _root_.Millipede.Place.refLoc_contig {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (n : Nat)
    (hc : p.contig = true) : p.refLoc n = .ref n := by
  cases p <;> first | rfl | simp [Place.contig] at hc

section
variable {varTypes : List Ty} {t u v : Ty} {p : Place varTypes t} {k : Exp [] (u :: varTypes) v} {tm : Tl}
  {W : List Bool} {locs : List Loc} {S : List SI} {n d bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
  {w : World}

theorem MHyp.borrowShrK {body : Exp [] (t :: varTypes) u}
    {shape : FrameShape} (H : MHyp run bl (.borrowShr p body k) tm shape d env f h w) :
    ArmOk (.borrowShr p body k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2, avoids := fun _ _ h => h.2.2 }

theorem MHyp.borrowMutK {body : Exp [] (t :: varTypes) (.pair u t)}
    {shape : FrameShape} (H : MHyp run bl (.borrowMut p body k) tm shape d env f h w) :
    ArmOk (.borrowMut p body k) k tm shape.writable :=
  { conf := by have := H.conf; cases tm <;> first | exact k.conf_none | simpa [Exp.Conf] using this,
    restr := H.restr.2.2, lawful := H.lawful.2.2, frozen := H.frozen.2.2,
    avoids := fun _ _ h => h.2.2 }

end

/-- The frame of a borrow's body: the caller's frame `shape` with one more binder, the reference at
location `refLoc` with run-time knowledge `refInfo`, which lies on top of the lender's storage
`lender`, with write permission `mutable` and a region of `frameBytes` bytes. -/
def FrameShape.bindRef (shape : FrameShape) (refLoc : Loc) (refInfo : SI) (lender : List SI)
    (mutable : Bool) (frameBytes : Nat) : FrameShape :=
  { locations := refLoc :: shape.locations
    slotInfo := refInfo :: lender
    writable := mutable :: noW shape.writable
    frameBase := shape.frameBase
    frameBytes := frameBytes }

/-- `omega` on goals about a borrow body's frame, whose fields it reads through
`FrameShape.bindRef`. -/
local macro "omega_bind" : tactic =>
  `(tactic| first | omega | (simp only [FrameShape.bindRef] at *; omega))

/-- The setup of a borrow of `p` in a state that satisfies `MHyp`. The code that begins the borrow
reaches `f₂` and `H₁`, keeping `BP` and changing no byte below the watermark. The binder, at
location `l₀`, which is `p.bindLoc locs n`, with run-time knowledge `s₀`, is laid out on top of the
lender's storage `S'`, which is `S` for a shared borrow and `S` with the lent place's hole for a
mutable one, and `H₁` represents the environment with the place's value bound. -/
structure BorrowSetup (p : Place varTypes t) (l₀ : Loc) (wd : Nat) (b : Bool) (locs : List Loc)
    (S S' : List SI) (W : List Bool) (n bp : Nat) (env : Env varTypes) (f : Frame) (h : Heap)
    (f₂ : Frame) (H₁ : Heap) (s₀ : SI) : Prop where
  addr : Runs run bl (borrowSet p locs n) f h f₂ H₁ ∧ f₂ BP = f BP
  below : ∀ x, InLive bl x → x < bp + n ∨ bp + bl.cur.size ≤ x → H₁ (UInt64.ofNat x) = h (UInt64.ofNat x)
  lay : Lay bp (n + wd) (t :: varTypes) (l₀ :: locs) (s₀ :: S') (b :: noW W)
  nohole : s₀.hole = none
  envRel : MEnvRel H₁ bp (.cons (p.get env) env) (l₀ :: locs) (s₀ :: S')
  live : LiveS bl (bp + (n + wd)) (t :: varTypes) (s₀ :: S')

/-- The code that begins a borrow of a place that is not a whole owned variable: its address, then
the store of the reference. -/
theorem borrowSet_ref {p : Place varTypes t} {locs : List Loc} {n : Nat} {f f₁ f₂ : Frame} {h H₁ : Heap}
    (hno : p.alias? locs = none) (h1 : Runs run bl (placeAddr p locs) f h f₁ h) (hb1 : f₁ BP = f BP)
    (h2 : Runs run bl (refStore p locs n) f₁ h f₂ H₁) (hb2 : f₂ BP = f BP) :
    Runs run bl (borrowSet p locs n) f h f₂ H₁ ∧ f₂ BP = f BP := by
  have := hb1
  refine ⟨?_, hb2⟩
  simp only [borrowSet, hno]
  exact Runs.seq h1 h2

theorem BorrowSetup.runs {p : Place varTypes t} {l₀ : Loc} {wd : Nat} {b : Bool} {locs : List Loc}
    {S S' : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
    {f₂ : Frame} {H₁ : Heap} {s₀ : SI} (B : BorrowSetup (run := run) (bl := bl) p l₀ wd b locs S S'
      W n bp env f h f₂ H₁ s₀) {u : Ty} {rest : Stmt} {k : List Kont} {w : World} {c : Nat}
    {Q : u.carrier → Frame → Heap → Prop} {prot : Nat → Prop} {r : Out u.carrier}
    {pf : Nat → Prop} (hw : w.halted = false)
    (hp : ∀ x, prot x → InLive bl x → x < bp + n ∨ bp + bl.cur.size ≤ x)
    (hr : MSimAt run bl ⟨rest, k, f₂, H₁, w, c, Blocks.any⟩ k Q prot r pf) :
    MSimAt run bl ⟨.seq (borrowSet p locs n) rest, k, f, h, w, c, Blocks.any⟩ k Q prot r pf :=
  MSimAt.runs hw B.addr.1 B.addr.2 (fun x hx hl => B.below x hl (hp x hx hl)) hr

theorem BorrowSetup.keep {p : Place varTypes t} {l₀ : Loc} {wd : Nat} {b : Bool} {locs : List Loc}
    {S S' : List SI} {W : List Bool} {n bp : Nat} {env : Env varTypes} {f : Frame} {h : Heap}
    {f₂ : Frame} {H₁ : Heap} {s₀ : SI} (B : BorrowSetup (run := run) (bl := bl) p l₀ wd b locs S S'
      W n bp env f h f₂ H₁ s₀) : ∀ x, FR ≤ x → f₂ x = f x :=
  B.addr.1.keep

/-- The address of a whole owned variable is its offset from the base pointer. -/
theorem ownOff_A {varTypes : List Ty} {t : Ty} {locs : List Loc} {S : List SI} {W : List Bool} {n bp : Nat}
    {env : Env varTypes} {A o : Nat} (hl : Lay bp n varTypes locs S W) (mv : Mem t varTypes)
    (hm : locs.getD mv.idx default = .own o) (hA : placeA (.var mv) S env = A) : A = bp + o := by
  have hv := hl.var mv
  rw [hm] at hv
  rw [← hA]; exact hv.2.1.1

/-- A shared borrow `let x := { let r = &p; body }; k`, given the setup of its reference with the
lender's storage unchanged. The body runs with the reference bound read-only, then `k` with the
body's value. The kinds of reference differ only in the setup. -/
theorem msound_borrowShr_of {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t) (body : Exp [] (t :: varTypes) u)
    (k : Exp [] (u :: varTypes) v) {wd : Nat} (hW : p.slotW = wd)
    (setup : ∀ {tm shape d env f h w bl}, MHyp run bl (.borrowShr p body k) tm shape d env f h w →
      ∃ f₂ H₁ s₀, BorrowSetup (run := run) (bl := bl) p (p.bindLoc shape.locations shape.frameBytes) wd false
        shape.locations shape.slotInfo shape.slotInfo shape.writable shape.frameBytes shape.frameBase env f h f₂ H₁ s₀ ∧
        (s₀.ext = none ∨ body.VSafe 0 .none = true))
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowShr p body k) := by
  refine fun tm shape d env kk f h w c bl H => ?_
  have hbL := H.room; have hbase := H.base; have hab := H.live
  have hwd : wd ≤ 16 := by rw [← hW]; cases p <;> simp [Place.slotW]
  simp only [lowerM, hW]
  simp only [Exp.ownData] at hbL
  have hmb := Nat.le_max_left body.ownData k.ownData
  have hmk := Nat.le_max_right body.ownData k.ownData
  obtain ⟨f₂, H₁, s₀, B, hV0⟩ := setup H
  have hfb₂ : f₂ BP = UInt64.ofNat shape.frameBase := B.addr.2.trans H.bpOk
  have hfe₂ := H.sl.rel.keep B.keep
  have hV := H.vs.mono fun i h => by simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1.2
  have hB := ihb.app (tm := .none) (run := run) (bl := bl)
    (shape := shape.bindRef (p.bindLoc shape.locations shape.frameBytes) s₀ shape.slotInfo false
      (shape.frameBytes + wd + u.size))
    (d := shape.frameBytes + wd) (env := .cons (p.get env) env) (h := H₁) ⟨by simp, trivial,
      H.restr.1, H.lawful.2.1, H.frozen.2.1, H.hole.push _ B.nohole fun _ _ h => h.2.1,
      B.lay.mono (by omega_bind), by simp [Tl.dsz, FrameShape.bindRef], by simp only [Tl.dsz]; exact Lay.away H.base (Nat.le_refl _) (by omega_bind) B.lay B.live,
      H.base, H.sep, hfb₂, B.envRel, H.safe.2.1, H.notHalted, by omega_bind,
      hV0.elim (fun e => VS.push _ e hV) (fun e => VS.push_view _ e hV),
      H.sl.pushT (p.bindLoc shape.locations shape.frameBytes) (by simp) ⟨p.bindLoc_slotRel shape.locations shape.frameBytes _ _ _ _, hfe₂⟩ (by simp [Loc.isSlot_iff])
        (fun i h => by simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1.2)
        (by simp [Tl.vars]), B.live.mono (by omega_bind) (by omega_bind)⟩
    (.seq (lowerM k tm.up ⟨.own (shape.frameBytes + wd) :: shape.locations, shape.frameBytes + wd + u.size, d⟩) :: kk)
    (c + (Tick.ref p.depth).cost run.costModel)
  have hbind := MSimAt.bindF (pf := SProt shape.locations shape.writable) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo shape.writable)
    (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo v)
    (r₂ := k.exec run.oracle .nil run.costModel .nil tm.up.hb (.cons (body.exec run.oracle .nil run.costModel .nil .copy (.cons (p.get env) env) w).val env)
      (body.exec run.oracle .nil run.costModel .nil .copy (.cons (p.get env) env) w).world) hB
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh)
    (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨⟨by omega_bind, by simp only [Tl.dsz, InR]; omega_bind, ?_⟩, ⟨h1, h2, h3⟩⟩
      rintro (⟨e, _⟩ | h5)
      · cases e
      · exact InW.noW h5)
    (fun x hx => ⟨hx.noW.push _ _, hx⟩)
    (fun f₃ m₂ hf₃ hfk hv hm hh => by
      simp only at hf₃ hm hfk
      exact .unpush (by omega_bind) (by omega_bind) (ihk.app (H.push H.borrowShrK _ (offset := shape.frameBytes + wd) (by omega_bind) (by omega_bind)
        (hf₃.trans hfb₂)
        (MEnvRel.above H.envRel H.layout fun x hl hxn => by
          rw [hm x ⟨by omega_bind, by simp only [Tl.dsz, InR]; omega_bind, by
            rintro (⟨e, _⟩ | h5)
            · cases e
            · exact InW.noW h5⟩ hl]
          exact B.below _ hl hxn) (hfe₂.prot fun x hx hp => hfk x hx (hp.push _ _)) hv
        (by rw [Exp.exec_val, Exp.exec_world]; exact H.safe.2.2) hh)
        kk _))
  refine (MSimAt.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo v) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo shape.writable) H.notHalted
    (B.runs H.notHalted (fun x hx _ => hx.1) (MSimAt.seq_intro H.notHalted hbind))).of_eq (by simp [Exp.exec, Tl.hb_up]) (by simp [Exp.exec, Tl.hb_up])
    (by simp only [Exp.exec, Tick.cost, Tl.hb_up, Tl.hb_none]; omega_bind)

/-- The storage of a contiguous place, read as one piece, is live and outside the running block's
free part from `free'` on, for any `free'` at or above the watermark the layout is live at. -/
theorem place_live {varTypes : List Ty} {t : Ty} (p : Place varTypes t) {locs : List Loc} {S : List SI}
    {W : List Bool} {n bp free free' : Nat} {bl : Blocks} {env : Env varTypes} {h : Heap}
    (hc : p.contig = true) (hL : p.Lawful) (hok : p.ok env) (henv : MEnvRel h bp env locs S)
    (hl : Lay bp n varTypes locs S W) (hpv : p.ExtOk S) (hab : LiveS bl free varTypes S)
    (hf : free ≤ free') (hE : free' ≤ bl.cur.base.toNat + bl.cur.size) :
    (SI.mk (placeA p S env) none none none).Live bl free' t := by
  have hsz : (SI.mk (placeA p S env) none none none).sz t = t.size := SI.sz_none rfl t
  refine ⟨?_, ?_⟩
  · show bl.Covers _ (_ + _); rw [hsz]; exact place_cov p hc hL hok henv hl hpv hab
  · rw [SI.Out_mk, hsz]
    have := place_free p hc hL hok henv hl hpv hab (a := free')
      (len := bl.cur.base.toNat + bl.cur.size - free') hf (by omega)
    unfold Disj; omega

/-- `let x := { let r = &p; body }; k`, where the binder holds `p`'s address. -/
theorem msound_borrowShr {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t) (body : Exp [] (t :: varTypes) u)
    (k : Exp [] (u :: varTypes) v) (hc : p.contig = true) (ihb : MSoundAt run body)
    (ihk : MSoundAt run k) :
    MSoundAt run (.borrowShr p body k) := by
  refine msound_borrowShr_of p body k (p.slotW_contig hc)
    (fun {tm shape d env f h w bl} H => ?_) ihb ihk
  have hbL := H.room; have hbase := H.base; have hab := H.live; have hsep := H.sep
  simp only [Exp.ownData] at hbL
  have hnh := p.nh_of .read fun i H' h' => (H.hole i H' h').1
  have hpv : p.ExtOk shape.slotInfo := VS.place p H.vs fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact Place.VSafe_isVarAt h.1.1
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) p hc H.bpOk H.envRel
    H.sl.rel H.lay hnh.1 H.lawful.1 (hpv.notPair H.lay) (H.cov (by omega)).1 (H.cov (by omega)).2 hab hsep
  have hg := place_get p hc H.lawful.1 H.safe.1 H.envRel H.lay hnh.2 hpv hns
  have hhold := (place_at p hc H.lawful.1 H.safe.1 H.envRel H.lay hpv).2.2
  have hA0 := place_live p hc H.lawful.1 H.safe.1 H.envRel H.lay hpv hab
    (free' := shape.frameBase + shape.frameBytes) (by omega) (by omega)
  have hA8 := hA0.mono (free' := shape.frameBase + (shape.frameBytes + 8)) (by omega) (by omega)
  generalize hA : placeA p shape.slotInfo env = A at hg ha₁ hhold hA0 hA8
  cases ho : p.alias? shape.locations with
  | some l =>
    obtain ⟨mv, rfl, hm, ⟨o, rfl⟩ | ⟨o, rfl⟩⟩ := Place.alias?_some ho
    · have hAo := ownOff_A H.lay mv hm hA
      have hlay := Lay.pushOwn t false H.lay.noW mv hm (m' := shape.frameBytes + 8) (by omega) (fun e => by cases e)
      rw [← hAo] at hlay
      rw [Place.bindLoc_some ho shape.frameBytes]
      exact ⟨_, _, ⟨A, none, none, none⟩, ⟨⟨by simp only [borrowSet, ho]; exact Runs.skip _ _, rfl⟩,
        fun _ _ _ => rfl, hlay, rfl, ⟨fun _ => VarRel.of_exact hg, trivial, H.envRel⟩,
        ⟨hA8, hab.mono (by omega) (by omega)⟩⟩, .inl rfl⟩
    · have hE : (shape.slotInfo.getD mv.idx default).ext = none := by
        simpa [Place.ExtOk, Place.root, Place.isVarAt] using hpv
      have hA' : (shape.slotInfo.getD mv.idx default).A = A := by simpa [placeA] using hA
      have hlay := Lay.pushRefAlias t false H.lay.noW mv hm hE (m' := shape.frameBytes + 8) (by omega)
        (fun e => by cases e)
      rw [hA'] at hlay
      have hptr := (H.envRel.get' mv).2
      rw [hm] at hptr
      rw [Place.bindLoc_some ho shape.frameBytes]
      exact ⟨_, _, ⟨A, none, none, none⟩, ⟨⟨by simp only [borrowSet, ho]; exact Runs.skip _ _, rfl⟩,
        fun _ _ _ => rfl, hlay, rfl,
        ⟨fun _ => VarRel.of_exact hg, by show decodeLE _ = _; rw [← hA']; exact hptr, H.envRel⟩,
        ⟨hA8, hab.mono (by omega) (by omega)⟩⟩, .inl rfl⟩
  | none =>
  rw [Place.bindLoc_none ho shape.frameBytes, p.refLoc_contig shape.frameBytes hc]
  have hcv := H.cov (m := shape.frameBytes + 8) (by omega)
  have hst := store_ptr (run := run) (bl := bl) (h := h) (n := shape.frameBytes) (hb₁.trans H.bpOk) ha₁
    (hcv.1.mono (by omega) (by omega)) (by omega)
  have hH₁o : ∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨
      shape.frameBase + bl.cur.size ≤ x → wr h (shape.frameBase + shape.frameBytes)
        (natBytes 8 (UInt64.ofNat A).toNat) (UInt64.ofNat x) = h (UInt64.ofNat x) :=
    fun x hl hx => wr_out (by simp; omega) (hl.lt64 hsep) (by simp; omega)
  refine ⟨_, _, ⟨A, none, none, none⟩, ⟨borrowSet_ref ho hr₁ hb₁
      (by rw [refStore_contig p shape.locations shape.frameBytes hc]; exact hst) hb₁,
    hH₁o, Lay.pushRef t false H.lay.noW (Nat.le_refl _) (Nat.le_refl _) hbase (by omega) hab hA0
      (H.lay.refsAway p.rootMem (by simpa only [Place.rootMem_idx] using hhold)) (fun e => by cases e),
    rfl, ⟨fun _ => VarRel.of_exact ?_, ?_, MEnvRel.above H.envRel H.layout hH₁o⟩,
    ⟨hA8, hab.mono (by omega) (by omega)⟩⟩, .inl rfl⟩
  · show Data.reprBytes _ (rd _ A t.size)
    rw [rd_congr fun j hj => by
      have hin := hA0.in (x := A + j) (by rw [SI.In_mk, SI.sz_none rfl]; simp only [InR]; omega)
      exact hH₁o _ hin.1 (by omega)]; exact hg
  · exact ptr_bytes h shape.frameBase shape.frameBytes A (by omega)

/-- Lending a place: the lender's storage with the hole `Hl`, which lies inside the root's
storage, is a layout, and the bytes `X` of the borrowed storage, in the root's storage and in the
hole but not in a reference slot, are visible to no variable. -/
theorem Lay.lend {bp n : Nat} {varTypes : List Ty} {locs : List Loc} {S : List SI} {W : List Bool} {t : Ty}
    (hl : Lay bp n varTypes locs S W) (p : Place varTypes t) (Hl : Hole)
    (hin : ∀ x, InR Hl.a Hl.len x → (S.getD p.root default).In p.rootTy x)
    (hok : HoleOK (S.getD p.root default) p.rootTy Hl) (hW : W.getD p.root false = true)
    (X : Nat → Prop) (hXr : ∀ x, X x → (S.getD p.root default).In p.rootTy x)
    (hXh : ∀ x, X x → InR Hl.a Hl.len x) (hXs : ∀ x, X x → ¬ RefSlot bp varTypes locs x) :
    Lay bp n varTypes locs (setHoleAt S p.root Hl) (Flat.noW W) ∧
      ∀ x, X x → ¬ Vis bp varTypes locs (setHoleAt S p.root Hl) x := by
  have hlt : p.root < S.length := by rw [hl.length.2]; exact p.root_lt
  refine ⟨by simpa only [Place.rootMem_idx] using (Lay.setHole p.rootMem Hl hl
    (by simpa only [Place.rootMem_idx] using hin)
    (by simp only [Place.rootMem_idx]; exact fun {_ _} => hok)),
    fun x hx hv => ?_⟩
  rcases hv.mem with ⟨T', m, hin', hnot⟩ | hr
  · rw [setHoleAt_getD_In] at hin'
    by_cases he : m.idx = p.root
    · apply hnot; rw [he]; unfold SI.inHole; rw [setHoleAt_getD_same _ _ _ hlt]; exact hXh x hx
    · rw [setHoleAt_getD_ne _ _ _ _ he] at hnot
      have hc' := hl.pair p.rootMem m (by rw [Place.rootMem_idx]; exact Ne.symm he)
      rw [Place.rootMem_idx] at hc'
      exact hnot (hc'.2.2.2.1 hW x (hXr x hx) hin')
  · exact hXs x hx hr

/-- A mutable borrow `let x := { let r = &mut p; body }; k`, given the setup of its reference on
top of the lender with the lent place's hole `Hl`, and given `back`, which says how memory that
represents the handed-back value at the reference's storage represents the write-back. The body
runs with the reference bound and hands it back in place, then `k` runs with the body's first
component. The kinds of reference differ only in the setup and the write-back. -/
theorem msound_borrowMut_of {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t)
    (body : Exp [] (t :: varTypes) (.pair u t)) (k : Exp [] (u :: varTypes) v) {wd : Nat}
    (hW : p.slotW = wd)
    (hCb : body.Conf (borrowTl u t) = true)
    (setup : ∀ {tm shape d env f h w bl}, MHyp run bl (.borrowMut p body k) tm shape d env f h w →
      ∃ f₂ H₁ s₀ Hl, BorrowSetup (run := run) (bl := bl) p (p.bindLoc shape.locations shape.frameBytes) wd true
          shape.locations shape.slotInfo (setHoleAt shape.slotInfo p.root Hl)
          shape.writable shape.frameBytes shape.frameBase env f h f₂ H₁ s₀ ∧ Hl.path = p.path ∧
        (s₀.ext = none ∨ body.VSafe 0 (borrowTl u t) = true) ∧
        (∀ x, s₀.In t x → InW varTypes shape.slotInfo shape.writable x) ∧
        ∀ (m : Heap) (bs : List UInt8),
          (∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ x →
            ¬ s₀.In t x → m (UInt64.ofNat x) = h (UInt64.ofNat x)) →
          Data.reprBytes (body.exec run.oracle .nil run.costModel .nil .split (.cons (p.get env) env) w).val.2 (slice bs (sndOff u t) t.size) →
          slice bs (sndOff u t) (s₀.lim t.size) = rdS m s₀ (s₀.lim t.size) →
          MEnvRel m shape.frameBase (p.set env (body.exec run.oracle .nil run.costModel .nil .split (.cons (p.get env) env) w).val.2) shape.locations shape.slotInfo)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowMut p body k) := by
  refine fun tm shape d env kk f h w c bl H => ?_
  have hbL := H.room; have hbase := H.base; have hab := H.live
  have hwd : wd ≤ 16 := by rw [← hW]; cases p <;> simp [Place.slotW]
  simp only [lowerM, hW]
  simp only [Exp.ownData] at hbL
  have hmb := Nat.le_max_left body.ownData k.ownData
  have hmk := Nat.le_max_right body.ownData k.ownData
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨f₂, H₁, s₀, Hl, B, hpath, hV0, hsW, hback⟩ := setup H
  have hfb₂ : f₂ BP = UInt64.ofNat shape.frameBase := B.addr.2.trans H.bpOk
  have hfe₂ := H.sl.rel.keep B.keep
  have hlt : p.root < shape.slotInfo.length := by
    rw [H.lay.length.2]; exact p.root_lt
  have hHb : HoleAv body (s₀ :: setHoleAt shape.slotInfo p.root Hl) := by
    intro i H' hH'
    cases i with
    | zero => simp [B.nohole] at hH'
    | succ i =>
      simp only [List.getD_cons_succ] at hH'
      by_cases he : i = p.root
      · subst he
        rw [setHoleAt_getD_same _ _ _ hlt] at hH'
        cases hH'; rw [hpath]; exact H.frozen.1
      · rw [setHoleAt_getD_ne _ _ _ _ he] at hH'
        exact (H.hole i H' hH').2.1
  have hV := VS.setHole p.root Hl (H.vs.mono fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1.2)
  have hB := ihb.app (run := run) (bl := bl)
    (shape := shape.bindRef (p.bindLoc shape.locations shape.frameBytes) s₀
      (setHoleAt shape.slotInfo p.root Hl) true (shape.frameBytes + wd + u.size))
    (d := shape.frameBytes + wd)
    (env := .cons (p.get env) env) (h := H₁) ⟨hCb, by intro c' hc'; simp at hc'; subst hc'; rfl,
      H.restr.2.1, H.lawful.2.1, H.frozen.2.1, hHb, B.lay.mono (by omega_bind), by simp [Tl.dsz, FrameShape.bindRef],
      by simp only [Tl.dsz]; exact Lay.away H.base (Nat.le_refl _) (by omega_bind) B.lay B.live, H.base, H.sep, hfb₂, B.envRel, H.safe.2.1,
      H.notHalted, by omega_bind, hV0.elim (fun e => VS.push _ e hV) (fun e => VS.push_view _ e hV),
      H.sl.pushT (p.bindLoc shape.locations shape.frameBytes) (by simp) ⟨p.bindLoc_slotRel shape.locations shape.frameBytes _ _ _ _,
        hfe₂.si_congr fun i => setHoleAt_getD_A shape.slotInfo p.root i Hl⟩ (by simp [Loc.isSlot_iff])
        (fun i h => by simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1.2)
        (by simp [Tl.vars]), B.live.mono (by omega_bind) (by omega_bind)⟩
    (.seq (lowerM k tm.up ⟨.own (shape.frameBytes + wd) :: shape.locations, shape.frameBytes + wd + u.size, d⟩) :: kk)
    (c + (Tick.ref p.depth).cost run.costModel)
  rw [show (borrowTl u t).hb = .split from rfl] at hB
  generalize hBV : body.exec run.oracle .nil run.costModel .nil .split (.cons (p.get env) env) w = rb at hB hback
  have hbind := MSimAt.bindF (pf := SProt shape.locations shape.writable) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo shape.writable)
    (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo shape.writable)
    (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo v)
    (r₂ := k.exec run.oracle .nil run.costModel .nil tm.up.hb (.cons rb.val.1 (p.set env rb.val.2)) rb.world) hB
    (fun hh => exec_halted run.oracle run.costModel k _ _ hh)
    (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨⟨by omega_bind, by simp only [Tl.dsz, InR]; omega_bind, ?_⟩, ⟨h1, h2, h3⟩⟩
      rintro (⟨_, h5⟩ | h5)
      · exact h3 (hsW a h5)
      · exact InW.noW h5)
    (fun x hx => ⟨hx.noW.push _ _, hx⟩)
    (fun f₃ m₂ hf₃ hfk hv hm hh => by
      simp only at hf₃ hm hfk
      obtain ⟨bs, hbs, hs0, hsc⟩ := hv
      have hsc' := hsc _ (List.mem_singleton_self _)
      simp only [FrameShape.bindRef, List.getD_cons_zero, CompAt, Place.bindLoc_slot?] at hsc'
      obtain ⟨hv1, hv2⟩ := pair_repr rb.val bs hbs
      rw [hs0] at hv1
      have henv₂ := hback m₂ bs (fun x hl hx hn => by
          rw [hm x ⟨by omega_bind, by simp only [Tl.dsz, InR]; omega_bind, by
            rintro (⟨_, h5⟩ | h5)
            · exact hn h5
            · exact InW.noW h5⟩ hl]
          exact B.below x hl hx) hv2 hsc'
      have hsk := H.safe.2.2
      rw [← Exp.exec_val run.oracle run.costModel, ← Exp.exec_world run.oracle run.costModel, hBV] at hsk
      exact .unpush (by omega_bind) (by omega_bind) (ihk.app (H.push H.borrowMutK _ (offset := shape.frameBytes + wd) (by omega_bind) (by omega_bind)
        (hf₃.trans hfb₂) henv₂
        ((hfe₂.prot fun x hx hp => hfk x hx (hp.push _ _)).place_set p hns _) hv1 hsk hh)
        kk _))
  refine (MSimAt.tick (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo v) (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz v) varTypes shape.slotInfo shape.writable) H.notHalted
    (B.runs H.notHalted (fun x hx _ => hx.1) (MSimAt.seq_intro H.notHalted hbind))).of_eq ?_ ?_ ?_
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp [Exp.exec, hBV, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, hBV, Tl.hb_up]; omega_bind

/-- `let x := { let r = &mut p; body }; k`, where the binder holds `p`'s address. The body updates
`p` in place and hands the binder back in place, and when the borrow ends the memory represents the
write-back. -/
theorem msound_borrowMut {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t) (body : Exp [] (t :: varTypes) (.pair u t))
    (k : Exp [] (u :: varTypes) v) (hc : p.contig = true) (hCb : body.Conf (borrowTl u t) = true)
    (ihb : MSoundAt run body) (ihk : MSoundAt run k) :
    MSoundAt run (.borrowMut p body k) := by
  refine msound_borrowMut_of p body k (p.slotW_contig hc) hCb
    (fun {tm shape d env f h w bl} H => ?_) ihb ihk
  have hbL := H.room; have hbase := H.base; have hab := H.live; have hsep := H.sep
  simp only [Exp.ownData] at hbL
  have hnh := p.nh_of .write fun i H' h' => (H.hole i H' h').1
  have hpv : p.ExtOk shape.slotInfo := VS.place p H.vs fun i h => by
    simp only [Exp.VSafe, Bool.and_eq_true] at h; exact Place.VSafe_isVarAt h.1.1
  have hns : (shape.locations.getD p.root default).isSlot = false := H.sl.ns_of_addr (by simp [Exp.noAddr])
  obtain ⟨f₁, hr₁, hb₁, ha₁, _⟩ := placeAddr_runs (run := run) (bl := bl) p hc H.bpOk H.envRel
    H.sl.rel H.lay hnh.1 H.lawful.1 (hpv.notPair H.lay) (H.cov (by omega)).1 (H.cov (by omega)).2 hab hsep
  have hg := place_get p hc H.lawful.1 H.safe.1 H.envRel H.lay hnh.2 hpv hns
  obtain ⟨-, hat, hhold⟩ := place_at p hc H.lawful.1 H.safe.1 H.envRel H.lay hpv
  have hin := fun x (hx : InR (placeA p shape.slotInfo env) t.size x) =>
    place_in p hc H.lawful.1 H.safe.1 H.envRel H.lay hpv hx
  have hA0 := place_live p hc H.lawful.1 H.safe.1 H.envRel H.lay hpv hab
    (free' := shape.frameBase + shape.frameBytes) (by omega) (by omega)
  have hA8 := hA0.mono (free' := shape.frameBase + (shape.frameBytes + 8)) (by omega) (by omega)
  generalize hA : placeA p shape.slotInfo env = A at hg ha₁ hat hhold hin hA0 hA8
  have hcv := H.cov (m := shape.frameBytes + 8) (by omega)
  have hst := store_ptr (run := run) (bl := bl) (h := h) (n := shape.frameBytes) (hb₁.trans H.bpOk) ha₁
    (hcv.1.mono (by omega) (by omega)) (by omega)
  have hH₁o : ∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨
      shape.frameBase + bl.cur.size ≤ x → wr h (shape.frameBase + shape.frameBytes)
        (natBytes 8 (UInt64.ofNat A).toNat) (UInt64.ofNat x) = h (UInt64.ofNat x) :=
    fun x hl hx => wr_out (by simp; omega) (hl.lt64 hsep) (by simp; omega)
  have hrA : RefsAway shape.frameBase A t.size varTypes shape.locations :=
    H.lay.refsAway p.rootMem (by simpa only [Place.rootMem_idx] using hhold)
  obtain ⟨hlh, hvis⟩ := H.lay.lend p ⟨A, t.size, p.path⟩ hin
    (holeOK_of_place p env _ A hc H.lawful.1 H.safe.1 (H.lay.root p).ok hat) H.restr.1 _ hin
    (fun _ hx => hx) (fun _ hx => hrA.not_refSlot hx)
  have hback : ∀ (m : Heap) (bs : List UInt8),
      (∀ x, InLive bl x → x < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ x →
        ¬ (SI.mk A none none none).In t x → m (UInt64.ofNat x) = h (UInt64.ofNat x)) →
      Data.reprBytes (body.exec run.oracle .nil run.costModel .nil .split (.cons (p.get env) env) w).val.2 (slice bs (sndOff u t) t.size) →
      slice bs (sndOff u t) ((SI.mk A none none none).lim t.size) =
        rdS m (SI.mk A none none none) ((SI.mk A none none none).lim t.size) →
      MEnvRel m shape.frameBase (p.set env (body.exec run.oracle .nil run.costModel .nil .split (.cons (p.get env) env) w).val.2) shape.locations shape.slotInfo := by
    intro m bs hm hv hsc
    rw [SI.lim_mk_none, rdS_none (s := ⟨A, none, none, none⟩) rfl] at hsc
    rw [hsc] at hv
    exact place_set p hc H.lawful.1 H.safe.1 H.envRel H.lay H.restr.1 hbase (by omega) hab hpv hns m _
      (fun x hl hx hn => hm x hl hx (by rw [hA] at hn; simpa using hn)) (by rw [hA]; exact hv)
  have hinW : ∀ x, (SI.mk A none none none).In t x → InW varTypes shape.slotInfo shape.writable x :=
    fun x hx => InW.place p H.restr.1 (hin x (by simpa using hx)) H.lay.length.2
  cases ho : p.alias? shape.locations with
  | some l =>
    obtain ⟨mv, rfl, hm, ⟨o, rfl⟩ | ⟨o, rfl⟩⟩ := Place.alias?_some ho
    · have hAo := ownOff_A H.lay mv hm hA
      have hlay := Lay.pushOwn t true hlh mv hm (m' := shape.frameBytes + 8) (by omega)
        (fun _ x hx => hvis x (by rw [hAo]; exact hx))
      rw [← hAo] at hlay
      rw [Place.bindLoc_some ho shape.frameBytes]
      exact ⟨_, _, ⟨A, none, none, none⟩, ⟨A, t.size, Place.path (.var mv)⟩,
        ⟨⟨by simp only [borrowSet, ho]; exact Runs.skip _ _, rfl⟩, fun _ _ _ => rfl, hlay, rfl,
          ⟨fun _ => VarRel.of_exact hg, trivial,
            H.envRel.setHole _ _ ((H.lay.root (.var mv)).2.2.1 H.restr.1)⟩,
          ⟨hA8, (hab.setHoleAt _ _).mono (by omega) (by omega)⟩⟩,
        rfl, .inl rfl, hinW, hback⟩
    · have hE0 : (shape.slotInfo.getD mv.idx default).ext = none := by
        simpa [Place.ExtOk, Place.root, Place.isVarAt] using hpv
      have hA0' : (shape.slotInfo.getD mv.idx default).A = A := by simpa [placeA] using hA
      have hE : ∀ H', ((setHoleAt shape.slotInfo (Place.var mv).root H').getD mv.idx default).ext = none :=
        fun H' => by rw [setHoleAt_getD_ext]; exact hE0
      have hA' : ∀ H', ((setHoleAt shape.slotInfo (Place.var mv).root H').getD mv.idx default).A = A := fun H' => by
        rw [setHoleAt_getD_A]; exact hA0'
      have hlay := Lay.pushRefAlias t true hlh mv hm (hE _) (m' := shape.frameBytes + 8) (by omega)
        (fun _ x hx => hvis x (by rw [hA'] at hx; exact hx))
      rw [hA'] at hlay
      have hptr := (H.envRel.get' mv).2
      rw [hm] at hptr
      rw [Place.bindLoc_some ho shape.frameBytes]
      exact ⟨_, _, ⟨A, none, none, none⟩, ⟨A, t.size, Place.path (.var mv)⟩,
        ⟨⟨by simp only [borrowSet, ho]; exact Runs.skip _ _, rfl⟩, fun _ _ _ => rfl, hlay, rfl,
          ⟨fun _ => VarRel.of_exact hg, by show decodeLE _ = _; rw [← hA0']; exact hptr,
            H.envRel.setHole _ _ ((H.lay.root (.var mv)).2.2.1 H.restr.1)⟩,
          ⟨hA8, (hab.setHoleAt _ _).mono (by omega) (by omega)⟩⟩,
        rfl, .inl rfl, hinW, hback⟩
  | none =>
  rw [Place.bindLoc_none ho shape.frameBytes, p.refLoc_contig shape.frameBytes hc]
  refine ⟨_, _, ⟨A, none, none, none⟩, ⟨A, t.size, p.path⟩,
    ⟨borrowSet_ref ho hr₁ hb₁ (by rw [refStore_contig p shape.locations shape.frameBytes hc]; exact hst) hb₁, hH₁o,
      Lay.pushRef t true hlh (Nat.le_refl _) (Nat.le_refl _) hbase (by omega) (hab.setHoleAt _ _) hA0 hrA (fun _ => hvis), rfl,
      ⟨fun _ => VarRel.of_exact ?_, ptr_bytes h shape.frameBase shape.frameBytes A (by omega),
        (MEnvRel.above H.envRel H.layout hH₁o).setHole _ _ ((H.lay.root p).2.2.1 H.restr.1)⟩,
      ⟨hA8, (hab.setHoleAt _ _).mono (by omega) (by omega)⟩⟩,
    rfl, .inl rfl, hinW, hback⟩
  show Data.reprBytes _ (rd _ A t.size)
  rw [rd_congr fun j hj => by
    have hin := hA0.in (x := A + j) (by rw [SI.In_mk, SI.sz_none rfl]; simp only [InR]; omega)
    exact hH₁o _ hin.1 (by omega)]; exact hg

end

end Millipede.Flat
