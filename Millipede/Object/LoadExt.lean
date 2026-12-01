module

public import Millipede.Target.SelInit

@[expose] public section

/-!
# Memories that a loader extends

A loader that maps the linked image together with pages of its own gives a memory that agrees
with the memory of the image alone on every address the image maps, when its pages touch no page
of the image or of its stack. Every fact about the image's memory that reads only mapped
addresses, such as the program's code, its data, its zero regions and its stack region, then
holds of the loader's memory as well. This module states that agreement as `Ext`, proves that it
carries those facts over, and proves where a segment that no earlier segment touches puts its
bytes and permissions.
-/

namespace Millipede.Load

/-! ## Memories that agree on the mapped addresses of the first -/

/-- Some access to a page with permissions `pm` is allowed. -/
def Mapped (pm : Perm) : Prop := pm.r = true ∨ pm.w = true ∨ pm.x = true

/-- `m'` agrees with `m` in permissions and bytes at every address that `m` maps. -/
def Ext (m m' : Memory) : Prop :=
  ∀ a, Mapped (m.permAt a) → m'.permAt a = m.permAt a ∧ m'.bytes a = m.bytes a

namespace Ext

variable {m m' : Memory}

theorem readable (h : Ext m m') {a : UInt64} (hr : m.readable a = true) :
    m'.permAt a = m.permAt a ∧ m'.bytes a = m.bytes a := h a (Or.inl hr)

theorem executable (h : Ext m m') {a : UInt64} (hr : m.executable a = true) :
    m'.permAt a = m.permAt a ∧ m'.bytes a = m.bytes a := h a (Or.inr (Or.inr hr))

theorem codeAt (h : Ext m m') : ∀ (bs : List UInt8) (a : UInt64), m.CodeAt a bs → m'.CodeAt a bs
  | [], _, _ => trivial
  | _ :: bs, a, ⟨hx, hb, hr⟩ => by
    obtain ⟨hp, hb'⟩ := h.executable hx
    exact ⟨by simp only [Memory.executable, hp]; exact hx, hb'.trans hb, h.codeAt bs (a + 1) hr⟩

theorem read (h : Ext m m') : ∀ (n : Nat) (a : UInt64) (bs : List UInt8),
    m.read a n = some bs → m'.read a n = some bs := by
  intro n a bs hr
  have hrd := Memory.read_readable n m a bs hr
  rw [Sel.read_eq m n a hrd] at hr
  rw [Sel.read_eq m' n a fun i hi => by
    simp only [Memory.readable, (h.readable (hrd i hi)).1]; exact hrd i hi, hr.symm]
  exact congrArg some (Sel.bytesFrom_congr m m' n a fun i hi => (h.readable (hrd i hi)).2)

theorem loaded {A : Asm.Arch} {P : Asm.Prog A} {symTab : String → Option UInt64} (h : Ext m m')
    (hL : P.Loaded symTab m) : P.Loaded symTab m' := by
  refine ⟨fun f hf => ?_, fun d hd => ?_⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hL.1 f hf a ha
    exact ⟨bs, h2, h.codeAt bs a h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hL.2 d hd
    refine ⟨a, h1, h.read _ a _ h2, fun i hi => ?_⟩
    have hr := Memory.read_readable _ m a _ h2 i hi
    simp only [Memory.writable, (h.readable hr).1]; exact h3 i hi

theorem bssAt {A : Asm.Arch} {P : Asm.Prog A} {symTab : String → Option UInt64} (h : Ext m m')
    (hB : P.BssAt symTab m) : P.BssAt symTab m' := fun b hb => by
  obtain ⟨a, h1, h2⟩ := hB b hb
  refine ⟨a, h1, fun i hi => ?_⟩
  obtain ⟨r, w, z⟩ := h2 i hi
  obtain ⟨hp, hb'⟩ := h.readable r
  simp only [Memory.readable, Memory.writable, hp, hb']
  exact ⟨r, w, z⟩

theorem region (h : Ext m m') {lo N : Nat} (hR : Sel.Region m lo N) : Sel.Region m' lo N :=
  ⟨fun i hi => by
    obtain ⟨r, w⟩ := hR.rw i hi
    simp only [Memory.readable, Memory.writable, (h.readable r).1]
    exact ⟨r, w⟩, hR.top⟩

theorem word (h : Ext m m') {lo N : Nat} (hR : Sel.Region m lo N) {k : Nat} (hk : k < N) :
    Sel.word m' lo k = Sel.word m lo k := by
  unfold Sel.word
  congr 1
  refine Sel.bytesFrom_congr m m' 8 _ fun i hi => (h.readable ?_).2
  rw [Sel.wa_add, Nat.add_assoc]
  exact (hR.rw (8 * k + i) (by omega)).1

theorem trans {m'' : Memory} (h : Ext m m') (h' : Ext m' m'') : Ext m m'' := fun a hm => by
  obtain ⟨hp, hb⟩ := h a hm
  obtain ⟨hp', hb'⟩ := h' a (by rw [hp]; exact hm)
  exact ⟨hp'.trans hp, hb'.trans hb⟩

end Ext

/-! ## The segments that the loader adds -/

namespace Seg

theorem covers_of_contains {pb : Nat} {sg : Segment} {a : UInt64} (h : sg.contains a = true) :
    sg.coversPage pb (a.toNat / 2 ^ pb) = true := by
  simp only [Segment.contains, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : sg.vaddr.toNat / 2 ^ pb ≤ a.toNat / 2 ^ pb := Nat.div_le_div_right h.1
  have h2 : a.toNat / 2 ^ pb ≤ (sg.vaddr.toNat + sg.memSize - 1) / 2 ^ pb :=
    Nat.div_le_div_right (by omega)
  simp [Segment.coversPage, Segment.firstPage, Segment.lastPage, h1, h2]
  omega

/-- Segments after those that contain `a` do not change its byte. -/
theorem segByte_tail {a : UInt64} {r : List Segment} (hr : ∀ sg ∈ r, sg.contains a = false) :
    ∀ l : List Segment, Image.segByte (l ++ r) a = Image.segByte l a
  | [] => by
    induction r with
    | nil => rfl
    | cons sg r ih =>
      simp only [List.nil_append, Image.segByte, hr sg List.mem_cons_self, Bool.false_eq_true,
        ite_false]
      exact ih fun s hs => hr s (List.mem_cons_of_mem _ hs)
  | sg :: l => by simp only [List.cons_append, Image.segByte, segByte_tail hr l]

/-- Segments after those that touch page `p` do not change its permissions. -/
theorem segPerm_tail {pb p : Nat} {r : List Segment} (hr : ∀ sg ∈ r, sg.coversPage pb p = false) :
    ∀ l : List Segment, Image.segPerm pb (l ++ r) p = Image.segPerm pb l p
  | [] => by
    induction r with
    | nil => rfl
    | cons sg r ih =>
      simp only [List.nil_append, Image.segPerm, hr sg List.mem_cons_self, Bool.false_eq_true,
        ite_false]
      exact ih fun s hs => hr s (List.mem_cons_of_mem _ hs)
  | sg :: l => by simp only [List.cons_append, Image.segPerm, segPerm_tail hr l]

/-- Segments before `r` that do not contain `a` do not change its byte. -/
theorem segByte_head {a : UInt64} (r : List Segment) :
    ∀ l : List Segment, (∀ sg ∈ l, sg.contains a = false) →
      Image.segByte (l ++ r) a = Image.segByte r a
  | [], _ => rfl
  | sg :: l, hl => by
    simp only [List.cons_append, Image.segByte, hl sg List.mem_cons_self, Bool.false_eq_true,
      ite_false]
    exact segByte_head r l fun s hs => hl s (List.mem_cons_of_mem _ hs)

/-- Segments before `r` that do not touch page `p` do not change its permissions. -/
theorem segPerm_head {pb p : Nat} (r : List Segment) :
    ∀ l : List Segment, (∀ sg ∈ l, sg.coversPage pb p = false) →
      Image.segPerm pb (l ++ r) p = Image.segPerm pb r p
  | [], _ => rfl
  | sg :: l, hl => by
    simp only [List.cons_append, Image.segPerm, hl sg List.mem_cons_self, Bool.false_eq_true,
      ite_false]
    exact segPerm_head r l fun s hs => hl s (List.mem_cons_of_mem _ hs)

end Seg

/-- Adding segments before and after an image's segments, none of which touches a page that the
image maps, neither one of its segments nor a stack page, gives a memory that agrees with the
image's on every address the image maps. -/
theorem ext_around {img img' : Image} {l r : List Segment} {pb : Nat} {st : UInt64}
    (hs : img'.segments = l ++ img.segments ++ r) (hst : img'.stackSize = img.stackSize)
    (h : ∀ sg ∈ l ++ r, ∀ p, sg.coversPage pb p = true → img.pagePerm pb st p = Perm.none) :
    Ext (img.mem pb st) (img'.mem pb st) := by
  intro a hm
  have hp : ∀ sg ∈ l ++ r, sg.coversPage pb (a.toNat / 2 ^ pb) = false := fun sg hsg => by
    cases hc : sg.coversPage pb (a.toNat / 2 ^ pb) with
    | false => rfl
    | true =>
      have := h sg hsg _ hc
      simp only [Memory.permAt, Memory.page, Image.mem, this, Mapped, Perm.none] at hm
      simp at hm
  have hc : ∀ sg ∈ l ++ r, sg.contains a = false := fun sg hsg => by
    cases hc : sg.contains a with
    | false => rfl
    | true => have := hp sg hsg; rw [Seg.covers_of_contains hc] at this; cases this
  have hl := fun sg (h : sg ∈ l) => List.mem_append_left r h
  have hr := fun sg (h : sg ∈ r) => List.mem_append_right l h
  refine ⟨?_, ?_⟩
  · show Image.pagePerm pb st img' (a.toNat / 2 ^ pb) = Image.pagePerm pb st img (a.toNat / 2 ^ pb)
    have hk : img'.isStackPage pb st = img.isStackPage pb st := by
      funext q; unfold Image.isStackPage Image.stackPages; rw [hst]
    unfold Image.pagePerm
    rw [hs, Seg.segPerm_tail (fun sg h => hp sg (hr sg h)),
      Seg.segPerm_head _ l (fun sg h => hp sg (hl sg h)), hk]
  · show Image.segByte img'.segments a = Image.segByte img.segments a
    rw [hs, Seg.segByte_tail (fun sg h => hc sg (hr sg h)), Seg.segByte_head _ l (fun sg h => hc sg (hl sg h))]

/-- Adding segments that touch no page the image maps, neither one of its segments nor a stack
page, gives a memory that agrees with the image's on every address the image maps. -/
theorem ext_withSystem {img : Image} {sys : List Segment} {e : UInt64} {pb : Nat} {st : UInt64}
    (h : ∀ sg ∈ sys, ∀ p, sg.coversPage pb p = true → img.pagePerm pb st p = Perm.none) :
    Ext (img.mem pb st) ((img.withSystem sys e).mem pb st) :=
  ext_around (l := []) rfl rfl (by simpa using h)


/-- The memory of an image is W^X when every segment's permissions are. -/
theorem wxorx_of {img : Image} {pb : Nat} {st : UInt64}
    (h : ∀ sg ∈ img.segments, ¬ (sg.perm.w = true ∧ sg.perm.x = true)) :
    (img.mem pb st).WxorX := by
  intro p ⟨hw, hx⟩
  change (img.pagePerm pb st p).w = true at hw
  change (img.pagePerm pb st p).x = true at hx
  unfold Image.pagePerm at hw hx
  cases hpm : Image.segPerm pb img.segments p with
  | none =>
    rw [hpm] at hx
    cases hs : img.isStackPage pb st p <;> simp [hs, Perm.rw, Perm.none] at hx
  | some pm =>
    rw [hpm] at hw hx
    obtain ⟨sg, hm, rfl⟩ := Image.segPerm_mem hpm
    exact h sg hm ⟨hw, hx⟩

theorem codeAt_get {m : Memory} : ∀ (bs : List UInt8) (a : UInt64), m.CodeAt a bs →
    ∀ k (hk : k < bs.length), m.bytes (a + UInt64.ofNat k) = bs[k]
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, a, ⟨_, hb, _⟩, 0, _ => by simpa using hb
  | _ :: bs, a, ⟨_, _, hr⟩, k + 1, hk => by
    rw [← Sel.add_one_ofNat]
    exact codeAt_get bs (a + 1) hr k (by simpa using hk)


/-! ## The pages of the loader's segments -/

/-- A segment that ends at or below page `p`, or starts at or above the next page, does not touch
page `p`. -/
theorem covers_false {pb p : Nat} {sg : Segment}
    (h : sg.vaddr.toNat + sg.memSize ≤ p * 2 ^ pb ∨ (p + 1) * 2 ^ pb ≤ sg.vaddr.toNat) :
    sg.coversPage pb p = false := by
  have hP := Nat.two_pow_pos pb
  cases hc : sg.coversPage pb p with
  | false => rfl
  | true =>
    simp only [Segment.coversPage, Segment.firstPage, Segment.lastPage, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨⟨h0, h1⟩, h2⟩ := hc
    have a1 := (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_of_le (of_decide_eq_true h1))
    have a2 := (Nat.le_div_iff_mul_le hP).mp (of_decide_eq_true h2)
    have a0 : 0 < sg.memSize := by simpa using h0
    rw [Nat.succ_mul] at a1
    rw [Nat.succ_mul] at h
    omega

/-- In segments that are sorted and disjoint, none starts below the first. -/
theorem vaddr_ge {pb : Nat} : ∀ (s : Segment) (rest : List Segment),
    Image.sortedDisjoint pb (s :: rest) = true → (∀ sg ∈ s :: rest, 0 < sg.memSize) →
    ∀ sg ∈ s :: rest, s.vaddr.toNat ≤ sg.vaddr.toNat
  | s, [], _, _, sg, h => by simp at h; subst h; exact Nat.le_refl _
  | s, b :: rest, hd, hp, sg, h => by
    simp only [Image.sortedDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hd
    have ih := vaddr_ge b rest hd.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    have hs := hp s List.mem_cons_self
    have hb : s.vaddr.toNat ≤ b.vaddr.toNat := by
      have h1 := hd.1
      simp only [Segment.lastPage, Segment.firstPage] at h1
      have h2 := Nat.lt_of_div_lt_div (Nat.lt_of_le_of_lt (Nat.div_le_div_right
        (c := 2 ^ pb) (show s.vaddr.toNat ≤ s.vaddr.toNat + s.memSize - 1 by omega)) h1)
      omega
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans hb (ih sg h)

/-- The bounds of a page that a segment touches. -/
theorem covers_bounds {pb p : Nat} {sg : Segment} (h : sg.coversPage pb p = true) :
    p * 2 ^ pb < sg.vaddr.toNat + sg.memSize ∧ sg.vaddr.toNat < (p + 1) * 2 ^ pb := by
  refine ⟨Nat.lt_of_not_le fun h' => ?_, Nat.lt_of_not_le fun h' => ?_⟩
  · rw [covers_false (Or.inl h')] at h; cases h
  · rw [covers_false (Or.inr h')] at h; cases h

/-- A byte of a segment that no earlier segment touches has the segment's permissions and byte. -/
theorem seg_at {img : Image} {pb : Nat} {st : UInt64} {l r : List Segment} {sg : Segment}
    (hs : img.segments = l ++ sg :: r)
    (hl : ∀ s ∈ l, ∀ p, sg.coversPage pb p = true → s.coversPage pb p = false)
    (hlt : sg.vaddr.toNat + sg.memSize ≤ 2 ^ 64) {i : Nat} (hi : i < sg.memSize) :
    (img.mem pb st).permAt (sg.vaddr + UInt64.ofNat i) = sg.perm ∧
      (img.mem pb st).bytes (sg.vaddr + UInt64.ofNat i) = sg.bytes.getD i 0 := by
  have ha : (sg.vaddr + UInt64.ofNat i).toNat = sg.vaddr.toNat + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by first | omega | (simp only [UInt64.size]; omega))]
    exact Nat.mod_eq_of_lt (by first | omega | (simp only [UInt64.size]; omega))
  have hc : sg.contains (sg.vaddr + UInt64.ofNat i) = true := by
    simp [Segment.contains, ha]; omega
  have hcv := Seg.covers_of_contains (pb := pb) hc
  have hl' : ∀ s ∈ l, s.contains (sg.vaddr + UInt64.ofNat i) = false := fun s hm => by
    cases h : s.contains (sg.vaddr + UInt64.ofNat i) with
    | false => rfl
    | true => have := hl s hm _ hcv; rw [Seg.covers_of_contains h] at this; cases this
  constructor
  · show Image.pagePerm pb st img ((sg.vaddr + UInt64.ofNat i).toNat / 2 ^ pb) = sg.perm
    simp only [Image.pagePerm, hs, Seg.segPerm_head _ l (fun s hm => hl s hm _ hcv), Image.segPerm,
      hcv, ite_true]
  · show Image.segByte img.segments _ = _
    simp only [hs, Seg.segByte_head _ l hl', Image.segByte, hc, ite_true, Segment.byteAt, ha,
      Nat.add_sub_cancel_left]

/-- A segment that lies between two page boundaries `X ≤ Y`, in an image whose segments each end
at or below `X` or start at or above `Y` and whose stack starts at or above `Y`, touches no page
that the image maps. -/
theorem pagePerm_none_of_gap {img : Image} {pb : Nat} {st : UInt64} {sg : Segment} {X Y : Nat}
    (hX : X % 2 ^ pb = 0) (hY : Y % 2 ^ pb = 0) (hlo : X ≤ sg.vaddr.toNat)
    (hhi : sg.vaddr.toNat + sg.memSize ≤ Y)
    (hseg : ∀ s ∈ img.segments, s.vaddr.toNat + s.memSize ≤ X ∨ Y ≤ s.vaddr.toNat)
    (hstk : Y ≤ (st.toNat / 2 ^ pb - img.stackPages pb) * 2 ^ pb) :
    ∀ p, sg.coversPage pb p = true → img.pagePerm pb st p = Perm.none := by
  intro p hc
  obtain ⟨b1, b2⟩ := covers_bounds hc
  have hP := Nat.two_pow_pos pb
  obtain ⟨x, rfl⟩ : ∃ x, X = x * 2 ^ pb := ⟨X / 2 ^ pb, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hX)).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, Y = y * 2 ^ pb := ⟨Y / 2 ^ pb, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hY)).symm⟩
  have hm : ∀ a b : Nat, a * 2 ^ pb < b * 2 ^ pb → a < b := fun a b h =>
    Nat.lt_of_not_le fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ h'))
  have hpe : (p + 1) * 2 ^ pb = p * 2 ^ pb + 2 ^ pb := by rw [Nat.add_mul, Nat.one_mul]
  have h1 : x ≤ p := Nat.le_of_lt_succ (hm x (p + 1) (by omega))
  have h2 : p + 1 ≤ y := hm _ _ (by omega)
  have h1' := Nat.mul_le_mul_right (2 ^ pb) h1
  have h2' := Nat.mul_le_mul_right (2 ^ pb) h2
  have hs : Image.segPerm pb img.segments p = none := by
    rw [← List.append_nil img.segments, Seg.segPerm_head [] img.segments fun s hs => covers_false ?_]
    · rfl
    · rcases hseg s hs with h | h
      · exact Or.inl (Nat.le_trans h h1')
      · exact Or.inr (Nat.le_trans h2' h)
  have hk : img.isStackPage pb st p = false := by
    simp only [Image.isStackPage, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    intro h
    have := Nat.le_of_mul_le_mul_right (Nat.le_trans h2' hstk) hP
    omega
  simp [Image.pagePerm, hs, hk]

/-- The bytes `bs` at `a` in `m`, readable and not writable, so that no store changes them. -/
def Fixed (m : Memory) (a : UInt64) (bs : List UInt8) : Prop :=
  ∀ i < bs.length, m.readable (a + UInt64.ofNat i) = true ∧ m.writable (a + UInt64.ofNat i) = false ∧
    m.bytes (a + UInt64.ofNat i) = bs.getD i 0

theorem Fixed.frame {m m' : Memory} {a : UInt64} {bs : List UInt8} (h : Fixed m a bs)
    (hF : Memory.Frame m m') : Fixed m' a bs := fun i hi => by
  obtain ⟨h1, h2, h3⟩ := h i hi
  have hw : m'.writable (a + UInt64.ofNat i) = m.writable (a + UInt64.ofNat i) := by
    simp [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]
  have hr : m'.readable (a + UInt64.ofNat i) = m.readable (a + UInt64.ofNat i) := by
    simp [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]
  exact ⟨hr.trans h1, hw.trans h2, (hF.2.2 _ h2).trans h3⟩

/-- Code at fixed bytes stays in place across a frame. -/
theorem codeAt_frame {m m' : Memory} : ∀ {a : UInt64} {bs : List UInt8}, Fixed m a bs →
    m.CodeAt a bs → Memory.Frame m m' → m'.CodeAt a bs
  | _, [], _, _, _ => trivial
  | a, _ :: bs, hx, ⟨hxa, hb, hr⟩, hF => by
    have hx' : m'.executable a = m.executable a := by
      simp [Memory.executable, Memory.permAt, Memory.page, hF.1, hF.2.1]
    have hw0 := (hx 0 (by simp)).2.1
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hw0
    refine ⟨hx'.trans hxa, (hF.2.2 a hw0).trans hb, codeAt_frame (fun i hi => ?_) hr hF⟩
    have := hx (i + 1) (by simp; omega)
    rwa [show a + UInt64.ofNat (i + 1) = a + 1 + UInt64.ofNat i by
      rw [UInt64.add_assoc]; congr 1; simp [UInt64.add_comm], List.getD_cons_succ] at this

end Millipede.Load

/-! ## Where the linker puts the last zero region -/

namespace Millipede.Load

/-- Every segment of a linked image starts at or above the configured base. -/
theorem link_seg_ge {cfg : Link.Config} {objs : List Obj} {img : Image}
    (hk : Link.link cfg objs = .ok img) : ∀ sg ∈ img.segments, cfg.base ≤ sg.vaddr.toNat := by
  have hok := Link.link_ok hk
  obtain ⟨T, R, W, e, -, -, -, -, himg⟩ := hok.out
  have hord := Link.layout_order cfg objs
  have hfit := hok.fits
  have hlim := Link.limit_le cfg
  have hst := cfg.stackTop.toNat_lt
  have htb : (Link.layout cfg objs).textBase = cfg.base := rfl
  simp only at hord
  intro sg hsg
  rw [himg] at hsg
  simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hsg
  rcases hsg.1 with rfl | rfl | rfl <;> simp only [Link.mkSeg] <;>
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)] <;> omega

/-- Linking the object of a program places its zero-initialised regions from an address `B` at or
above the base, puts each region's symbol at `B` plus its offset, and ends the image with a segment
that ends where the regions end, rounded up to a page when the linker fills whole pages. -/
theorem link_bss {A : Asm.Arch} {asm : Asm.Assembler A} {cfg : Link.Config} {P : Asm.Prog A}
    {obj : Obj} {img : Image} (ho : Asm.assemble asm P = .ok obj)
    (hk : Link.link cfg [obj] = .ok img) (hpos : 0 < (Asm.asmBss P.entryName 0 P.bss).1) :
    ∃ B, cfg.base ≤ B ∧ B + (Asm.asmBss P.entryName 0 P.bss).1 ≤ Link.limit cfg ∧
      (∀ n off g, (⟨n, Asm.bssSec, off, g⟩ : Symbol) ∈ (Asm.asmBss P.entryName 0 P.bss).2 →
        Link.defAddr (Link.layout cfg [obj]) [obj] n = some (UInt64.ofNat (B + off))) ∧
      ∃ l s, img.segments = l ++ [s] ∧
        s.vaddr.toNat + s.memSize = if cfg.fullPages then
          Link.alignUp (B + (Asm.asmBss P.entryName 0 P.bss).1) (2 ^ cfg.pageBits)
        else B + (Asm.asmBss P.entryName 0 P.bss).1 := by
  have hO := Asm.objectsOf_assemble ho
  obtain ⟨text, relocs, fsyms, -, -, hobj⟩ := Asm.assembleObj_inv ho
  have hok := Link.link_ok hk
  obtain ⟨T, R, W, e, -, -, hW, -, himg⟩ := hok.out
  obtain ⟨bsec, hb⟩ : ∃ s : Section, s = ⟨".bss", .bss, 16, [], (Asm.asmBss P.entryName 0 P.bss).1⟩ :=
    ⟨_, rfl⟩
  have hsec : obj.sections = [⟨".text", .text, asm.align, text, 0⟩,
      ⟨".rodata", .rodata, 8, (Asm.asmData P.entryName 0 P.data).1, 0⟩, bsec] := by subst hb; rw [hobj]
  have hgW : Link.groupItems .rw [obj] = [⟨0, 2, bsec, obj.relocs⟩] := by
    simp [Link.groupItems, Link.items, Link.secItems, hsec, SecKind.group, hb]
  have hgT : ∀ it ∈ Link.groupItems .text [obj], it.idx = 0 := by
    simp [Link.groupItems, Link.items, Link.secItems, hsec, SecKind.group, hb]
  have hgR : ∀ it ∈ Link.groupItems .rodata [obj], it.idx = 1 := by
    simp [Link.groupItems, Link.items, Link.secItems, hsec, SecKind.group, hb]
  have hE : (Link.layout cfg [obj]).rwEnd = Link.alignUp (Link.layout cfg [obj]).rwBase 16 + bsec.size := by
    simp only [Link.layout, hgW, Link.placeEnd, hb]
  obtain ⟨B, hA, hpl⟩ := Link.secAddr_spec (cfg := cfg) (objs := [obj]) (j := 0) (o := obj) rfl
    (show obj.sections[2]? = some bsec by rw [hsec]; rfl)
  have hA' : B = Link.alignUp (Link.layout cfg [obj]).rwBase 16 := by
    simp only [Link.layout, List.mem_append] at hpl
    rcases hpl with (h | h) | h
    · have := hgT _ (Link.place_mem _ _ _ h).1; simp at this
    · have := hgR _ (Link.place_mem _ _ _ h).1; simp at this
    · rw [hgW] at h; simp [Link.place] at h; rw [hb] at h; exact h
  have hat : ∀ n off g, (⟨n, Asm.bssSec, off, g⟩ : Symbol) ∈ (Asm.asmBss P.entryName 0 P.bss).2 →
      Link.defAddr (Link.layout cfg [obj]) [obj] n = some (UInt64.ofNat (B + off)) := by
    intro n off g hs
    have hsym : (⟨n, Asm.bssSec, off, g⟩ : Symbol) ∈ obj.symbols := by
      rw [hobj]; exact List.mem_append_right _ hs
    obtain ⟨A2, hA2, hres, -⟩ := Link.link_symbol hk (j := 0) (o := obj) (by rfl) hsym
    have hA3 : Link.secAddr (Link.layout cfg [obj]) 0 2 = some A2 := hA2
    rw [hA] at hA3; cases hA3
    exact Link.resolve_defAddr hO.names hres
  generalize hsz : (Asm.asmBss P.entryName 0 P.bss).1 = Z at hpos hb ⊢
  have hE' : (Link.layout cfg [obj]).rwEnd = B + Z := by
    rw [hE, ← hA', hb]; simp [Section.size]
  have hfit := hok.fits
  have hAge : (Link.layout cfg [obj]).rwBase ≤ B := hA' ▸ Link.le_alignUp _ _
  have hord := Link.layout_order cfg [obj]
  have htb : (Link.layout cfg [obj]).textBase = cfg.base := rfl
  simp only at hord
  refine ⟨B, by omega, by omega, hat, ?_⟩
  have hP := Nat.two_pow_pos cfg.pageBits
  have hWl : (Link.layout cfg [obj]).rwBase + W.length = (Link.layout cfg [obj]).rwEnd :=
    (Link.emit_spec _ (fun _ _ _ h => Link.content_length h) _ _ _ hW).1
  have hlim := Link.limit_le cfg
  have hst := cfg.stackTop.toNat_lt
  have hal := Link.le_alignUp (B + Z) (2 ^ cfg.pageBits)
  have hfill : (Link.fill cfg (Link.layout cfg [obj]).rwBase W).length = (if cfg.fullPages then
      Link.alignUp (B + Z) (2 ^ cfg.pageBits) else B + Z) - (Link.layout cfg [obj]).rwBase := by
    simp only [Link.fill]
    split
    · simp only [List.length_append, List.length_replicate]; rw [hWl, hE']; omega
    · omega
  have hwb : (UInt64.ofNat (Link.layout cfg [obj]).rwBase).toNat = (Link.layout cfg [obj]).rwBase :=
    UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have hpos' : 0 < (Link.fill cfg (Link.layout cfg [obj]).rwBase W).length := by
    rw [hfill]; split <;> omega
  rw [himg]
  dsimp only
  rw [show ∀ a b c : Segment, [a, b, c] = [a, b] ++ [c] from fun _ _ _ => rfl, List.filter_append]
  refine ⟨_, _, congrArg (_ ++ ·) (List.filter_eq_self.2 (by simpa [Link.mkSeg] using hpos')), ?_⟩
  simp only [Link.mkSeg, hwb, hfill]
  split <;> omega

end Millipede.Load
