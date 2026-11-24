module

public import Millipede.Object.LinkProof

@[expose] public section

/-!
# A contiguous split links to the whole program's image

`Asm.link_split_same` says that splitting a program's functions over objects in their order, with
the data items and regions in the last object, does not change the linked image. The objects'
`.text` sections are aligned to `asm.align`, which divides every instruction's size, so the
linker places them one after another without padding, and each function lands at the address it
has in the whole program. The read-only data and the zero-initialised regions are in the last
object, whose sections come after the empty ones of the other objects. Every name then resolves
to the same address, so the relocated code, the data and the entry are those of the whole
program.

The proof computes both layouts. Under the assignment of each name to its one definition, the
assembler law gives the relocated `.text` of a group of functions as their code laid out one
after another, and the groups' code concatenates to the whole program's code.
-/

namespace Millipede.Link

/-- The total size of the sections of items. -/
def sizes : List Item → Nat
  | [] => 0
  | it :: its => it.sec.size + sizes its

theorem sizes_append : ∀ (xs ys : List Item), sizes (xs ++ ys) = sizes xs + sizes ys
  | [], _ => by simp [sizes]
  | x :: xs, ys => by simp only [List.cons_append, sizes, sizes_append xs ys]; omega

theorem alignUp_of_dvd {a k : Nat} (h : k ∣ a) : alignUp a k = a := by
  unfold alignUp
  split
  · rfl
  · rename_i hk
    obtain ⟨c, rfl⟩ := h
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have e : (k * c + k - 1) / k = c := by
      rw [show k * c + k - 1 = (k - 1) + c * k by rw [Nat.mul_comm]; omega,
        Nat.add_mul_div_right _ _ hk', Nat.div_eq_of_lt (by omega)]
      simp
    rw [e, Nat.mul_comm]

/-- Items whose alignments divide `g` and whose sizes are multiples of `g`, so that placed from a
multiple of `g` none of them is padded. -/
def NoPad (g : Nat) (its : List Item) : Prop := ∀ it ∈ its, it.sec.align ∣ g ∧ g ∣ it.sec.size

theorem placeEnd_noPad {g : Nat} : ∀ {its : List Item} {cur : Nat}, NoPad g its → g ∣ cur →
    placeEnd cur its = cur + sizes its
  | [], _, _, _ => by simp [placeEnd, sizes]
  | it :: its, cur, h, hc => by
    have h1 := h it List.mem_cons_self
    simp only [placeEnd, sizes]
    rw [alignUp_of_dvd (Nat.dvd_trans h1.1 hc),
      placeEnd_noPad (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Nat.dvd_add hc h1.2)]
    omega

theorem placeEnd_append : ∀ (cur : Nat) (xs ys : List Item),
    placeEnd cur (xs ++ ys) = placeEnd (placeEnd cur xs) ys
  | _, [], _ => rfl
  | cur, x :: xs, ys => by simp only [List.cons_append, placeEnd, placeEnd_append _ xs ys]

theorem emit_append (cont : Item → Nat → Option (List UInt8)) : ∀ (cur : Nat) (xs ys : List Item),
    emit cont cur (xs ++ ys) =
      (emit cont cur xs).bind fun B => (emit cont (placeEnd cur xs) ys).map (B ++ ·)
  | _, [], _ => by simp [emit, placeEnd]
  | cur, x :: xs, ys => by
    simp only [List.cons_append, emit, placeEnd, emit_append _ _ xs ys]
    cases cont x (alignUp cur x.sec.align) <;>
      cases emit cont (alignUp cur x.sec.align + x.sec.size) xs <;> simp
    cases emit cont _ ys <;> simp

/-- Sections of size zero that need no padding and whose contents are empty emit nothing. -/
theorem emit_empty (cont : Item → Nat → Option (List UInt8)) {cur : Nat} :
    ∀ (its : List Item), (∀ it ∈ its, it.sec.align ∣ cur ∧ it.sec.size = 0 ∧ cont it cur = some []) →
      emit cont cur its = some [] ∧ placeEnd cur its = cur
  | [], _ => ⟨rfl, rfl⟩
  | it :: its, h => by
    obtain ⟨h1, h2, h3⟩ := h it List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := emit_empty cont its fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [emit, placeEnd, alignUp_of_dvd h1, h2, Nat.add_zero, h3, ih1, Nat.sub_self,
      List.replicate_zero, List.append_nil, ih2, and_self]

/-- The section index of a group in an object the assembler makes. -/
def gIdx : Group → Nat
  | .text => 0
  | .rodata => 1
  | .rw => 2

/-- The section of group `g` of each object numbered from `j`, as items. -/
def gItems (g : Group) : Nat → List Obj → List Item
  | _, [] => []
  | j, o :: os => ⟨j, gIdx g, o.sections.getD (gIdx g) default, o.relocs⟩ :: gItems g (j + 1) os

theorem gItems_append (g : Group) : ∀ (j : Nat) (xs ys : List Obj),
    gItems g j (xs ++ ys) = gItems g j xs ++ gItems g (j + xs.length) ys
  | _, [], _ => by simp [gItems]
  | j, x :: xs, ys => by
    simp only [List.cons_append, gItems, gItems_append g (j + 1) xs ys, List.length_cons]
    rw [show j + 1 + xs.length = j + (xs.length + 1) by omega]

/-- An object with a `.text`, a `.rodata` and a `.bss` section in this order, as the assembler
makes them. -/
def Shaped (o : Obj) : Prop :=
  ∃ al t r b, o.sections = [⟨".text", .text, al, t, 0⟩, ⟨".rodata", .rodata, 8, r, 0⟩,
    ⟨".bss", .bss, 16, [], b⟩]

theorem items_filter : ∀ (j : Nat) (objs : List Obj), (∀ o ∈ objs, Shaped o) → ∀ g : Group,
    (items j objs).filter (fun it => it.sec.kind.group == g) = gItems g j objs
  | _, [], _, _ => rfl
  | j, o :: os, h, g => by
    obtain ⟨al, t, r, b, hs⟩ := h o List.mem_cons_self
    have ih := items_filter (j + 1) os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) g
    simp only [items, List.filter_append, ih, gItems, hs, secItems]
    cases g <;> simp [SecKind.group, gIdx]

theorem groupItems_eq {objs : List Obj} (h : ∀ o ∈ objs, Shaped o) (g : Group) :
    groupItems g objs = gItems g 0 objs := items_filter 0 objs h g

theorem gItems_idx : ∀ (g : Group) (j : Nat) (objs : List Obj) (it : Item), it ∈ gItems g j objs →
    it.idx = gIdx g
  | _, _, [], _, h => by simp [gItems] at h
  | g, j, o :: os, it, h => by
    simp only [gItems, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact gItems_idx g (j + 1) os it h

/-- In a list of sections placed from `cur`, the section of object `j + k` is found at `cur` plus
the sizes of the sections before it, when nothing before it pads. -/
theorem find_gItems {g : Group} {gg : Nat} : ∀ (objs : List Obj) (j k cur : Nat), k < objs.length →
    NoPad gg (gItems g j (objs.take k)) → gg ∣ cur →
    ((objs.getD k default).sections.getD (gIdx g) default).align ∣ gg →
    ((place cur (gItems g j objs)).find? (fun p => p.1.obj == j + k && p.1.idx == gIdx g)).map
      (·.2) = some (cur + sizes (gItems g j (objs.take k)))
  | [], _, _, _, hk, _, _, _ => by simp at hk
  | o :: os, j, 0, cur, _, _, hc, ha => by
    have := alignUp_of_dvd (Nat.dvd_trans ha hc)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at this
    simp [gItems, place, sizes, this]
  | o :: os, j, k + 1, cur, hk, hn, hc, ha => by
    have h1 := hn _ List.mem_cons_self
    simp only [List.take_succ_cons, gItems] at hn h1 ⊢
    have ih := find_gItems os (j + 1) k (cur + (o.sections.getD (gIdx g) default).size)
      (by simpa using hk) (fun x hx => hn x (List.mem_cons_of_mem _ hx))
      (Nat.dvd_add hc h1.2) (by simpa using ha)
    simp only [place, alignUp_of_dvd (Nat.dvd_trans h1.1 hc), List.find?_cons]
    have : (j == j + (k + 1)) = false := by simp
    simp only [this, Bool.false_and, sizes]
    rw [show j + 1 + k = j + (k + 1) by omega] at ih
    rw [ih]; congr 1; omega

/-- A search for a key of another group finds nothing in a group's placed sections. -/
theorem find_gItems_none {g : Group} {i j0 : Nat} (hi : i ≠ gIdx g) (cur j : Nat) (objs : List Obj) :
    (place cur (gItems g j objs)).find? (fun p => p.1.obj == j0 && p.1.idx == i) = none := by
  rw [List.find?_eq_none]
  intro p hp
  have := gItems_idx g j objs p.1 (place_mem _ _ _ hp).1
  simp [this, Ne.symm hi]

/-- The address of a section of a shaped object, from its group's placement. -/
theorem secAddr_gItems {cfg : Config} {objs : List Obj} (h : ∀ o ∈ objs, Shaped o) (g : Group)
    (k : Nat) :
    secAddr (layout cfg objs) k (gIdx g) =
      ((place (match g with
          | .text => (layout cfg objs).textBase
          | .rodata => (layout cfg objs).roBase
          | .rw => (layout cfg objs).rwBase) (gItems g 0 objs)).find?
        (fun p => p.1.obj == 0 + k && p.1.idx == gIdx g)).map (·.2) := by
  simp only [secAddr, layout, groupItems_eq h, List.find?_append, Nat.zero_add]
  cases g <;>
    simp [find_gItems_none (g := .text) (show 1 ≠ gIdx .text by decide),
      find_gItems_none (g := .text) (show 2 ≠ gIdx .text by decide),
      find_gItems_none (g := .rodata) (show 0 ≠ gIdx .rodata by decide),
      find_gItems_none (g := .rodata) (show 2 ≠ gIdx .rodata by decide),
      find_gItems_none (g := .rw) (show 0 ≠ gIdx .rw by decide),
      find_gItems_none (g := .rw) (show 1 ≠ gIdx .rw by decide), gIdx]

end Millipede.Link

namespace Millipede.Asm
open Millipede.Link

variable {A : Arch} {asm : Assembler A}

/-! ## Functions laid out one after another -/

/-- The total encoded size of the code of functions. -/
def fnsSize (A : Arch) : List (Fn A) → Nat
  | [] => 0
  | f :: fs => seqSize A f.code + fnsSize A fs

theorem fnsSize_append : ∀ (fs gs : List (Fn A)), fnsSize A (fs ++ gs) = fnsSize A fs + fnsSize A gs
  | [], _ => by simp [fnsSize]
  | f :: fs, gs => by simp only [List.cons_append, fnsSize, fnsSize_append fs gs]; omega

theorem fnsSize_dvd {k : Nat} (hk : ∀ i, k ∣ A.size i) : ∀ fs : List (Fn A), k ∣ fnsSize A fs
  | [] => Nat.dvd_zero k
  | _ :: fs => Nat.dvd_add (seqSize_dvd hk _) (fnsSize_dvd hk fs)

/-- The code of functions `fs` laid out one after another from address `base + off`, under `σ`. -/
def fnsCode (σ : String → Option UInt64) (base : UInt64) : Nat → List (Fn A) → Option (List UInt8)
  | _, [] => some []
  | off, f :: fs =>
    match f.bytes σ (base + UInt64.ofNat off), fnsCode σ base (off + seqSize A f.code) fs with
    | some c, some cs => some (c ++ cs)
    | _, _ => none

theorem fnsCode_shift (σ : String → Option UInt64) (base : UInt64) (c : Nat) :
    ∀ (off : Nat) (fs : List (Fn A)),
      fnsCode σ (base + UInt64.ofNat c) off fs = fnsCode σ base (c + off) fs
  | _, [] => rfl
  | off, f :: fs => by
    simp only [fnsCode, fnsCode_shift σ base c _ fs, UInt64.add_assoc, ← UInt64.ofNat_add,
      Nat.add_assoc]

theorem fnsCode_append (σ : String → Option UInt64) (base : UInt64) :
    ∀ (off : Nat) (fs gs : List (Fn A)), fnsCode σ base off (fs ++ gs) =
      (fnsCode σ base off fs).bind fun C =>
        (fnsCode σ base (off + fnsSize A fs) gs).map (C ++ ·)
  | off, [], gs => by simp [fnsCode, fnsSize]
  | off, f :: fs, gs => by
    simp only [List.cons_append, fnsCode, fnsCode_append σ base _ fs gs, fnsSize, Nat.add_assoc]
    cases f.bytes σ (base + UInt64.ofNat off) <;>
      cases fnsCode σ base (off + seqSize A f.code) fs <;> simp
    cases fnsCode σ base _ gs <;> simp

/-- After the relocations, the bytes of the assembled functions are their code laid out one after
another. -/
theorem asmFns_code (hl : asm.Laws) {ex : List String} {σ : String → Option UInt64}
    {base : UInt64} {N : Nat} (hw : base.toNat + N < 2 ^ 64) :
    ∀ (fs : List (Fn A)) (off : Nat) (bs : List UInt8) (rs : List Reloc)
      (ss : List Symbol), asmFns asm ex off fs = .ok (bs, rs, ss) →
      ∀ (pre post X : List UInt8), pre.length = off → off + bs.length ≤ N →
      applyRelocs σ base textSec rs (pre ++ bs ++ post) = some X →
      ∃ C, fnsCode σ base off fs = some C ∧ X = pre ++ C ++ post
  | [], off, bs, rs, ss, h, pre, post, X, _, _, hX => by
    cases h
    simp only [applyRelocs, List.append_nil, Option.some.injEq] at hX
    exact ⟨[], rfl, by simp [hX]⟩
  | f :: fs, off, bs, rs, ss, h, pre, post, X, hpre, hN, hX => by
    obtain ⟨bf, rf, bs', rs', ss', hp, hq, rfl, rfl, rfl⟩ := asmFns_cons_inv h
    simp only [List.length_append] at hN
    have hlenf := asmSeq_length hl _ _ _ _ hp
    have hA : Agree σ base N (f.refAddr σ (base + UInt64.ofNat off)) (fnLabels f off) := by
      refine ⟨fun _ => rfl, fun l t ht => ?_, hw⟩
      simp only [fnLabels] at ht
      split at ht
      · rename_i hl'
        cases ht
        have := labelOff_le f l
        refine ⟨?_, by omega⟩
        simp only [Fn.refAddr, hl', ↓reduceIte, UInt64.ofNat_add, UInt64.add_assoc]
      · cases ht
    rw [show pre ++ (bf ++ bs') ++ post = pre ++ bf ++ (bs' ++ post) by simp] at hX
    obtain ⟨Y, h₁, hX⟩ := applyRelocs_append_some hX
    obtain ⟨ins, code, hins, hcode, rfl⟩ :=
      asmSeq_spec hl hA _ _ _ _ hp pre (bs' ++ post) Y hpre (by omega) h₁
    have hsz := (resolveAt_size hl _ _ _ _ hins hcode).1
    obtain ⟨C, hC, rfl⟩ := asmFns_code hl hw fs _ bs' rs' ss' hq
      (pre ++ code) post X (by simp [hpre, hsz, hlenf])
      (by simp [hlenf]; omega) (by simpa using hX)
    have hbytes : f.bytes σ (base + UInt64.ofNat off) = some code := by
      simp only [Fn.bytes, Fn.resolve]
      rw [hins]; exact hcode
    refine ⟨code ++ C, ?_, by simp⟩
    simp only [fnsCode, hbytes, ← hlenf, hC]

/-- The name, section and offset of each function's symbol, for functions laid out from `off`. -/
def fnTab (A : Arch) : Nat → List (Fn A) → List (String × Nat × Nat)
  | _, [] => []
  | off, f :: fs => (f.name, textSec, off) :: fnTab A (off + seqSize A f.code) fs

theorem fnTab_append : ∀ (off : Nat) (fs gs : List (Fn A)),
    fnTab A off (fs ++ gs) = fnTab A off fs ++ fnTab A (off + fnsSize A fs) gs
  | _, [], _ => by simp [fnTab, fnsSize]
  | off, f :: fs, gs => by
    simp only [List.cons_append, fnTab, fnTab_append _ fs gs, fnsSize, Nat.add_assoc]

theorem fnTab_shift : ∀ (c off : Nat) (fs : List (Fn A)),
    fnTab A (c + off) fs = (fnTab A off fs).map fun t => (t.1, t.2.1, c + t.2.2)
  | _, _, [] => rfl
  | c, off, f :: fs => by simp only [fnTab, List.map_cons, Nat.add_assoc, fnTab_shift c _ fs]

/-- An entry of the table of functions laid out group after group lies in one group's table,
shifted by the size of the groups before it. -/
theorem mem_fnTab_flatten {x : String × Nat × Nat} : ∀ (gs : List (List (Fn A))),
    x ∈ fnTab A 0 gs.flatten → ∃ k g o, gs[k]? = some g ∧ (x.1, x.2.1, o) ∈ fnTab A 0 g ∧
      x.2.2 = fnsSize A (gs.take k).flatten + o
  | [], h => by simp [fnTab] at h
  | g :: gs, h => by
    rw [List.flatten_cons, fnTab_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, g, x.2.2, rfl, h, by simp [fnsSize]⟩
    · have e := fnTab_shift (A := A) (fnsSize A g) 0 gs.flatten
      rw [Nat.add_zero] at e
      rw [Nat.zero_add, e, List.mem_map] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨k, g', o, hk, hg, ho⟩ := mem_fnTab_flatten gs hy
      refine ⟨k + 1, g', o, by simpa using hk, hg, ?_⟩
      simp [ho, fnsSize_append]; omega

theorem asmFns_tab (hl : asm.Laws) {ex : List String} : ∀ (fs : List (Fn A)) (off : Nat)
    (bs : List UInt8) (rs : List Reloc) (ss : List Symbol), asmFns asm ex off fs = .ok (bs, rs, ss) →
    ss.map (fun s => (s.name, s.sec, s.offset)) = fnTab A off fs ∧ bs.length = fnsSize A fs
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | f :: fs, off, bs, rs, ss, h => by
    obtain ⟨bf, rf, bs', rs', ss', hp, hq, rfl, rfl, rfl⟩ := asmFns_cons_inv h
    have hlenf := asmSeq_length hl _ _ _ _ hp
    obtain ⟨h1, h2⟩ := asmFns_tab hl fs _ _ _ _ hq
    rw [hlenf] at h1
    simp [fnTab, fnsSize, h1, h2, hlenf]

/-! ## Data and regions do not depend on the exports -/

theorem asmData_ex (ex ex' : List String) : ∀ (off : Nat) (ds : List (String × List UInt8)),
    (asmData ex off ds).1 = (asmData ex' off ds).1 ∧
      (asmData ex off ds).2.map (fun s => (s.name, s.sec, s.offset)) =
        (asmData ex' off ds).2.map (fun s => (s.name, s.sec, s.offset))
  | _, [] => ⟨rfl, rfl⟩
  | off, d :: ds => by
    obtain ⟨h1, h2⟩ := asmData_ex ex ex' (off + d.2.length) ds
    simp only [asmData, h1, List.map_cons, h2, and_self]

theorem asmBss_ex (ex ex' : List String) : ∀ (off : Nat) (bs : List (String × Nat)),
    (asmBss ex off bs).1 = (asmBss ex' off bs).1 ∧
      (asmBss ex off bs).2.map (fun s => (s.name, s.sec, s.offset)) =
        (asmBss ex' off bs).2.map (fun s => (s.name, s.sec, s.offset))
  | _, [] => ⟨rfl, rfl⟩
  | off, b :: bs => by
    obtain ⟨h1, h2⟩ := asmBss_ex ex ex' ((off + 15) / 16 * 16 + b.2) bs
    simp only [asmBss, h1, List.map_cons, h2, and_self]

/-! ## Contiguous groups -/

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem groupFns_nil {grp : Nat → Nat} {k : Nat} : ∀ {i : Nat} {fs : List (Fn A)},
    (∀ j, i ≤ j → grp j ≠ k) → groupFns grp k i fs = []
  | _, [], _ => rfl
  | i, f :: fs, h => by
    simp only [groupFns, h i (Nat.le_refl _), ↓reduceIte]
    exact groupFns_nil fun j hj => h j (by omega)

theorem grp_mono {grp : Nat → Nat} (hm : ∀ i, grp i ≤ grp (i + 1)) :
    ∀ {i j : Nat}, i ≤ j → grp i ≤ grp j := by
  intro i j hij
  induction j with
  | zero => cases Nat.le_zero.1 hij; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (hm j)

/-- With a non-decreasing `grp`, the groups `m … m + c - 1` of the functions numbered from `i`, in
order, are those functions, when all of them lie in these groups. -/
theorem flatMap_groupFns {grp : Nat → Nat} (hm : ∀ i, grp i ≤ grp (i + 1)) :
    ∀ (fs : List (Fn A)) (i m c : Nat), (fs ≠ [] → m ≤ grp i) →
      (∀ j, j < fs.length → grp (i + j) < m + c) →
      (List.range' m c).flatMap (fun k => groupFns grp k i fs) = fs
  | [], _, _, _, _, _ => by simp [groupFns]
  | f :: fs, i, m, c, hlo, hhi => by
    have hi := hlo (by simp)
    have hic := hhi 0 (by simp)
    simp only [Nat.add_zero] at hic
    obtain ⟨a, b, ha, hb⟩ : ∃ a b, grp i = m + a ∧ c = a + 1 + b :=
      ⟨grp i - m, c - (grp i - m) - 1, by omega, by omega⟩
    have e : ∀ a b, List.range' m (a + 1 + b) =
        List.range' m a ++ List.range' (m + a) 1 ++ List.range' (m + a + 1) b := fun a b => by
      rw [List.range'_append_1, show m + a + 1 = m + (a + 1) by omega, List.range'_append_1]
    rw [hb, e, List.flatMap_append, List.flatMap_append]
    have hlow : (List.range' m a).flatMap (fun k => groupFns grp k i (f :: fs)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro k hk
      rw [List.mem_range'_1] at hk
      exact groupFns_nil fun j hj => by have := grp_mono hm hj; omega
    have hlow' : (List.range' m a).flatMap (fun k => groupFns grp k (i + 1) fs) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro k hk
      rw [List.mem_range'_1] at hk
      exact groupFns_nil fun j hj => by have := grp_mono hm (show i ≤ j by omega); omega
    have hmid : (List.range' (m + a) 1).flatMap (fun k => groupFns grp k i (f :: fs)) =
        f :: groupFns grp (m + a) (i + 1) fs := by
      simp [groupFns, ha]
    have hhigh : (List.range' (m + a + 1) b).flatMap (fun k => groupFns grp k i (f :: fs)) =
        (List.range' (m + a + 1) b).flatMap (fun k => groupFns grp k (i + 1) fs) := by
      refine flatMap_congr_mem fun k hk => ?_
      rw [List.mem_range'_1] at hk
      simp only [groupFns, show grp i ≠ k by omega, ↓reduceIte]
    have ih := flatMap_groupFns hm fs (i + 1) m (a + 1 + b)
      (fun _ => by have := hm i; omega)
      (fun j hj => by
        have := hhi (j + 1) (by simp; omega)
        rw [show i + 1 + j = i + (j + 1) by omega]; omega)
    rw [e, List.flatMap_append, List.flatMap_append, hlow', List.nil_append] at ih
    rw [hlow, hmid, hhigh, List.nil_append, List.cons_append]
    congr 1
    have e1 : (List.range' (m + a) 1).flatMap (fun k => groupFns grp k (i + 1) fs) =
        groupFns grp (m + a) (i + 1) fs := by simp
    rw [e1] at ih
    exact ih

/-! ## The objects of a split -/

theorem assembleParts_length {ex : List String} : ∀ {Qs : List (Prog A)} {os : List Obj},
    assembleParts asm ex Qs = .ok os → os.length = Qs.length
  | [], os, h => by cases h; rfl
  | Q :: Qs, os, h => by
    simp only [assembleParts, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hos
    cases h
    simp [assembleParts_length hos]

/-- Inversion for `assembleSplit`. -/
theorem assembleSplit_inv {P : Prog A} {n : Nat} {grp : Nat → Nat} {objs : List Obj}
    (h : assembleSplit asm P n grp = .ok objs) :
    0 < n ∧ (∀ i, i < P.funs.length → grp i < n) ∧
      (objs.flatMap fun o => o.symbols.map (·.name)).Nodup ∧ objs.length = n ∧
      ∃ xs, ∀ k, k < n → ∃ o, objs[k]? = some o ∧ assembleObj asm xs (P.part grp n k) = .ok o := by
  simp only [assembleSplit, bind, Except.bind] at h
  split at h
  · rename_i hc
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
    split at h
    · cases h
    rename_i raw _
    split at h
    · cases h
    rename_i hos
    simp only [pure, Except.pure] at h
    split at h
    · rename_i hn
      cases h
      refine ⟨hc.1, hc.2, hn, by simpa using assembleParts_length hos,
        P.entryName ++ raw.flatMap Obj.externs, fun k hk => ?_⟩
      exact assembleParts_get hos (by simp [hk])
    · cases h
  · cases h

end Millipede.Asm

namespace Millipede.Asm
open Millipede.Link

variable {A : Arch} {asm : Assembler A}

/-- The relocated `.text` sections of objects that hold groups of functions, placed one after
another from `cur`, are the groups' code laid out one after another, under any symbol assignment
that extends every object's resolution. -/
theorem emit_text (hl : asm.Laws) (hsz : ∀ i, asm.align ∣ A.size i) {L : Layout}
    {objs : List Obj} {σ : String → Option UInt64}
    (hσ : ∀ j n a, resolve L objs j n = some a → σ n = some a) :
    ∀ (os : List Obj) (gs : List (List (Fn A))) (j cur : Nat),
      os.length = gs.length →
      (∀ i, i < os.length → ∃ ex text ss,
        asmFns asm ex 0 (gs.getD i []) = .ok (text, (os.getD i default).relocs, ss) ∧
        (os.getD i default).sections.getD 0 default = ⟨".text", .text, asm.align, text, 0⟩) →
      asm.align ∣ cur →
      NoPad asm.align (gItems .text j os) ∧ sizes (gItems .text j os) = fnsSize A gs.flatten ∧
      ∀ T, cur + fnsSize A gs.flatten < 2 ^ 64 → emit (content L objs) cur (gItems .text j os) = some T →
        fnsCode σ (UInt64.ofNat cur) 0 gs.flatten = some T
  | [], [], _, _, _, _, _ => ⟨fun _ h => by simp [gItems] at h, rfl,
      fun T _ h => by cases h; rfl⟩
  | [], _ :: _, _, _, hl', _, _ => by simp at hl'
  | _ :: _, [], _, _, hl', _, _ => by simp at hl'
  | o :: os, g :: gs, j, cur, hlen, hobj, hc => by
    obtain ⟨ex, text, ss, hq, hsec⟩ := hobj 0 (by simp)
    simp only [List.getD_cons_zero] at hq hsec
    obtain ⟨-, hlen1⟩ := asmFns_tab hl _ _ _ _ _ hq
    have hdvd : asm.align ∣ fnsSize A g := fnsSize_dvd hsz g
    obtain ⟨ih1, ih2, ih3⟩ := emit_text hl hsz hσ os gs (j + 1) (cur + fnsSize A g)
      (by simpa using hlen) (fun i hi => by simpa using hobj (i + 1) (by simp; omega))
      (Nat.dvd_add hc hdvd)
    have hsize : (o.sections.getD 0 default).size = fnsSize A g := by
      rw [hsec]; simp [Section.size, hlen1]
    have hitems : gItems .text j (o :: os) =
        ⟨j, 0, ⟨".text", .text, asm.align, text, 0⟩, o.relocs⟩ :: gItems .text (j + 1) os := by
      simp only [gItems, gIdx, hsec]
    have hal : Link.alignUp cur asm.align = cur := Link.alignUp_of_dvd hc
    refine ⟨fun it hit => ?_, ?_, fun T hw h => ?_⟩
    · rw [hitems, List.mem_cons] at hit
      rcases hit with rfl | hit
      · exact ⟨Nat.dvd_refl _, by simp [Section.size, hlen1, hdvd]⟩
      · exact ih1 it hit
    · simp only [gItems, gIdx, sizes, hsize, ih2, List.flatten_cons, fnsSize_append]
    · rw [hitems] at h
      simp only [emit, hal, Section.size, hlen1, Nat.add_zero] at h
      split at h
      · rename_i X B hX hB
        cases h
        simp only [content, Option.map_eq_some_iff] at hX
        obtain ⟨Y, hY, rfl⟩ := hX
        simp only [List.flatten_cons, fnsSize_append] at hw
        have hY' := applyRelocs_mono (hσ j) _ _ _ _ _ hY
        have hcur : (UInt64.ofNat cur).toNat = cur := by
          simp [UInt64.toNat_ofNat']; omega
        obtain ⟨C, hC, hYC⟩ := asmFns_code hl (N := text.length)
          (by rw [hcur, hlen1]; omega) g 0 text _ ss hq [] [] Y rfl (by simp)
          (by simpa [textSec] using hY')
        simp only [List.nil_append, List.append_nil] at hYC
        subst hYC
        have hB' := ih3 B (by omega) hB
        rw [List.flatten_cons, fnsCode_append, hC, Option.bind_some, Nat.zero_add,
          ← Nat.add_zero (fnsSize A g), ← fnsCode_shift, ← UInt64.ofNat_add, hB']
        simp
      · cases h

end Millipede.Asm

namespace Millipede.Link

theorem mem_gItems {g : Group} : ∀ {j : Nat} {os : List Obj} {it : Item}, it ∈ gItems g j os →
    ∃ o ∈ os, it.sec = o.sections.getD (gIdx g) default ∧ it.relocs = o.relocs ∧ it.idx = gIdx g
  | _, [], _, h => by simp [gItems] at h
  | j, o :: os, it, h => by
    simp only [gItems, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨o, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨o', ho', h1, h2, h3⟩ := mem_gItems h
      exact ⟨o', List.mem_cons_of_mem _ ho', h1, h2, h3⟩

/-- The contents of a section that no relocation patches are its bytes and its zero fill. -/
theorem content_norel {L : Layout} {objs : List Obj} {it : Item} (a : Nat)
    (h : ∀ r ∈ it.relocs, r.sec ≠ it.idx) :
    content L objs it a = some (it.sec.bytes ++ List.replicate it.sec.bssSize 0) := by
  simp [content, Asm.applyRelocs_other _ _ _ _ _ h]

/-- A data group whose sections before the last are empty emits the last section's contents, and
ends after it. -/
theorem emit_last {L : Layout} {objs : List Obj} (g : Group) {cur j : Nat} (pre : List Obj)
    (last : Obj)
    (hpre : ∀ o ∈ pre, (o.sections.getD (gIdx g) default).bytes = [] ∧
      (o.sections.getD (gIdx g) default).bssSize = 0 ∧
      (o.sections.getD (gIdx g) default).align ∣ cur ∧ ∀ r ∈ o.relocs, r.sec ≠ gIdx g)
    (hal : (last.sections.getD (gIdx g) default).align ∣ cur)
    (hrl : ∀ r ∈ last.relocs, r.sec ≠ gIdx g) :
    emit (content L objs) cur (gItems g j (pre ++ [last])) =
        some ((last.sections.getD (gIdx g) default).bytes ++
          List.replicate (last.sections.getD (gIdx g) default).bssSize 0) ∧
      placeEnd cur (gItems g j (pre ++ [last])) =
        cur + (last.sections.getD (gIdx g) default).size := by
  obtain ⟨he, hp⟩ := emit_empty (content L objs) (cur := cur) (gItems g j pre) fun it hit => by
    obtain ⟨o, ho, h1, h2, h3⟩ := mem_gItems hit
    obtain ⟨b0, z0, a0, r0⟩ := hpre o ho
    refine ⟨by rw [h1]; exact a0, by rw [h1, Section.size, b0, z0]; rfl, ?_⟩
    rw [content_norel _ (by rw [h2, h3]; exact r0), h1, b0, z0]
    rfl
  rw [gItems_append, emit_append, placeEnd_append, he, hp]
  simp only [gItems, emit, placeEnd, alignUp_of_dvd hal, Option.bind_some, Nat.sub_self,
    List.replicate_zero, List.nil_append]
  rw [content_norel _ (by exact hrl)]
  simp

end Millipede.Link

namespace Millipede.Asm
open Millipede.Link

variable {A : Arch} {asm : Assembler A}

theorem asmData_sec {ex : List String} : ∀ (off : Nat) (ds : List (String × List UInt8)),
    ∀ s ∈ (asmData ex off ds).2, s.sec = rodataSec
  | _, [], _, h => by simp [asmData] at h
  | off, d :: ds, s, h => by
    simp only [asmData, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact asmData_sec _ ds s h

theorem asmBss_sec {ex : List String} : ∀ (off : Nat) (bs : List (String × Nat)),
    ∀ s ∈ (asmBss ex off bs).2, s.sec = bssSec
  | _, [], _, h => by simp [asmBss] at h
  | off, b :: bs, s, h => by
    simp only [asmBss, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact asmBss_sec _ bs s h

theorem fnTab_sec : ∀ (off : Nat) (fs : List (Fn A)) (x : String × Nat × Nat), x ∈ fnTab A off fs →
    x.2.1 = textSec
  | _, [], _, h => by simp [fnTab] at h
  | off, f :: fs, x, h => by
    simp only [fnTab, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact fnTab_sec _ fs x h

theorem sizes_zero : ∀ (its : List Item), (∀ it ∈ its, it.sec.size = 0) → sizes its = 0
  | [], _ => rfl
  | it :: its, h => by
    simp only [sizes, h it List.mem_cons_self, sizes_zero its fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The triple of a symbol, without its visibility. -/
def triple (s : Symbol) : String × Nat × Nat := (s.name, s.sec, s.offset)

/-- An entry of a list of symbols' triples belongs to one of the symbols. -/
theorem mem_triples {ss : List Symbol} {x : String × Nat × Nat} (h : x ∈ ss.map triple) :
    ∃ s ∈ ss, s.name = x.1 ∧ s.sec = x.2.1 ∧ s.offset = x.2.2 := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  exact ⟨s, hs, rfl, rfl, rfl⟩

end Millipede.Asm

namespace Millipede.Asm
open Millipede.Link

variable {A : Arch} {asm : Assembler A}

/-- Linking the objects of a contiguous split gives the image of the whole program. The groups
follow the order of the functions, `asm.align` divides every instruction's size and the page
size, and pages are at least 16 bytes. -/
theorem link_split_same (hl : asm.Laws) (hsz : ∀ i, asm.align ∣ A.size i)
    {P : Prog A} {n : Nat} {grp : Nat → Nat} (hm : ∀ i, grp i ≤ grp (i + 1))
    {objs : List Obj} {obj : Obj} (hs : assembleSplit asm P n grp = .ok objs)
    (hw : assemble asm P = .ok obj) {cfg : Config} (hpg : asm.align ∣ 2 ^ cfg.pageBits)
    (h16 : 16 ∣ 2 ^ cfg.pageBits) {img img' : Image}
    (hL : link cfg [obj] = .ok img) (hL' : link cfg objs = .ok img') : img = img' := by
  obtain ⟨hn0, hgrp, hnames, hlen, xs, hobjs⟩ := assembleSplit_inv hs
  obtain ⟨text, rel, fsyms, hq, -, hobj⟩ := assembleObj_inv hw
  have hn1 : ([obj].flatMap fun o => o.symbols.map (·.name)).Nodup := by
    simpa using assembleObj_names hw
  -- the groups
  let G : Nat → List (Fn A) := fun k => groupFns grp k 0 P.funs
  let gs := (List.range n).map G
  have hgsl : gs.length = n := by simp [gs]
  have hflat : gs.flatten = P.funs := by
    have := flatMap_groupFns hm P.funs 0 0 n (fun _ => Nat.zero_le _)
      (fun j hj => by simpa using hgrp j hj)
    rw [← List.range_eq_range', List.flatMap_def] at this
    exact this
  have hgsk : ∀ k, k < n → gs[k]? = some (G k) := fun k hk => by simp [gs, hk]
  -- the objects of the split
  have hk : ∀ k, k < n → ∃ o tk ssk, objs[k]? = some o ∧
      asmFns asm xs 0 (G k) = .ok (tk, o.relocs, ssk) ∧
      o.sections = [⟨".text", .text, asm.align, tk, 0⟩,
        ⟨".rodata", .rodata, 8, (asmData xs 0 (P.part grp n k).data).1, 0⟩,
        ⟨".bss", .bss, 16, [], (asmBss xs 0 (P.part grp n k).bss).1⟩] ∧
      o.symbols = ssk ++ (asmData xs 0 (P.part grp n k).data).2 ++
        (asmBss xs 0 (P.part grp n k).bss).2 := by
    intro k hk
    obtain ⟨o, ho, ha⟩ := hobjs k hk
    obtain ⟨tk, rk, ssk, hqk, -, rfl⟩ := assembleObj_inv ha
    exact ⟨_, tk, ssk, ho, hqk, rfl, rfl⟩
  have hidxk : ∀ i, i < n → objs[i]? = some (objs.getD i default) := fun i hi => by
    obtain ⟨o, -, -, ho, -⟩ := hk i hi
    simp [List.getD_eq_getElem?_getD, ho]
  have hshape : ∀ o ∈ objs, Shaped o := by
    intro o ho
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.1 ho
    have hkn : k < n := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hk').1
    obtain ⟨o', tk, ssk, ho', -, hsec, -⟩ := hk k hkn
    rw [hk'] at ho'; cases ho'
    exact ⟨_, _, _, _, hsec⟩
  have hshape1 : ∀ o ∈ [obj], Shaped o := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; rw [hobj]
    exact ⟨_, _, _, _, rfl⟩
  have hrel : ∀ k, k < n → ∀ o, objs[k]? = some o → ∀ r ∈ o.relocs, r.sec = textSec := by
    intro k hkn o ho r hr
    obtain ⟨o', tk, ssk, ho', hqk, -, -⟩ := hk k hkn
    rw [ho] at ho'; cases ho'
    exact asmFns_relocs hl _ _ _ _ _ hqk r hr
  have hrel1 : ∀ r ∈ obj.relocs, r.sec = textSec := by
    rw [hobj]; exact asmFns_relocs hl _ _ _ _ _ hq
  -- the links
  have hok := link_ok hL
  have hok' := link_ok hL'
  obtain ⟨T, R, W, e, hT, hR, hW, he, rfl⟩ := hok.out
  obtain ⟨T', R', W', e', hT', hR', hW', he', rfl⟩ := hok'.out
  have hP := Nat.two_pow_pos cfg.pageBits
  have hbase : asm.align ∣ cfg.base := Nat.dvd_trans hpg (Nat.dvd_of_mod_eq_zero hok.base)
  -- index facts for `emit_text`
  have hidx : ∀ i, i < objs.length → ∃ ex tx ss,
      asmFns asm ex 0 (gs.getD i []) = .ok (tx, (objs.getD i default).relocs, ss) ∧
      (objs.getD i default).sections.getD 0 default = ⟨".text", .text, asm.align, tx, 0⟩ := by
    intro i hi
    rw [hlen] at hi
    obtain ⟨o, tk, ssk, ho, hqk, hsec, -⟩ := hk i hi
    have e1 : objs.getD i default = o := by simp [List.getD_eq_getElem?_getD, ho]
    have e2 : gs.getD i [] = G i := by simp [List.getD_eq_getElem?_getD, hgsk i hi]
    exact ⟨xs, tk, ssk, by rw [e1, e2]; exact hqk, by rw [e1, hsec]; rfl⟩
  have hidx1 : ∀ i, i < [obj].length → ∃ ex tx ss,
      asmFns asm ex 0 ([P.funs].getD i []) = .ok (tx, ([obj].getD i default).relocs, ss) ∧
      ([obj].getD i default).sections.getD 0 default = ⟨".text", .text, asm.align, tx, 0⟩ := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    refine ⟨P.entryName, text, fsyms, ?_, ?_⟩
    · simp only [List.getD_cons_zero]; rw [hobj]; exact hq
    · simp only [List.getD_cons_zero]; rw [hobj]; rfl
  have hσ' : ∀ j nm a, resolve (layout cfg objs) objs j nm = some a →
      defAddr (layout cfg objs) objs nm = some a :=
    fun _ _ _ h => resolve_defAddr hnames h
  obtain ⟨np', sz', tx'⟩ := emit_text hl hsz hσ' objs gs 0 cfg.base (by rw [hlen, hgsl]) hidx
    hbase
  obtain ⟨np1, sz1, -⟩ := emit_text hl hsz (L := layout cfg [obj])
    (σ := defAddr (layout cfg [obj]) [obj]) (fun _ _ _ h => resolve_defAddr hn1 h) [obj]
    [P.funs] 0 cfg.base rfl hidx1 hbase
  -- the text groups end at the same address
  have hTE : (layout cfg objs).textEnd = (layout cfg [obj]).textEnd := by
    show placeEnd cfg.base (groupItems .text objs) = placeEnd cfg.base (groupItems .text [obj])
    rw [groupItems_eq hshape, groupItems_eq hshape1, placeEnd_noPad np' hbase,
      placeEnd_noPad np1 hbase, sz', sz1, hflat]
    simp
  have hRB : (layout cfg objs).roBase = (layout cfg [obj]).roBase := by
    show Link.alignUp (layout cfg objs).textEnd _ = Link.alignUp (layout cfg [obj]).textEnd _
    rw [hTE]
  -- the last object, which holds the data items and regions
  obtain ⟨last, tl, ssl, hlast, hql, hsecl, hsyml⟩ := hk (n - 1) (by omega)
  have hpartl : P.part grp n (n - 1) = (⟨G (n - 1), P.data, 0, P.bss⟩ : Prog A) := by
    simp [Prog.part, show n - 1 + 1 = n by omega, G]
  rw [hpartl] at hsecl hsyml
  have hsplit : objs = objs.take (n - 1) ++ [last] := by
    have hl1 : n - 1 < objs.length := by omega
    have h1 : objs.drop (n - 1) = [last] := by
      rw [List.drop_eq_getElem_cons hl1, List.drop_eq_nil_of_le (by omega),
        (List.getElem?_eq_some_iff.1 hlast).2]
    rw [← h1, List.take_append_drop]
  -- the other objects have empty data sections and no relocations in them
  have hpre : ∀ o ∈ objs.take (n - 1),
      o.sections.getD 1 default = ⟨".rodata", .rodata, 8, [], 0⟩ ∧
      o.sections.getD 2 default = ⟨".bss", .bss, 16, [], 0⟩ ∧
      ∀ r ∈ o.relocs, r.sec = textSec := by
    intro o ho
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.1 ho
    rw [List.getElem?_take] at hk'
    split at hk'
    · rename_i hkn
      obtain ⟨o', tk, ssk, ho', -, hsec, -⟩ := hk k (by omega)
      rw [hk'] at ho'; cases ho'
      have hpk : P.part grp n k = (⟨G k, [], 0, []⟩ : Prog A) := by
        simp [Prog.part, show k + 1 ≠ n by omega, G]
      rw [hpk] at hsec
      refine ⟨by rw [hsec]; rfl, by rw [hsec]; rfl, hrel k (by omega) o hk'⟩
    · cases hk'
  have hroA : 16 ∣ (layout cfg objs).roBase :=
    Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero (alignUp_mod _ _ hP))
  have hroA1 : 16 ∣ (layout cfg [obj]).roBase :=
    Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero (alignUp_mod _ _ hP))
  have h8 : ∀ c, 16 ∣ c → 8 ∣ c := fun c h => Nat.dvd_trans (by decide) h
  -- read-only data
  have ro' := emit_last (L := layout cfg objs) (objs := objs) .rodata
    (cur := (layout cfg objs).roBase) (j := 0) (objs.take (n - 1)) last
    (fun o ho => by
      obtain ⟨h1, -, h3⟩ := hpre o ho
      simp only [gIdx]; rw [h1]
      exact ⟨rfl, rfl, h8 _ hroA, fun r hr => by rw [h3 r hr]; decide⟩)
    (by simp only [gIdx]; rw [hsecl]; exact h8 _ hroA)
    (fun r hr => by rw [hrel (n - 1) (by omega) last hlast r hr]; decide)
  rw [← hsplit] at ro'
  have ro1 := emit_last (L := layout cfg [obj]) (objs := [obj]) .rodata
    (cur := (layout cfg [obj]).roBase) (j := 0) [] obj (fun o ho => by simp at ho)
    (by simp only [gIdx]; rw [show (obj.sections.getD 1 default).align = 8 by rw [hobj]; rfl]
        exact h8 _ hroA1)
    (fun r hr => by rw [hrel1 r hr]; decide)
  rw [List.nil_append] at ro1
  have hsro : last.sections.getD (gIdx .rodata) default = obj.sections.getD (gIdx .rodata) default := by
    simp only [gIdx]; rw [hsecl, hobj]
    simp [(asmData_ex xs P.entryName 0 P.data).1]
  have hRR : R = R' := by
    have a1 := hR; have a2 := hR'
    rw [show (layout cfg [obj]).roBase = (layout cfg [obj]).roBase from rfl] at a1
    simp only [groupItems_eq hshape1] at a1
    simp only [groupItems_eq hshape] at a2
    rw [ro1.1] at a1; rw [ro'.1, hsro] at a2
    cases a1; cases a2; rfl
  have hRE : (layout cfg objs).roEnd = (layout cfg [obj]).roEnd := by
    show placeEnd (layout cfg objs).roBase (groupItems .rodata objs) =
      placeEnd (layout cfg [obj]).roBase (groupItems .rodata [obj])
    rw [groupItems_eq hshape, groupItems_eq hshape1, ro'.2, ro1.2, hsro, hRB]
  have hWB : (layout cfg objs).rwBase = (layout cfg [obj]).rwBase := by
    show Link.alignUp (layout cfg objs).roEnd _ = Link.alignUp (layout cfg [obj]).roEnd _
    rw [hRE]
  -- zero-initialised regions
  have hrwA : 16 ∣ (layout cfg objs).rwBase :=
    Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero (alignUp_mod _ _ hP))
  have hrwA1 : 16 ∣ (layout cfg [obj]).rwBase :=
    Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero (alignUp_mod _ _ hP))
  have rw' := emit_last (L := layout cfg objs) (objs := objs) .rw
    (cur := (layout cfg objs).rwBase) (j := 0) (objs.take (n - 1)) last
    (fun o ho => by
      obtain ⟨-, h2, h3⟩ := hpre o ho
      simp only [gIdx]; rw [h2]
      exact ⟨rfl, rfl, hrwA, fun r hr => by rw [h3 r hr]; decide⟩)
    (by simp only [gIdx]; rw [hsecl]; exact hrwA)
    (fun r hr => by rw [hrel (n - 1) (by omega) last hlast r hr]; decide)
  rw [← hsplit] at rw'
  have rw1 := emit_last (L := layout cfg [obj]) (objs := [obj]) .rw
    (cur := (layout cfg [obj]).rwBase) (j := 0) [] obj (fun o ho => by simp at ho)
    (by simp only [gIdx]; rw [show (obj.sections.getD 2 default).align = 16 by rw [hobj]; rfl]
        exact hrwA1)
    (fun r hr => by rw [hrel1 r hr]; decide)
  rw [List.nil_append] at rw1
  have hsrw : last.sections.getD (gIdx .rw) default = obj.sections.getD (gIdx .rw) default := by
    simp only [gIdx]; rw [hsecl, hobj]
    simp [(asmBss_ex xs P.entryName 0 P.bss).1]
  have hWW : W = W' := by
    have a1 := hW; have a2 := hW'
    simp only [groupItems_eq hshape1] at a1
    simp only [groupItems_eq hshape] at a2
    rw [rw1.1] at a1; rw [rw'.1, hsrw] at a2
    cases a1; cases a2; rfl
  -- section addresses
  have hidxT : ∀ k, k ≤ n → ∀ i, i < (objs.take k).length → ∃ ex tx ss,
      asmFns asm ex 0 ((gs.take k).getD i []) =
        .ok (tx, ((objs.take k).getD i default).relocs, ss) ∧
      ((objs.take k).getD i default).sections.getD 0 default =
        ⟨".text", .text, asm.align, tx, 0⟩ := by
    intro k hkn i hi
    simp only [List.length_take] at hi
    have e1 : (objs.take k).getD i default = objs.getD i default := by
      simp [List.getD_eq_getElem?_getD, show i < k by omega]
    have e2 : (gs.take k).getD i [] = gs.getD i [] := by
      simp [List.getD_eq_getElem?_getD, show i < k by omega]
    rw [e1, e2]
    exact hidx i (by omega)
  have hsecT : ∀ k, k < n →
      secAddr (layout cfg objs) k 0 = some (cfg.base + fnsSize A (gs.take k).flatten) := by
    intro k hkn
    have e := secAddr_gItems (cfg := cfg) hshape .text k
    simp only [gIdx] at e
    rw [e]
    have hkl : k < objs.length := by omega
    have hnp : NoPad asm.align (gItems .text 0 (objs.take k)) := fun it hit => np' it (by
      rw [← List.take_append_drop k objs, gItems_append]; exact List.mem_append_left _ hit)
    have hal : ((objs.getD k default).sections.getD (gIdx .text) default).align ∣ asm.align := by
      obtain ⟨-, tx, -, -, hs0⟩ := hidx k hkl
      simp only [gIdx]; rw [hs0]
      exact Nat.dvd_refl _
    have hf := find_gItems objs 0 k cfg.base hkl hnp hbase hal
    simp only [gIdx] at hf
    rw [show (layout cfg objs).textBase = cfg.base from rfl, hf]
    have := (emit_text hl hsz hσ' (objs.take k) (gs.take k) 0 cfg.base
      (by simp [hlen, hgsl]) (hidxT k (by omega)) hbase).2.1
    rw [this]
  have hsecT1 : secAddr (layout cfg [obj]) 0 0 = some cfg.base := by
    have e := secAddr_gItems (cfg := cfg) hshape1 .text 0
    simp only [gIdx] at e
    rw [e]
    have hf := find_gItems (g := .text) [obj] 0 0 cfg.base (by simp)
      (fun it hit => by simp [gItems] at hit) hbase
      (by rw [hobj]; exact Nat.dvd_refl asm.align)
    simp only [gIdx] at hf
    rw [show (layout cfg [obj]).textBase = cfg.base from rfl, hf]
    simp [gItems, sizes]
  have hnpD : ∀ g : Group, g ≠ .text → NoPad 16 (gItems g 0 (objs.take (n - 1))) ∧
      sizes (gItems g 0 (objs.take (n - 1))) = 0 := by
    intro g hg
    have hit : ∀ it ∈ gItems g 0 (objs.take (n - 1)), it.sec.align ∣ 16 ∧ it.sec.size = 0 := by
      intro it hit
      obtain ⟨o, ho, h1, -, -⟩ := mem_gItems hit
      obtain ⟨hr, hb, -⟩ := hpre o ho
      rw [h1]
      cases g with
      | text => exact absurd rfl hg
      | rodata => simp only [gIdx]; rw [hr]; exact ⟨by decide, rfl⟩
      | rw => simp only [gIdx]; rw [hb]; exact ⟨by decide, rfl⟩
    exact ⟨fun it h => ⟨(hit it h).1, by rw [(hit it h).2]; exact Nat.dvd_zero _⟩,
      sizes_zero _ fun it h => (hit it h).2⟩
  have hgetl : objs.getD (n - 1) default = last := by
    simp [List.getD_eq_getElem?_getD, hlast]
  have hsecR : secAddr (layout cfg objs) (n - 1) 1 = some (layout cfg objs).roBase := by
    have e := secAddr_gItems (cfg := cfg) hshape .rodata (n - 1)
    simp only [gIdx] at e
    rw [e]
    have hf := find_gItems (g := .rodata) objs 0 (n - 1) (layout cfg objs).roBase (by omega)
      (hnpD .rodata (by decide)).1 hroA
      (by rw [hgetl]; simp only [gIdx]; rw [hsecl]; exact (by decide : (8 : Nat) ∣ 16))
    simp only [gIdx] at hf
    rw [hf, (hnpD .rodata (by decide)).2, Nat.add_zero]
  have hal1 : (obj.sections.getD 1 default).align = 8 := by rw [hobj]; rfl
  have hal2 : (obj.sections.getD 2 default).align = 16 := by rw [hobj]; rfl
  have hsecR1 : secAddr (layout cfg [obj]) 0 1 = some (layout cfg [obj]).roBase := by
    have e := secAddr_gItems (cfg := cfg) hshape1 .rodata 0
    simp only [gIdx] at e
    rw [e]
    have hf := find_gItems (g := .rodata) [obj] 0 0 (layout cfg [obj]).roBase (by simp)
      (fun it hit => by simp [gItems] at hit) hroA1
      (by
        show (obj.sections.getD 1 default).align ∣ 16
        rw [hal1]; decide)
    simp only [gIdx] at hf
    rw [hf]; simp [gItems, sizes]
  have hsecW : secAddr (layout cfg objs) (n - 1) 2 = some (layout cfg objs).rwBase := by
    have e := secAddr_gItems (cfg := cfg) hshape .rw (n - 1)
    simp only [gIdx] at e
    rw [e]
    have hf := find_gItems (g := .rw) objs 0 (n - 1) (layout cfg objs).rwBase (by omega)
      (hnpD .rw (by decide)).1 hrwA
      (by rw [hgetl]; simp only [gIdx]; rw [hsecl]; exact Nat.dvd_refl 16)
    simp only [gIdx] at hf
    rw [hf, (hnpD .rw (by decide)).2, Nat.add_zero]
  have hsecW1 : secAddr (layout cfg [obj]) 0 2 = some (layout cfg [obj]).rwBase := by
    have e := secAddr_gItems (cfg := cfg) hshape1 .rw 0
    simp only [gIdx] at e
    rw [e]
    have hf := find_gItems (g := .rw) [obj] 0 0 (layout cfg [obj]).rwBase (by simp)
      (fun it hit => by simp [gItems] at hit) hrwA1
      (by
        show (obj.sections.getD 2 default).align ∣ 16
        rw [hal2]; decide)
    simp only [gIdx] at hf
    rw [hf]; simp [gItems, sizes]
  -- every name of the whole program resolves to the same address in the split
  have hσw : ∀ j nm a, resolve (layout cfg [obj]) [obj] j nm = some a →
      defAddr (layout cfg objs) objs nm = some a := by
    intro j nm a h
    have h1 := resolve_defAddr hn1 h
    unfold defAddr at h1
    split at h1
    · rename_i j' s hfs
      obtain ⟨-, o, ho, hs, hnm⟩ := findSym_mem hfs
      simp only [beq_iff_eq] at hnm
      subst hnm
      have hj' : j' = 0 := by
        rcases Nat.eq_zero_or_pos j' with h0 | h0
        · exact h0
        · rw [Nat.sub_zero, List.getElem?_eq_none (by simp; omega)] at ho; cases ho
      subst hj'
      simp only [Nat.sub_zero, List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      simp only [symAddr, Option.map_map] at h1
      have hs' := hs
      rw [hobj] at hs'
      rcases List.mem_append.1 hs' with hs' | hs'
      · rcases List.mem_append.1 hs' with hs' | hs'
        · -- a function
          have hm : triple s ∈ fnTab A 0 P.funs := by
            rw [← (asmFns_tab hl _ _ _ _ _ hq).1]; exact List.mem_map_of_mem hs'
          have hsec : s.sec = textSec := fnTab_sec _ _ _ hm
          rw [← hflat] at hm
          obtain ⟨k, g, o', hgk, hmg, hoff⟩ := mem_fnTab_flatten gs hm
          have hkn : k < n := by rw [← hgsl]; exact (List.getElem?_eq_some_iff.1 hgk).1
          rw [hgsk k hkn] at hgk; cases hgk
          obtain ⟨ok, tk, ssk, hok, hqk, -, hsymk⟩ := hk k hkn
          rw [← (asmFns_tab hl _ _ _ _ _ hqk).1] at hmg
          obtain ⟨s2, hs2, hn2, hc2, ho2⟩ := mem_triples hmg
          have hs2o : s2 ∈ ok.symbols := by
            rw [hsymk]; exact List.mem_append_left _ (List.mem_append_left _ hs2)
          have e2 := defAddr_sym (L := layout cfg objs) hnames hok hs2o
          simp only [triple] at hn2 hc2 hoff
          rw [hn2] at e2
          rw [e2, symAddr, hc2, hsec, show textSec = 0 from rfl, hsecT k hkn]
          rw [hsec, show textSec = 0 from rfl, hsecT1] at h1
          rw [← h1, ho2, hoff]
          simp [Nat.add_assoc]
        · -- a data item
          have hsec : s.sec = rodataSec := asmData_sec _ _ s hs'
          have hm := List.mem_map_of_mem (f := fun s : Symbol => (s.name, s.sec, s.offset)) hs'
          rw [(asmData_ex P.entryName xs 0 P.data).2] at hm
          obtain ⟨s2, hs2, hn2, hc2, ho2⟩ := mem_triples hm
          have hs2o : s2 ∈ last.symbols := by
            rw [hsyml]; exact List.mem_append_left _ (List.mem_append_right _ hs2)
          have e2 := defAddr_sym (L := layout cfg objs) hnames hlast hs2o
          simp only at hn2 hc2 ho2
          rw [hn2] at e2
          rw [e2, symAddr, hc2, hsec, show rodataSec = 1 from rfl, hsecR, hRB]
          rw [hsec, show rodataSec = 1 from rfl, hsecR1] at h1
          rw [← h1, ho2]; rfl
      · -- a region
        have hsec : s.sec = bssSec := asmBss_sec _ _ s hs'
        have hm := List.mem_map_of_mem (f := fun s : Symbol => (s.name, s.sec, s.offset)) hs'
        rw [(asmBss_ex P.entryName xs 0 P.bss).2] at hm
        obtain ⟨s2, hs2, hn2, hc2, ho2⟩ := mem_triples hm
        have hs2o : s2 ∈ last.symbols := by rw [hsyml]; exact List.mem_append_right _ hs2
        have e2 := defAddr_sym (L := layout cfg objs) hnames hlast hs2o
        simp only at hn2 hc2 ho2
        rw [hn2] at e2
        rw [e2, symAddr, hc2, hsec, show bssSec = 2 from rfl, hsecW, hWB]
        rw [hsec, show bssSec = 2 from rfl, hsecW1] at h1
        rw [← h1, ho2]; rfl
    · cases h1
  -- the text
  have hw64 : cfg.base + fnsSize A P.funs < 2 ^ 64 := by
    have e1 : (layout cfg [obj]).textEnd = cfg.base + fnsSize A P.funs := by
      show placeEnd cfg.base (groupItems .text [obj]) = _
      rw [groupItems_eq hshape1, placeEnd_noPad np1 hbase, sz1]
      simp
    have ho := layout_order cfg [obj]
    have hf := hok.fits
    have hlim := limit_le cfg
    have h64 := cfg.stackTop.toNat_lt
    simp only at ho
    omega
  have hTT : T = T' := by
    have a1 := hT
    have a2 := hT'
    simp only [groupItems_eq hshape1] at a1
    simp only [groupItems_eq hshape] at a2
    have c1 := (emit_text hl hsz (L := layout cfg [obj]) (objs := [obj])
      (σ := defAddr (layout cfg objs) objs) hσw [obj] [P.funs] 0 cfg.base rfl hidx1
      hbase).2.2 T (by simpa using hw64) a1
    have c2 := tx' T' (by rw [hflat]; exact hw64) a2
    rw [hflat] at c2
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at c1
    rw [c1] at c2
    exact Option.some.inj c2
  -- the entry
  have hee : e = e' := by
    obtain ⟨j1, o1, y1, -, -, -, -, -, hr⟩ := link_entry hL
    obtain ⟨j2, o2, y2, -, -, -, -, -, hr'⟩ := link_entry hL'
    have a1 := hσw _ _ _ hr
    have a2 := resolve_defAddr hnames hr'
    rw [a1] at a2
    exact Option.some.inj a2
  rw [hTT, hRR, hWW, hee, show (layout cfg objs).textBase = (layout cfg [obj]).textBase from rfl,
    hRB, hWB]

end Millipede.Asm
