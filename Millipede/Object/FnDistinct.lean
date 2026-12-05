module

public import Millipede.Object.ModuleInit
public import Millipede.Object.LinkProof
public import Millipede.Object.ModuleLink

@[expose] public section

/-!
# Distinct addresses of linked functions

The code of two functions of a linked program occupies disjoint address ranges when their symbols
have different names, so two such functions whose code is not empty sit at different addresses. The assembler lays a part's functions out end to end in its `.text`
section, so a function of positive size ends before the next symbol of the section starts, and the
linker places the sections of all objects one after another, so two sections do not overlap.

`asmFns_layout` gives the first fact and `place_pairwise` with `layout_pairwise` the second.
`link_fn_disjoint` combines them for any objects of a program: the code ranges `[a, a + size)` of
two functions with different names do not overlap, and `link_fn_fits` keeps each range below
`2^64`. `link_fn_addr_ne` follows for functions with code.
-/

namespace Millipede.Asm
open Millipede.Link

variable {A : Arch} {asm : Assembler A}

/-- Each function that `asmFns` lays out from `off` has its symbol at some position `p` of the
symbols, at an offset `o` with its code inside the bytes, and every symbol after position `p`
starts at or after the end of the function's code. Every symbol starts at or after `off`. The proof
is by induction on the functions, with the head's code length from `asmSeq_length`. -/
theorem asmFns_layout (hl : asm.Laws) {ex : List String} :
    ∀ (fs : List (Fn A)) (off : Nat) (bs : List UInt8) (rs : List Reloc) (ss : List Symbol),
      asmFns asm ex off fs = .ok (bs, rs, ss) →
      (∀ t ∈ ss, off ≤ t.offset) ∧
      ∀ f ∈ fs, ∃ (p o : Nat), ss[p]? = some ⟨f.name, textSec, o, ex.contains f.name⟩ ∧ off ≤ o ∧
        o + seqSize A f.code ≤ off + bs.length ∧
        ∀ (q : Nat) (t : Symbol), p < q → ss[q]? = some t → o + seqSize A f.code ≤ t.offset
  | [], _, bs, rs, ss, h => by cases h; simp
  | g :: fs, off, bs, rs, ss, h => by
    obtain ⟨bf, rf, bs', rs', ss', hp, hq, rfl, -, rfl⟩ := asmFns_cons_inv h
    have hlen := asmSeq_length hl _ _ _ _ hp
    obtain ⟨hlo, hfs⟩ := asmFns_layout hl fs _ _ _ _ hq
    refine ⟨fun t ht => ?_, fun f hf => ?_⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact Nat.le_refl _
      · have := hlo t ht; omega
    rcases List.mem_cons.1 hf with rfl | hf
    · -- the head sits at `off`, and every later symbol starts after its code
      refine ⟨0, off, rfl, Nat.le_refl _, by simp; omega, fun q t hq ht => ?_⟩
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have := hlo t (List.mem_of_getElem? (by simpa using ht))
      omega
    · obtain ⟨p, o, hsp, h1, h2, h3⟩ := hfs f hf
      refine ⟨p + 1, o, by simpa using hsp, by omega, by simp; omega, fun q t hpq ht => ?_⟩
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact h3 q t (by omega) (by simpa using ht)

end Millipede.Asm

namespace Millipede.Link

/-- Two distinct members of a list ordered by `R` stand in `R` one way or the other. -/
theorem pairwise_either {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · exact .inl (ha' ▸ h.1 _ hb')
    · exact .inr (hb' ▸ h.1 _ ha')
    · exact pairwise_either h.2 ha' hb' hab

/-- The sections that `place` lays out from `cur` follow one another: each ends at or before the
start of every later one. -/
theorem place_pairwise : ∀ (cur : Nat) (its : List Item),
    (place cur its).Pairwise fun p q => p.2 + p.1.sec.size ≤ q.2
  | _, [] => List.Pairwise.nil
  | cur, it :: its => by
    simp only [place]
    refine List.Pairwise.cons (fun q hq => (place_mem _ its q hq).2.1) (place_pairwise _ its)

/-- The linker's sections do not overlap: in its list of placements each section ends at or
before the start of every later one. The three groups are placed one after another, each from an
address at or after the end of the one before. -/
theorem layout_pairwise (cfg : Config) (objs : List Obj) :
    (layout cfg objs).placed.Pairwise fun p q => p.2 + p.1.sec.size ≤ q.2 := by
  simp only [layout]
  -- each group starts at or after the end of the group before it
  have hgap : ∀ (c c' : Nat) (its its' : List Item), placeEnd c its ≤ c' →
      ∀ p ∈ place c its, ∀ q ∈ place c' its', p.2 + p.1.sec.size ≤ q.2 := by
    intro c c' its its' hc p hp q hq
    have := (place_mem _ _ _ hp).2.2
    have := (place_mem _ _ _ hq).2.1
    omega
  have h1 := le_alignUp (placeEnd cfg.base (groupItems .text objs)) (2 ^ cfg.pageBits)
  have h2 := le_alignUp (placeEnd (alignUp (placeEnd cfg.base (groupItems .text objs))
    (2 ^ cfg.pageBits)) (groupItems .rodata objs)) (2 ^ cfg.pageBits)
  have h3 := le_placeEnd (alignUp (placeEnd cfg.base (groupItems .text objs)) (2 ^ cfg.pageBits))
    (groupItems .rodata objs)
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨place_pairwise _ _, place_pairwise _ _,
    fun p hp q hq => hgap _ _ _ _ h1 p hp q hq⟩, place_pairwise _ _, fun p hp q hq => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hgap _ _ _ (groupItems .rw objs) (by omega) p hp q hq
  · exact hgap _ _ _ _ h2 p hp q hq

end Millipede.Link

namespace Millipede.Asm
open Millipede.Link

variable {A : Arch} {asm : Assembler A}

/-- The text symbol of function `f` of a part `Q` assembled into object `obj`, number `j` of the
objects: its position `p` among the object's symbols, its offset `o` and the address `T` of the
object's `.text`, which holds the function's code and ends below `2^64`. Every later symbol of
`.text` starts after the function's code. -/
structure TextSym (cfg : Config) (objs : List Obj) (j : Nat) (obj : Obj) (f : Fn A) (p o T : Nat) :
    Prop where
  /-- the object is number `j` -/
  isObj : objs[j]? = some obj
  /-- the symbol of `f` at position `p` -/
  sym : ∃ g, obj.symbols[p]? = some ⟨f.name, textSec, o, g⟩
  /-- the address of the object's `.text`, which lies in the image -/
  sec : ∃ s, obj.sections[textSec]? = some s ∧ secAddr (layout cfg objs) j textSec = some T ∧
    ((⟨j, textSec, s, obj.relocs⟩ : Item), T) ∈ (layout cfg objs).placed ∧
    o + seqSize A f.code ≤ s.size ∧ T + s.size < 2 ^ 64
  /-- the defined address of `f`'s name -/
  addr : resolve (layout cfg objs) objs j f.name = some (UInt64.ofNat (T + o))
  /-- every later `.text` symbol starts after the code -/
  after : ∀ (q : Nat) (t : Symbol), p < q → obj.symbols[q]? = some t → t.sec = textSec → o + seqSize A f.code ≤ t.offset

/-- Every symbol that `asmData` lays out is in `.rodata`. -/
theorem asmData_sec {ex : List String} : ∀ (off : Nat) (ds : List (String × List UInt8)),
    ∀ t ∈ (asmData ex off ds).2, t.sec = rodataSec
  | _, [], t, h => by simp [asmData] at h
  | off, d :: ds, t, h => by
    simp only [asmData, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact asmData_sec _ ds t h

/-- Every symbol that `asmBss` lays out is in `.bss`. -/
theorem asmBss_sec {ex : List String} : ∀ (off : Nat) (bs : List (String × Nat)),
    ∀ t ∈ (asmBss ex off bs).2, t.sec = bssSec
  | _, [], t, h => by simp [asmBss] at h
  | off, b :: bs, t, h => by
    simp only [asmBss, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact asmBss_sec _ bs t h

/-- Every function of objects of a program has a text symbol in the object of its part. -/
theorem textSym_of (hl : asm.Laws) {P : Prog A} {objs : List Obj} (hO : ObjectsOf asm P objs)
    {cfg : Config} {img : Image} (hL : link cfg objs = .ok img) {f : Fn A} (hf : f ∈ P.funs) :
    ∃ j obj p o T, TextSym cfg objs j obj f p o T := by
  obtain ⟨Q, j, obj, ⟨ho, ex, hA⟩, hfQ⟩ := hO.funs f hf
  obtain ⟨text, relocs, fsyms, hq, -, hobj⟩ := assembleObj_inv hA
  obtain ⟨-, hlay⟩ := asmFns_layout hl _ _ _ _ _ hq
  obtain ⟨p, o, hp, -, hend, hafter⟩ := hlay f hfQ
  have hsyms : obj.symbols = fsyms ++ (asmData ex 0 Q.data).2 ++ (asmBss ex 0 Q.bss).2 := by
    rw [hobj]
  have hplt : p < fsyms.length := (List.getElem?_eq_some_iff.1 hp).1
  have hsym : obj.symbols[p]? = some ⟨f.name, textSec, o, ex.contains f.name⟩ := by
    rw [hsyms, List.append_assoc, List.getElem?_append_left hplt, hp]
  have hsec : obj.sections[textSec]? = some ⟨".text", .text, asm.align, text, 0⟩ := by
    rw [hobj]; rfl
  obtain ⟨T, X, hT, hTl, -⟩ := link_section hL ho hsec
  obtain ⟨T', hT', hpl⟩ := secAddr_spec (cfg := cfg) ho hsec
  rw [hT] at hT'; cases hT'
  obtain ⟨T', hT', hr, -⟩ := link_symbol hL ho (List.mem_of_getElem? hsym)
  rw [hT] at hT'; cases hT'
  have hlim := limit_le cfg
  have h64 := cfg.stackTop.toNat_lt
  refine ⟨j, obj, p, o, T, ho, ⟨_, hsym⟩, ⟨_, hsec, hT, hpl, ?_, by omega⟩, hr, ?_⟩
  · simp only [Section.size]; omega
  · -- a later `.text` symbol is one of the functions' symbols
    intro q t hpq ht hts
    rw [hsyms, List.append_assoc] at ht
    by_cases hq : q < fsyms.length
    · rw [List.getElem?_append_left hq] at ht
      exact hafter q t hpq ht
    · rw [List.getElem?_append_right (by omega)] at ht
      have hm := List.mem_of_getElem? ht
      rcases List.mem_append.1 hm with hm | hm
      · rw [asmData_sec _ _ t hm] at hts; cases hts
      · rw [asmBss_sec _ _ t hm] at hts; cases hts

/-- The defined address of a function with a text symbol is the address of its object's `.text`
plus the symbol's offset, as a number below `2^64` that leaves room for the function's code. -/
theorem TextSym.addr_toNat {P : Prog A} {objs : List Obj} (hO : ObjectsOf asm P objs) {cfg : Config}
    {j : Nat} {obj : Obj} {f : Fn A} {p o T : Nat} (F : TextSym cfg objs j obj f p o T) {a : UInt64}
    (ha : defAddr (layout cfg objs) objs f.name = some a) :
    a.toNat = T + o ∧ a.toNat + seqSize A f.code < 2 ^ 64 := by
  rw [resolve_defAddr hO.names F.addr] at ha; cases ha
  obtain ⟨s, -, -, -, hfo, hT64⟩ := F.sec
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- A function of objects of a program fits below `2^64`: its defined address plus the size of its
code is below `2^64`, because the linker's image does. -/
theorem link_fn_fits (hl : asm.Laws) {P : Prog A} {objs : List Obj}
    (hO : ObjectsOf asm P objs) {cfg : Config} {img : Image} (hL : link cfg objs = .ok img)
    {f : Fn A} (hf : f ∈ P.funs) {a : UInt64} (ha : defAddr (layout cfg objs) objs f.name = some a) :
    a.toNat + seqSize A f.code < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, F⟩ := textSym_of hl hO hL hf
  exact (F.addr_toNat hO ha).2

/-- The code ranges of two functions of objects of a program with different names do not overlap:
the range `[a, a + size)` of one ends at or before the start of the other's. In one object the
function whose symbol comes first ends before the other's symbol, and in two objects the two
`.text` sections do not overlap. Code of size zero takes an empty range, so neither function needs
code. -/
theorem link_fn_disjoint (hl : asm.Laws) {P : Prog A} {objs : List Obj}
    (hO : ObjectsOf asm P objs) {cfg : Config} {img : Image} (hL : link cfg objs = .ok img)
    {f g : Fn A} (hf : f ∈ P.funs) (hg : g ∈ P.funs) (hne : f.name ≠ g.name) {a b : UInt64}
    (ha : defAddr (layout cfg objs) objs f.name = some a)
    (hb : defAddr (layout cfg objs) objs g.name = some b) :
    a.toNat + seqSize A f.code ≤ b.toNat ∨ b.toNat + seqSize A g.code ≤ a.toNat := by
  obtain ⟨j, obj, p, o, T, F⟩ := textSym_of hl hO hL hf
  obtain ⟨j', obj', p', o', T', G⟩ := textSym_of hl hO hL hg
  rw [(F.addr_toNat hO ha).1, (G.addr_toNat hO hb).1]
  obtain ⟨s, hs, hT, hpl, hfo, -⟩ := F.sec
  obtain ⟨s', hs', hT', hpl', hgo, -⟩ := G.sec
  by_cases hj : j = j'
  · -- one object: the symbol that comes first ends before the other
    subst hj
    obtain rfl : obj' = obj := Option.some.inj (G.isObj.symm.trans F.isObj)
    rw [hT] at hT'; cases hT'
    obtain ⟨x, hx⟩ := F.sym
    obtain ⟨y, hy⟩ := G.sym
    rcases Nat.lt_trichotomy p p' with h | rfl | h
    · have := F.after p' _ h hy rfl; simp only at this; omega
    · rw [hx] at hy; exact absurd (congrArg Symbol.name (Option.some.inj hy)) hne
    · have := G.after p _ h hx rfl; simp only at this; omega
  · -- two objects: their `.text` sections do not overlap
    have hit : (⟨j, textSec, s, obj.relocs⟩ : Item) ≠ ⟨j', textSec, s', obj'.relocs⟩ := by
      intro h; exact hj (congrArg Item.obj h)
    rcases pairwise_either (layout_pairwise cfg objs) hpl hpl' (fun h => hit (congrArg Prod.fst h))
      with h | h <;> simp only at h <;> omega

/-- Two functions of objects of a program, with different names and code that is not empty, sit at
different addresses in the linked image, because their code ranges do not overlap
(`link_fn_disjoint`). -/
theorem link_fn_addr_ne (hl : asm.Laws) {P : Prog A} {objs : List Obj}
    (hO : ObjectsOf asm P objs) {cfg : Config} {img : Image} (hL : link cfg objs = .ok img)
    {f g : Fn A} (hf : f ∈ P.funs) (hg : g ∈ P.funs) (hne : f.name ≠ g.name)
    (hfs : 0 < seqSize A f.code) (hgs : 0 < seqSize A g.code) {a b : UInt64}
    (ha : defAddr (layout cfg objs) objs f.name = some a)
    (hb : defAddr (layout cfg objs) objs g.name = some b) : a ≠ b := by
  rintro rfl
  have := link_fn_disjoint hl hO hL hf hg hne ha hb
  omega

end Millipede.Asm

namespace Millipede.Mod

open Sel (wa)

/-- Renaming the symbols of an x64 function keeps the size of its code. -/
theorem x64_renFn_size (symRen : String → String) (h : Asm.Fn X64.arch) :
    Asm.seqSize X64.arch (renFn X64.SI.ren symRen h).code = Asm.seqSize X64.arch h.code := by
  simp only [renFn, Asm.Fn.code]
  rw [← seqSize_ren x64_renLaws (symRen := symRen) (h.entry ++ h.blocks.flatten)]
  simp [List.map_flatten]

end Millipede.Mod

/-! ## The renaming of a modular link keeps own functions apart -/

namespace Millipede.Lin

end Millipede.Lin

namespace Millipede.Mod

end Millipede.Mod
