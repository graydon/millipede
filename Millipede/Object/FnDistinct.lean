module

public import Millipede.Object.ModuleInit
public import Millipede.Object.LinkProof
public import Millipede.Object.PruneSel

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
`2^64`. `link_fn_addr_ne` follows for functions with code. `Mod.x64_fn_disjoint` and
`Mod.x64_fn_addr_ne` restate the two for the selected x64 program, when the renaming into the
linked program's names keeps the program's own functions apart.

The link of separately compiled modules renames by `globName srcs outs ∘ unrankSym keep N`, and
`Mod.globName_unrank_inj` shows that this renaming keeps the pruned program's function symbols
apart when the modules' exported names are distinct, which the link checks. From it
`Mod.x64_keepOnly_names_nodup` gives the hypothesis of `Mod.x64_fn_addr_ne` at that link, with
`Lin.keepOnly_funs_length` and `Lin.exists_rank_eq` counting the kept functions.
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

/-- The code ranges of two of a selected x64 program's own functions, at different positions below
the Lin program's function count, do not overlap in the image linked from the renamed objects:
the range `[a, a + size)` of one ends at or before the start of the other's, when the renaming
keeps the names of the own functions apart. The renamed functions keep their sizes, so
`Asm.link_fn_disjoint` applies to them. -/
theorem x64_fn_disjoint {P : Lin.Prog} {A : Asm.Prog X64.arch}
    {symRen : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (ha : Asm.ObjectsOf X64.asm (renP X64.SI.ren symRen A) objs) (hk : Link.link cfg objs = .ok img)
    (hnd : ((A.funs.take P.funs.length).map fun f => symRen f.name).Nodup)
    {i j : Nat} (hij : i ≠ j) (hi : i < P.funs.length) (hj : j < P.funs.length)
    {f g : Asm.Fn X64.arch} (hf : A.funs[i]? = some f) (hg : A.funs[j]? = some g) {a b : UInt64}
    (hfa : Link.defAddr (Link.layout cfg objs) objs (symRen f.name) = some a)
    (hgb : Link.defAddr (Link.layout cfg objs) objs (symRen g.name) = some b) :
    a.toNat + Asm.seqSize X64.arch f.code ≤ b.toNat ∨ b.toNat + Asm.seqSize X64.arch g.code ≤ a.toNat := by
  have hmem : ∀ {n} {h : Asm.Fn X64.arch}, A.funs[n]? = some h →
      renFn X64.SI.ren symRen h ∈ (renP X64.SI.ren symRen A).funs := fun hn =>
    List.mem_map_of_mem (List.mem_of_getElem? hn)
  -- the renaming keeps the two names apart
  have hname : symRen f.name ≠ symRen g.name := by
    intro he
    have hti : ((A.funs.take P.funs.length).map fun f => symRen f.name)[i]? = some (symRen f.name) := by
      simp [hi, hf]
    have htj : ((A.funs.take P.funs.length).map fun f => symRen f.name)[j]? = some (symRen g.name) := by
      simp [hj, hg]
    rw [← he] at htj
    have hli := (List.getElem?_eq_some_iff.1 hti).1
    have hlj := (List.getElem?_eq_some_iff.1 htj).1
    rw [List.getElem?_eq_getElem hli] at hti
    rw [List.getElem?_eq_getElem hlj] at htj
    exact hij (hnd.getElem_inj.1 ((Option.some.inj hti).trans (Option.some.inj htj).symm))
  have := Asm.link_fn_disjoint X64.asmLaws ha hk (hmem hf) (hmem hg) hname hfa hgb
  rwa [x64_renFn_size, x64_renFn_size] at this

/-- Two of a selected x64 program's own functions, at different positions below the Lin
program's function count and with code that is not empty, sit at different addresses of the image
linked from the renamed objects, under the symbol assignment of `x64_init`. The hypotheses are
those of `x64_init` and that the renaming keeps the names of the own functions apart, since two
functions renamed to one name could share one object symbol. Their code ranges do not overlap
(`x64_fn_disjoint`). -/
theorem x64_fn_addr_ne {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog X64.arch}
    {symRen : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (_hs : X64.select k c P mb = .ok A) (ha : Asm.ObjectsOf X64.asm (renP X64.SI.ren symRen A) objs)
    (hk : Link.link cfg objs = .ok img) (_hpg : cfg.pageBits = 12)
    (_htop : cfg.stackTop = 0x7ffffffff000) (_hent : symRen (Sel.fnSym P.main) = cfg.entry)
    (_hsz : cfg.stackSize = P.stackBytes (X64.frameModel.words k c))
    (hnd : ((A.funs.take P.funs.length).map fun f => symRen f.name).Nodup)
    {i j : Nat} (hij : i ≠ j) (hi : i < P.funs.length) (hj : j < P.funs.length)
    {f g : Asm.Fn X64.arch} (hf : A.funs[i]? = some f) (hg : A.funs[j]? = some g)
    (hfs : 0 < Asm.seqSize X64.arch f.code) (hgs : 0 < Asm.seqSize X64.arch g.code) {a b : UInt64}
    (hfa : Link.defAddr (Link.layout cfg objs) objs (symRen f.name) = some a)
    (hgb : Link.defAddr (Link.layout cfg objs) objs (symRen g.name) = some b) : a ≠ b := by
  rintro rfl
  have := x64_fn_disjoint ha hk hnd hij hi hj hf hg hfa hgb
  omega

end Millipede.Mod

/-! ## The renaming of a modular link keeps own functions apart -/

namespace Millipede.Lin

/-- Keeping the functions of `fs`, numbered from `i`, keeps as many as `rank` counts between `i`
and the end of `fs`. -/
theorem keepFns_length (keep : Nat → Bool) (renumbering : Nat → Nat) :
    ∀ (i : Nat) (fs : List Fn),
      (keepFns keep renumbering i fs).length = rank keep (i + fs.length) - rank keep i
  | i, [] => by simp [keepFns]
  | i, fn :: fs => by
    have ih := keepFns_length keep renumbering (i + 1) fs
    have hle := rank_le_rank (keep := keep) (show i + 1 ≤ i + 1 + fs.length by omega)
    have hr : rank keep (i + 1) = rank keep i + if keep i then 1 else 0 := rfl
    rw [List.length_cons, show i + (fs.length + 1) = i + 1 + fs.length by omega]
    simp only [keepFns]
    cases hk : keep i <;> simp only [hk, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hr ⊢ <;>
      omega

/-- The pruned program has as many functions as `rank` counts below the program's count. -/
theorem keepOnly_funs_length (P : Prog) (keep : Nat → Bool) :
    (P.keepOnly keep).funs.length = rank keep P.funs.length := by
  simp [Prog.keepOnly, keepFns_length, rank]

/-- Every number below `rank keep N` is the rank of a kept number below `N`. -/
theorem exists_rank_eq {keep : Nat → Bool} :
    ∀ {N i : Nat}, i < rank keep N → ∃ g, g < N ∧ keep g = true ∧ rank keep g = i
  | 0, _, h => by simp [rank] at h
  | N + 1, i, h => by
    by_cases hi : i < rank keep N
    · obtain ⟨g, hg, hk, hr⟩ := exists_rank_eq hi
      exact ⟨g, by omega, hk, hr⟩
    · simp only [rank] at h
      cases hk : keep N
      · simp [hk] at h; omega
      · simp [hk] at h; exact ⟨N, by omega, hk, by omega⟩

end Millipede.Lin

namespace Millipede.Mod

/-- The renaming into the names of a modular link, `globName srcs outs ∘ unrankSym keep N`, sends
the symbols of two different functions of the pruned program to different names, when the
modules' exported names are distinct and cover the `N` functions. The two functions are kept
functions `g` and `g'` of the whole program, whose symbols the renaming sends to the names of
exports `g` and `g'`. -/
theorem globName_unrank_inj {srcs : List Src} {outs : List Out} {keep : Nat → Bool} {N : Nat}
    (hnd : ((outs.flatMap (·.exports)).map (·.name)).Nodup)
    (hN : N ≤ (outs.flatMap (·.exports)).length) {i j : Nat}
    (hi : i < Lin.rank keep N) (hj : j < Lin.rank keep N)
    (h : globName srcs outs (unrankSym keep N (Sel.fnSym i)) =
      globName srcs outs (unrankSym keep N (Sel.fnSym j))) : i = j := by
  obtain ⟨g, hg, hkg, rfl⟩ := Lin.exists_rank_eq hi
  obtain ⟨g', hg', hkg', rfl⟩ := Lin.exists_rank_eq hj
  rw [unrankSym_fn hkg hg, unrankSym_fn hkg' hg',
    globName_fnSym (List.getElem?_eq_getElem (by omega)),
    globName_fnSym (List.getElem?_eq_getElem (by omega))] at h
  have := List.nodup_iff_eq_of_getElem_eq.1 hnd g g' (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
    (by simpa using h)
  rw [this]

/-- The own functions of the x64 selection of a pruned program have distinct names after the
renaming into the names of a modular link, which is the hypothesis of `x64_fn_addr_ne` at that
link. The selection names own function `i` by `Sel.fnSym i`, and `globName_unrank_inj` keeps
those symbols apart. -/
theorem x64_keepOnly_names_nodup {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {keep : Nat → Bool}
    {A : Asm.Prog X64.arch} {srcs : List Src} {outs : List Out}
    (hs : X64.select k c (P.keepOnly keep) mb = .ok A)
    (hnd : ((outs.flatMap (·.exports)).map (·.name)).Nodup)
    (hN : P.funs.length ≤ (outs.flatMap (·.exports)).length) :
    ((A.funs.take (P.keepOnly keep).funs.length).map fun f =>
      (globName srcs outs ∘ unrankSym keep P.funs.length) f.name).Nodup := by
  obtain ⟨-, -, hlen, hfk, -⟩ := Sel.select_spec (X64.select_ok hs)
  -- own function `i` is named `Sel.fnSym i`
  have hname : ∀ i (hi : i < (P.keepOnly keep).funs.length), ∃ f, A.funs[i]? = some f ∧
      f.name = Sel.fnSym i := fun i hi => by
    obtain ⟨f, hf, hsf⟩ := hfk i _ (List.getElem?_eq_getElem hi)
    exact ⟨f, hf, hsf.name⟩
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj he
  simp only [List.length_map, List.length_take] at hi hj
  obtain ⟨f, hf, hfn⟩ := hname i (by omega)
  obtain ⟨g, hg, hgn⟩ := hname j (by omega)
  simp only [List.getElem_map, List.getElem_take, Function.comp_apply,
    (List.getElem?_eq_some_iff.1 hf).2, (List.getElem?_eq_some_iff.1 hg).2, hfn, hgn] at he
  rw [Lin.keepOnly_funs_length] at hi hj
  exact globName_unrank_inj hnd hN (by omega) (by omega) he

end Millipede.Mod
