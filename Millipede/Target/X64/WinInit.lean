module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.SelectCall
public import Millipede.Object.Pe.Laws
public import Millipede.Object.LoadExt

@[expose] public section

/-!
# x64 Windows: the loader's start

The loader model of Windows maps the headers below the program's segments, the import section on
the page after them and the page of model code below the image. None of these pages is one that
the program's segments or its stack use, so the memory the loader gives agrees with the memory of
the linked image alone on every address that the image maps, and every start fact that the image
alone satisfies carries over. The routine finds the import section on the page after
`mp_win_end`, because the linker puts the zero regions of the program's only object last in the
image and the PE writer puts the import section on the page after the image. The start sequence
at the entry jumps to `main`.
-/

namespace Millipede.X64

/-- The start state on a platform `pl`: `Init`, the memory invariant of `pl` and the bytes that
its system calls write besides their own below every stack word, outside the data region and
writable. -/
def InitP (pl : Plat) (k c : Nat) (P : Lin.Prog) (A : Asm.Prog arch) (σ : String → Option UInt64)
    (lo N : Nat) (m : State) : Prop :=
  Init k c P A σ lo N m ∧ pl.sys σ m.mem ∧ ∀ i y, pl.scr σ lo (Sel.wa lo i) y → y.toNat < lo + 8 * i ∧
    (∀ D, σ Sel.memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
    m.mem.writable y = true

/-- A selection on platform `pl` is the shared driver's selection with the selector on `pl`. -/
theorem select_okP {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {pl : Plat}
    (h : select k c P mb pl = .ok A) :
    Sel.select (selector k c mb (RegAlloc.Live.of P) pl (Sel.fnSym P.main) P) P = .ok A := by
  unfold select at h; split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · exact h
      · cases h

namespace Win

open Load

/-- The model's `kernel32.dll` has the four imported functions, at the addresses of the model
functions in order. -/
theorem resolve_k32 :
    Image.resolveAll k32Resolve Pe.Config.win64.dll Pe.Config.win64.funcs =
      some [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3] := by decide

/-- The image that the loader model maps for the file that the PE writer makes of `img`, without
the page of model code: the headers, the program's segments and the import section. -/
abbrev winW (img : Image) : Image :=
  (Pe.expected Pe.Config.win64 img).withImports [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3]

/-- The image that the loader model maps for the file that the PE writer makes of `img`, started
at `e`. -/
abbrev loadImg (img : Image) (e : UInt64) : Image := (winW img).withSystem [k32Page] e

/-- Masking with `0xFFFFFFFFFFFFF000` rounds down to 4 KiB. -/
theorem and_pageMask (x : UInt64) : (x &&& 0xFFFFFFFFFFFFF000).toNat = x.toNat / 4096 * 4096 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFFFFFFF000 : UInt64).toNat = (2 ^ 52 - 1) <<< 12 from rfl]
  have hx := x.toNat_lt
  generalize x.toNat = n at hx ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show n / 4096 * 4096 = (n >>> 12) <<< 12 by
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h : 12 ≤ i <;> simp [h]
  intro hb
  refine Nat.lt_of_not_le fun hc => ?_
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))] at hb
  cases hb

/-- `idataAt` rounds `D + endSize` up to 4 KiB. -/
theorem idataAt_eq {D : Nat} (h : D + 4111 < 2 ^ 64) :
    idataAt (UInt64.ofNat D) = UInt64.ofNat (Link.alignUp (D + endSize) 4096) := by
  apply UInt64.toNat_inj.mp
  have hD : (UInt64.ofNat D).toNat = D := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have e1 : (UInt64.ofNat D + UInt64.ofNat (endSize + 4095)).toNat = D + 4111 := by
    rw [UInt64.toNat_add, hD, show (UInt64.ofNat (endSize + 4095)).toNat = 4111 from rfl]
    exact Nat.mod_eq_of_lt h
  rw [idataAt, and_pageMask, e1, Link.alignUp_of_pos (by decide), Millipede.alignUp,
    show endSize = 16 from rfl, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]

/-- The start sequence at an image's entry, as `startFn ms` placed there, jumps to the address of
`ms`. -/
theorem startAt_eq {img : Image} {σ : String → Option UInt64} {m : Memory}
    (hm : ∀ a, m.bytes a = img.byteAt a) {ms : String} {bs : List UInt8} {t : UInt64}
    (hb : (startFn ms).bytes σ img.entry = some bs) (hc : m.CodeAt img.entry bs)
    (ht : σ ms = some t) : startAt img = some t := by
  obtain ⟨ins, hr, he⟩ := Option.bind_eq_some_iff.mp hb
  have hcode : (startFn ms).code = ops startIs ++ [.jmp (.sym ms)] := by
    simp [Asm.Fn.code, startFn]
  rw [Asm.Fn.resolve, hcode] at hr
  obtain ⟨is', rfl, hr'⟩ := resolveAt_ops_append _ _ _ _ hr
  obtain ⟨i, is'', hi, hnil, rfl⟩ := Asm.resolveAt_cons_inv hr'
  cases hnil
  obtain ⟨r, hrel, rfl⟩ : ∃ r, rel32 t (img.entry + UInt64.ofNat (startIs.flatMap encode).length + 5) = some r ∧
      i = .jmp r := by
    simp only [arch, SI.resolve, Asm.Fn.refAddr, ht] at hi
    obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨r, h1, h2.symm⟩
  rw [encodeAll_eq] at he
  cases he
  have hsb : startIs.flatMap encode = startBytes := rfl
  have hlen : ((startIs ++ [Instr.jmp r]).flatMap encode).length = startBytes.length + 5 := by
    rw [List.flatMap_append, List.length_append, hsb]; rfl
  have hlist : (List.range (startBytes.length + 5)).map
      (fun i => img.byteAt (img.entry + UInt64.ofNat i)) = (startIs ++ [Instr.jmp r]).flatMap encode := by
    apply List.ext_getElem (by rw [List.length_map, List.length_range, hlen])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, ← hm]
    exact codeAt_get _ _ hc k h2
  have hspec := rel32_spec hrel
  unfold startAt
  simp only [hlist, List.flatMap_append, hsb, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encode, List.take_left' rfl, true_and]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  have hd : (startBytes ++ 233 :: le32 r).drop (startBytes.length + 1) = le32 r := by simp
  rw [hd, ← List.append_nil (le32 r), get32_le32]
  simp only [List.getElem?_cons_zero, ite_true, Option.map_some]
  rw [← hspec, hsb, UInt64.ofNat_add]
  simp only [UInt64.add_assoc]
  rfl

/-! ## The image that the PE writer accepts -/

/-- The address of the import section that the PE writer adds to `img`. -/
abbrev idataVa (img : Image) : Nat := Pe.baseOf img + Pe.idataRva img

/-- The length of the import section that the PE writer adds to `img`. -/
abbrev idataLen (img : Image) : Nat := (Pe.idata Pe.Config.win64 (Pe.idataRva img)).length

/-- What the PE writer checks of an image that the loader's segments rely on: the segments are
filled and not writable and executable, they lie from the page after the headers to the import
section, which is on the page after the last of them, and the stack lies above the import
section. -/
structure WinImg (img : Image) : Prop where
  le : ∀ sg ∈ img.segments, sg.bytes.length ≤ sg.memSize
  wx : ∀ sg ∈ img.segments, ¬ (sg.perm.w = true ∧ sg.perm.x = true)
  base : Pe.baseOf img % Pe.SA = 0
  lo : ∀ sg ∈ img.segments, Pe.baseOf img + Pe.SA ≤ sg.vaddr.toNat
  hi : ∀ sg ∈ img.segments, sg.vaddr.toNat + sg.memSize ≤ idataVa img
  idGe : Pe.baseOf img + Pe.SA ≤ idataVa img
  ida : idataVa img = Pe.nextAddr (Pe.baseOf img + Pe.SA) img.segments
  idMod : idataVa img % Pe.SA = 0
  stk : idataVa img + alignUp (idataLen img) Pe.SA ≤
    (windows.stackTop.toNat / Pe.SA - img.stackPages 12) * Pe.SA
  hdr : Pe.headerSize img ≤ Pe.SA

theorem winImg {img : Image} {bs : List UInt8} (hw : fmt.write img = .ok bs) : WinImg img := by
  obtain ⟨hok, hfo, -⟩ := Pe.write_inv hw
  simp only [Pe.fileOk, Bool.and_eq_true, decide_eq_true_eq] at hfo
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbelow, hhl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfo
  simp only [Pe.imgOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hv⟩, -⟩, hal⟩, -⟩, hcont⟩, -⟩, -⟩ := hok
  have hle := Elf.validAt_bytes_le hv
  simp only [List.all_eq_true, decide_eq_true_eq] at hle
  have hnext := Pe.nextAddr_ge _ _ hcont
  have hida : idataVa img = Pe.nextAddr (Pe.baseOf img + Pe.SA) img.segments := by
    simp only [idataVa, Pe.idataRva]; omega
  simp only [Elf.validAt, Bool.and_eq_true, List.all_eq_true] at hv
  refine ⟨hle, fun sg hs => ?_, by simp only [Pe.SA]; omega, Pe.contig_ge _ _ hcont,
    fun sg hs => hida ▸ Pe.contig_end _ _ hcont sg hs, hida ▸ hnext, hida,
    hida ▸ Pe.nextAddr_mod _ _ (by simp only [Pe.SA] at *; omega), ?_, Pe.alignUp_FA_le hhl⟩
  · have := hv.1.2 sg hs
    simp only [Image.segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact fun ⟨h1, h2⟩ => by simp [h1, h2] at this
  · have e : (Pe.hdrOf Pe.Config.win64 img).sizeOfImage = Pe.idataRva img + alignUp (idataLen img) Pe.SA :=
      rfl
    rw [e] at hbelow
    unfold Pe.stackBottom at hbelow
    simp only [idataVa]
    omega

/-! ## The loader's memory -/

theorem padded_length : ∀ fs : List (List UInt8), fs.all (·.length ≤ 512) = true →
    ((fs.map fun f => f ++ List.replicate (512 - f.length) 0).flatten).length = 512 * fs.length
  | [], _ => rfl
  | f :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_replicate,
      padded_length fs h.2, List.length_cons]
    omega

theorem k32Page_length : k32Page.bytes.length = 2048 := padded_length k32Fns k32Fns_fit

namespace WinImg

variable {img : Image} (hI : WinImg img)
include hI

theorem stk_lt : idataVa img + alignUp (idataLen img) Pe.SA < 2 ^ 64 := by
  have h1 := hI.stk
  have h2 : windows.stackTop.toNat < 2 ^ 47 := by decide
  have h3 : (windows.stackTop.toNat / Pe.SA - img.stackPages 12) * Pe.SA ≤ windows.stackTop.toNat :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
  omega

omit hI in
theorem len_le : idataLen img ≤ alignUp (idataLen img) Pe.SA := Millipede.le_alignUp _ _ (by decide)

theorem hdr_vaddr : (Pe.expected Pe.Config.win64 img).headers.vaddr.toNat = Pe.baseOf img := by
  have := hI.stk_lt; have := hI.idGe
  exact UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

theorem id_vaddr : (Pe.expected Pe.Config.win64 img).idata.vaddr.toNat = idataVa img := by
  have := hI.stk_lt
  exact UInt64.toNat_ofNat_of_lt' (by simp only [idataVa, UInt64.size] at *; omega)

theorem stack_le : idataVa img + alignUp (idataLen img) Pe.SA ≤
    (windows.stackTop.toNat / 2 ^ 12 - img.stackPages 12) * 2 ^ 12 := hI.stk

/-- The headers and the import section touch no page that the program's image maps. -/
theorem ext_W : Ext ((Pe.padImg img).mem 12 windows.stackTop) ((winW img).mem 12 windows.stackTop) := by
  have hlen := len_le (img := img)
  have hstk := hI.stack_le
  have hge := hI.idGe
  have hSA : Pe.SA = 4096 := rfl
  have hpad : ∀ s ∈ (Pe.padImg img).segments, ∃ s' ∈ img.segments,
      s.vaddr = s'.vaddr ∧ s.memSize = s'.memSize := by
    simp only [Pe.padImg, List.mem_map]
    rintro _ ⟨s', hs', rfl⟩
    exact ⟨s', hs', rfl, rfl⟩
  refine ext_around (l := [(Pe.expected Pe.Config.win64 img).headers]) rfl rfl ?_
  intro sg hsg
  rcases List.mem_append.1 hsg with hsg | hsg <;> rw [List.mem_singleton] at hsg <;> subst hsg
  · have hv := hI.hdr_vaddr
    have hm : (Pe.expected Pe.Config.win64 img).headers.memSize = Pe.headerSize img := rfl
    have := hI.hdr
    have := hI.base
    refine pagePerm_none_of_gap (X := Pe.baseOf img) (Y := Pe.baseOf img + Pe.SA) hI.base
      (by rw [hSA] at *; omega) (Nat.le_of_eq hv.symm) (by rw [hv, hm]; omega)
      (fun s hs => ?_) (Nat.le_trans (by omega) hstk)
    obtain ⟨s', hs', e1, -⟩ := hpad s hs
    rw [e1]; exact Or.inr (hI.lo s' hs')
  · have hv := hI.id_vaddr
    have hm : (Pe.expected Pe.Config.win64 img).idata.memSize = idataLen img := rfl
    have := hI.idMod
    have := Millipede.alignUp_mod (idataLen img) Pe.SA
    refine pagePerm_none_of_gap (X := idataVa img) (Y := idataVa img + alignUp (idataLen img) Pe.SA)
      hI.idMod (by rw [hSA] at *; omega) (Nat.le_of_eq hv.symm) (by
        show (Pe.expected Pe.Config.win64 img).idata.vaddr.toNat +
          (Pe.expected Pe.Config.win64 img).idata.memSize ≤ _
        rw [hv, hm]; omega) (fun s hs => ?_) hstk
    obtain ⟨s', hs', e1, e2⟩ := hpad s hs
    rw [e1, e2]; exact Or.inl (hI.hi s' hs')

variable (hge : ∀ sg ∈ img.segments, imageBase + 4096 ≤ sg.vaddr.toNat) (hne : img.segments ≠ [])
include hge hne

omit hI in
/-- The headers lie at or above the image base of the linker. -/
theorem base_ge : 0x140000000 ≤ Pe.baseOf img := by
  obtain ⟨s0, rest, hs⟩ := List.exists_cons_of_ne_nil hne
  have h0 := hge s0 (by rw [hs]; exact List.mem_cons_self)
  rw [show imageBase = 0x140000000 from rfl] at h0
  have e : Pe.baseOf img = s0.vaddr.toNat - Pe.SA := by unfold Pe.baseOf; rw [hs]; rfl
  rw [e, show Pe.SA = 4096 from rfl]
  omega

/-- Every segment of the loader's image but the model code lies above the page of model code. -/
theorem W_lo : ∀ s ∈ (winW img).segments, 2 ^ 32 + 4096 ≤ s.vaddr.toNat := by
  have hb := base_ge hge hne
  have hb' : imageBase = 0x140000000 := rfl
  have hge' := hI.idGe
  have hSA : Pe.SA = 4096 := rfl
  intro s hs
  rw [Pe.withImports_segments] at hs
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_cons.1 hs with rfl | hs
    · rw [hI.hdr_vaddr]; omega
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      have := hge s' hs'; exact Nat.le_trans (by omega) this
  · rw [List.mem_singleton] at hs
    rw [hs]
    show 2 ^ 32 + 4096 ≤ (Pe.expected Pe.Config.win64 img).idata.vaddr.toNat
    rw [hI.id_vaddr]; omega

/-- The page of model code touches no page that the rest of the loader's image maps. -/
theorem ext_k32 (e : UInt64) :
    Ext ((winW img).mem 12 windows.stackTop) ((loadImg img e).mem 12 windows.stackTop) := by
  have hstk := hI.stack_le
  have hge' := hI.idGe
  have hSA : Pe.SA = 4096 := rfl
  have hb := base_ge hge hne
  rw [hSA] at hge'
  refine ext_withSystem fun sg hsg => ?_
  rw [List.mem_singleton] at hsg
  subst hsg
  exact pagePerm_none_of_gap (X := 2 ^ 32) (Y := 2 ^ 32 + 4096) (by decide) (by decide) (by decide)
    (by decide) (fun s hs => Or.inr (hI.W_lo hge hne s hs)) (Nat.le_trans (by omega) hstk)

/-- The loader's memory holds the page of model code at `k32Base`. -/
theorem at_k32 (e : UInt64) {i : Nat} (hi : i < 4096) :
    ((loadImg img e).mem 12 windows.stackTop).permAt (k32Base + UInt64.ofNat i) = Perm.rx ∧
      ((loadImg img e).mem 12 windows.stackTop).bytes (k32Base + UInt64.ofNat i) =
        k32Page.bytes.getD i 0 := by
  refine seg_at (sg := k32Page) (r := []) rfl (fun s hs p hc => covers_false (Or.inr ?_)) (by decide) hi
  have hb := covers_bounds hc
  rw [show k32Page.vaddr.toNat = 2 ^ 32 from rfl, show k32Page.memSize = 4096 from rfl] at hb
  have := hI.W_lo hge hne s hs
  omega

set_option maxRecDepth 100000 in
/-- The loader's memory holds what the routine relies on, when the import section is where the
routine computes it. -/
theorem sys {bs : List UInt8} (hw : fmt.write img = .ok bs) (e : UInt64) {σ : String → Option UInt64}
    (hD : ∀ D, σ endSym = some D → idataAt D = UInt64.ofNat (idataVa img)) :
    Sys σ ((loadImg img e).mem 12 windows.stackTop) := by
  have hL := k32Page_length
  refine ⟨⟨Link.codeAt_of _ _ _ fun k hk => ?_, fun i hi => ?_⟩, fun D hD' => ⟨?_, fun i hi => ?_⟩⟩
  · have hk' : k < 4096 := by rw [hL] at hk; exact Nat.lt_trans hk (by decide)
    obtain ⟨h1, h2⟩ := hI.at_k32 hge hne e (i := k) hk'
    refine ⟨by simp only [Memory.executable, h1]; rfl, ?_⟩
    rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  · obtain ⟨h1, h2⟩ := hI.at_k32 hge hne e (i := i) (by omega)
    exact ⟨by simp only [Memory.readable, h1]; rfl, by simp only [Memory.writable, h1]; rfl, h2⟩
  · have h1 := hI.stack_le
    have h2 : windows.stackTop.toNat < 2 ^ 47 := by decide
    have h3 : (windows.stackTop.toNat / 2 ^ 12 - img.stackPages 12) * 2 ^ 12 ≤ windows.stackTop.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
    have h4 := len_le (img := img)
    have h5 : 112 ≤ idataLen img := by
      have : 92 ≤ 8 * ((Pe.importOffsets Pe.Config.win64).length + 1) +
          (8 * ((Pe.importOffsets Pe.Config.win64).length + 1) +
            ((Pe.dllEntry Pe.Config.win64.dll).length + (Pe.nameTable Pe.Config.win64.funcs).length)) := by
        decide
      simp [idataLen, Pe.idata, Pe.DESC_LEN]; omega
    rw [hD D hD', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.add_assoc, show iatOff + iatBytes.length = 112 from rfl]
    omega
  · have hl : iatBytes.length = 32 := by
      simp only [iatBytes, List.flatMap_cons, List.flatMap_nil, List.length_append, natBytes_length,
        List.length_nil]
    have hlt := hI.stk_lt
    rw [hD D hD']
    obtain ⟨hb, hp⟩ := Pe.iatSlots Pe.Config.win64 windows img bs k32Resolve _ _ hw resolve_k32
      (Pe.loadWith_write hw resolve_k32) (i / 8) (show i / 8 < 4 by omega) (i % 8) (Nat.mod_lt _ (by decide))
    have ha : UInt64.ofNat (idataVa img) + UInt64.ofNat iatOff + UInt64.ofNat i =
        UInt64.ofNat (Pe.baseOf img + Pe.idataRva img + Pe.iatOff Pe.Config.win64.funcs.length +
          8 * (i / 8) + i % 8) := by
      have h80 : iatOff = 80 := rfl
      have h80' : Pe.iatOff Pe.Config.win64.funcs.length = 80 := rfl
      rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, h80, h80']
      exact congrArg UInt64.ofNat (by unfold idataVa; omega)
    rw [ha]
    have hp' : ((winW img).mem 12 windows.stackTop).permAt _ = Perm.r_ := hp
    obtain ⟨hx1, hx2⟩ := hI.ext_k32 hge hne e _ (Or.inl (by rw [hp']; rfl))
    refine ⟨by show (Memory.permAt _ _).r = true; rw [hx1, hp']; rfl,
      by show (Memory.permAt _ _).w = false; rw [hx1, hp']; rfl, hx2.trans (hb.trans ?_)⟩
    have hs := Image.flatMap_slot [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3] (i / 8) (i % 8)
      (show i / 8 < 4 by omega) (Nat.mod_lt _ (by decide))
    rw [show 8 * (i / 8) + i % 8 = i by omega] at hs
    rw [List.getD_eq_getElem?_getD, iatBytes, hs, List.getElem!_eq_getElem?_getD]
    rfl

end WinImg

/-! ## The start of the simulation -/

/-- The loader's state of an image that the PE writer accepts, linked with a stack of at least the
program's bound from the object of a program selected on the Windows platform with the start
function as entry, is a start of the simulation: the start sequence at the entry jumps to `main`,
and the state after it satisfies `InitP` at the linker's symbol map, the stack region below the
stack top and its number of words `N`, where `8 * N` covers the stack size `S`. -/
theorem init_win {k c S : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {obj : Obj}
    {img : Image} {bs : List UInt8} (hs : select k c P mb (plat {}) = .ok A)
    (ho : Asm.assemble asm (startMain A) = .ok obj) (hl : Link.link (linkConfig S) [obj] = .ok img)
    (hS : P.stackBytes (X64.φ.words k c) ≤ S) (hw : fmt.write img = .ok bs) :
    ∃ e, startAt (Pe.padImg img) = some e ∧ ∃ σ lo N,
      InitP (plat {}) k c P A σ lo N ((loadImg img e).init windows) ∧ S ≤ 8 * N := by
  have hsel := select_okP hs
  obtain ⟨-, hml, -, hfk, hex⟩ := Sel.select_spec hsel
  have hbss : (startMain A).bss = [(Sel.memSym, P.mem), (endSym, endSize)] := Sel.select_bss hsel
  have hO := Asm.objectsOf_assemble ho
  have st := Sel.link_start asmLaws hO hl windows rfl rfl (by show 3 ≤ 12; decide)
    (by show windows.stackTop.toNat ≤ 2 ^ 47; decide)
  have hI := winImg hw
  obtain ⟨o, hs1, hs2, hsz⟩ : ∃ o,
      (⟨Sel.memSym, Asm.bssSec, 0, (startMain A).entryName.contains Sel.memSym⟩ : Symbol) ∈
        (Asm.asmBss (startMain A).entryName 0 (startMain A).bss).2 ∧
      (⟨endSym, Asm.bssSec, o, (startMain A).entryName.contains endSym⟩ : Symbol) ∈
        (Asm.asmBss (startMain A).entryName 0 (startMain A).bss).2 ∧
      (Asm.asmBss (startMain A).entryName 0 (startMain A).bss).1 = o + endSize := by
    rw [hbss]
    refine ⟨(P.mem + 15) / 16 * 16, ?_, ?_, ?_⟩ <;> simp [Asm.asmBss]
  obtain ⟨B, -, hlim, hat, l, s, hseg, hend⟩ := Load.link_bss ho hl (by rw [hsz]; exact Nat.lt_add_left _ (by decide))
  simp only [hsz, show (linkConfig S).fullPages = false from rfl, Bool.false_eq_true, ite_false] at hend
  have hge : ∀ sg ∈ img.segments, imageBase + 4096 ≤ sg.vaddr.toNat := Load.link_seg_ge hl
  have hne : img.segments ≠ [] := by rw [hseg]; simp
  have hlt := Link.limit_le (linkConfig S)
  have htop : (linkConfig S).stackTop.toNat < 2 ^ 47 := show windows.stackTop.toNat < 2 ^ 47 by decide
  have hida : idataVa img = Link.alignUp (B + o + endSize) 4096 := by
    rw [hI.ida, hseg, Pe.nextAddr_snoc, hend, Nat.add_assoc]; rfl
  obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
  obtain ⟨t, -, ht, -, -⟩ := st.loaded.1 f (List.mem_of_getElem? hf)
  have hstart : startFn (Sel.fnSym P.main) ∈ A.funs := hex _ List.mem_cons_self
  obtain ⟨a, bs', ha, hb, hc⟩ := st.loaded.1 _ hstart
  rw [st.entry _ hstart rfl] at ha; cases ha
  refine ⟨t, startAt_eq (fun x => ?_) hb hc (by rw [← hsf.name]; exact ht),
    Link.defAddr (Link.layout (linkConfig S) [obj]) [obj], Link.limit (linkConfig S),
    Sel.stackWords (linkConfig S), ?_⟩
  · have := Image.segByte_map_pads (f := Pe.filed) [] img.segments
      (fun sg h => Pe.filed_pads sg (hI.le sg h)) x
    simp only [List.append_nil] at this
    exact this.symm
  have hE : Ext (img.init windows).mem ((loadImg img t).init windows).mem := by
    have := hI.ext_W.trans (hI.ext_k32 hge hne t)
    rwa [show (Pe.padImg img).mem 12 windows.stackTop = img.mem 12 windows.stackTop from
      congrArg MState.mem (Pe.init_padImg windows img hI.le)] at this
  refine ⟨⟨⟨rfl, Load.wxorx_of fun sg hsg => ?_, hE.loaded st.loaded, hE.region st.region,
    ⟨f, hf, ht⟩, by rw [st.top]; rfl, fun fn' hfn' x hx => ?_, ?_, hE.bssAt st.bss, st.below,
    fun r hr => ?_⟩, hI.sys hge hne hw t fun D hD => ?_, fun _ _ h => h.elim⟩, ?_⟩
  · rcases List.mem_append.1 hsg with hsg | hsg
    · rw [Pe.withImports_segments] at hsg
      rcases List.mem_append.1 hsg with hsg | hsg
      · rcases List.mem_cons.1 hsg with rfl | hsg
        · show ¬ (Perm.r_.w = true ∧ Perm.r_.x = true); decide
        · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hsg
          exact hI.wx s' hs'
      · rw [List.mem_singleton] at hsg; rw [hsg]
        show ¬ (Perm.r_.w = true ∧ Perm.r_.x = true); decide
    · rw [List.mem_singleton] at hsg; rw [hsg]
      show ¬ (Perm.rx.w = true ∧ Perm.rx.x = true); decide
  · have h1 := Lin.frameBytes_le (X64.φ.words k c) P P.main
    rw [X64.frameBytes_eq hfn'] at h1
    have h2 : P.stackBytes (X64.φ.words k c) = (Lin.needs (X64.φ.words k c) P.funs).getD P.main 0 :=
      rfl
    have := st.size
    have h3 : (linkConfig S).stackSize = S + k32Stack := rfl
    rw [X64.load_wa (hE.region st.region) (by omega), hE.word st.region (by omega),
      st.zero _ (by omega)]
  · have := st.size
    have h3 : (linkConfig S).stackSize = S + k32Stack := rfl
    omega
  · show (if r = .rsp then _ else 0) = 0
    exact ite_eq_right_iff.2 fun h => absurd h hr
  · rw [hat _ _ _ hs2] at hD; cases hD
    rw [idataAt_eq (by omega), hida]
  · have := st.size
    have h3 : (linkConfig S).stackSize = S + k32Stack := rfl
    omega

/-- A frame model that charges every frame at least `K` bytes more raises the stack bound of a
program with a `main` by at least `K`. -/
theorem stackBytes_add {φ φ' : FrameModel} {K : Nat} (h : ∀ F, φ.frame F + K ≤ φ'.frame F)
    {P : Lin.Prog} {fn : Lin.Fn} (hm : P.funs[P.main]? = some fn) :
    P.stackBytes φ + K ≤ P.stackBytes φ' := by
  have hmono := Sel.needsFrom_mono (φ₁ := φ) (φ₂ := φ') (fun F => by have := h F; omega) P.funs
    [] [] rfl (fun _ => Nat.le_refl _)
  have h3 := Sel.callMax_mono (acc₁ := (Lin.needs φ P.funs).take P.main)
    (acc₂ := (Lin.needs φ' P.funs).take P.main) (fun i => by
      have := hmono i
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take] at this ⊢
      split <;> simp_all [Lin.needs]) fn.code
  simp only [Lin.Prog.stackBytes, List.getD_eq_getElem?_getD, Lin.needs_get φ P.funs P.main fn hm,
    Lin.needs_get φ' P.funs P.main fn hm, Option.getD_some, Lin.fnNeed]
  have := h fn.frame
  omega

/-- On Windows every frame has the routine's `sysStack` bytes more than in x64's frame words. -/
theorem stackBytes_win {k c : Nat} {P : Lin.Prog} {fn : Lin.Fn} (hm : P.funs[P.main]? = some fn) :
    P.stackBytes (X64.φ.words k c) + sysStack ≤ P.stackBytes (φ.words k c) :=
  stackBytes_add (fun _ => Nat.le_refl _) hm

end Win

end Millipede.X64
