module

public import Millipede.Target.A64.MacLib
public import Millipede.RegAlloc.A64RegSound
public import Millipede.Object.MachO.Laws
public import Millipede.Object.ModuleInit
public import Millipede.Object.LoadExt

@[expose] public section

/-!
# arm64 macOS through libSystem: the loader's start

The loader model of macOS maps the linked image, then the GOT after the image's last segment, the
page of model code and the page of `errno` below the image. None of these pages is one that the
image or its stack uses, so the memory the loader gives agrees with the memory of the image alone
on every mapped address of the latter, and every start fact that the image alone satisfies carries
over. The GOT's address is `gotAt` of the address of `mp_mac_end`, because the linker puts the
regions of the program's only object last in the image, and the start sequence at the entry
branches to `main`.
-/

namespace Millipede.A64.MacLib

open Load


/-! ## The start sequence -/

theorem foldr_natOfBytes : ∀ bs : List UInt8,
    bs.foldr (fun b acc => acc * 256 + b.toNat) 0 = natOfBytes bs
  | [] => rfl
  | b :: bs => by simp only [List.foldr_cons, foldr_natOfBytes bs, natOfBytes]; omega

/-- The word of `b imm`. -/
theorem b_word (imm : BitVec 26) : natOfBytes (bytes (.b false imm)) = 5 * 2 ^ 26 + imm.toNat := by
  have h0 : (encode (.b false 0)).toNat = 5 * 2 ^ 26 := by decide
  have hl := (encode (.b false imm)).isLt
  rw [bytes, natOfBytes_natBytes, Nat.mod_eq_of_lt (by simpa using hl), enc_b, h0]

/-- The offset that `Mac.startAt` computes from the field of `b imm` is the branch's offset. -/
theorem b_off (imm : BitVec 26) :
    UInt64.ofNat (if imm.toNat < 2 ^ 25 then 4 * imm.toNat else 4 * imm.toNat + (2 ^ 64 - 2 ^ 28)) =
      sext imm <<< 2 := by
  apply UInt64.toNat_inj.mp
  have hl := imm.isLt
  have hm := BitVec.msb_eq_decide imm
  simp only [sext, UInt64.toNat_shiftLeft, UInt64.toNat_ofBitVec, BitVec.toNat_signExtend,
    BitVec.toNat_setWidth, hm, UInt64.toNat_ofNat']
  split <;> rename_i h
  · simp [show ¬ 2 ^ 25 ≤ imm.toNat by omega, Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega),
      Nat.shiftLeft_eq]; omega
  · simp [show 2 ^ 25 ≤ imm.toNat by omega, Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega),
      Nat.shiftLeft_eq]; omega

theorem encodeAll_eq : ∀ {is : List Instr} {bs : List UInt8}, Asm.encodeAll isa is = some bs →
    bs = is.flatMap bytes
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    obtain ⟨e, es, he, hes, rfl⟩ := Asm.encodeAll_cons_inv h
    obtain ⟨-, rfl⟩ := isa_encode he
    rw [encodeAll_eq hes, List.flatMap_cons]

/-- The start sequence at an image's entry, as `Mac.startFn ms` placed there, branches to the
address of `ms`. -/
theorem startAt_eq {img : Image} {symTab : String → Option UInt64} {m : Memory}
    (hm : ∀ a, m.bytes a = img.byteAt a) {ms : String} {bs : List UInt8} {t : UInt64}
    (hb : (Mac.startFn ms).bytes symTab img.entry = some bs) (hc : m.CodeAt img.entry bs)
    (ht : symTab ms = some t) : Mac.startAt img = some t := by
  obtain ⟨ins, hr, he⟩ := Option.bind_eq_some_iff.mp hb
  have hcode : (Mac.startFn ms).code = ops Mac.startIs ++ [.fix .branch26 (.b false 0) (.sym ms)] := by
    simp [Asm.Fn.code, Mac.startFn]
  rw [Asm.Fn.resolve, hcode] at hr
  obtain ⟨is', rfl, hr'⟩ := resolveAt_ops_append hr
  obtain ⟨i, rfl, hi⟩ := resolveAt_single hr'
  obtain ⟨t', imm, ht', rfl, hoff⟩ := resolve_b hi
  have htt : t' = t := by
    have : symTab ms = some t' := ht'
    rw [ht] at this; exact (Option.some.inj this).symm
  subst htt
  have hbs := encodeAll_eq he
  rw [List.flatMap_append] at hbs
  have hsl : Mac.startIs.length = 32 := by simp [Mac.startIs]
  have hn : Mac.startBytes.length = 128 := by
    rw [Mac.startBytes, flatMap_bytes_length, hsl]
  have hl : bs.length = 128 + 4 := by
    rw [hbs, List.length_append, flatMap_bytes_length, flatMap_bytes_length, hsl]; rfl
  have hlist : (List.range (Mac.startBytes.length + 4)).map
      (fun i => img.byteAt (img.entry + UInt64.ofNat i)) = bs := by
    apply List.ext_getElem (by simp [hn, hl])
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, ← hm]
    exact codeAt_get bs _ hc k h2
  have hsb : Mac.startIs.flatMap bytes = Mac.startBytes := rfl
  rw [hsb] at hbs
  have hw := b_word imm
  have hlt := imm.isLt
  unfold Mac.startAt
  simp only [hlist, hbs, List.take_left' rfl, List.drop_left' rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, foldr_natOfBytes, hw, true_and]
  rw [ite_eq_left (by omega), show (5 * 2 ^ 26 + imm.toNat) % 2 ^ 26 = imm.toNat by omega, b_off,
    ← hoff, hn, hsl]

/-! ## Where the GOT is -/

theorem lastEnd_snoc : ∀ (l : List Segment) (s : Segment),
    MachO.lastEnd (l ++ [s]) = s.vaddr.toNat + s.memSize
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: rest, s => by
    rw [List.cons_append, List.cons_append, MachO.lastEnd, ← List.cons_append, lastEnd_snoc]

/-- Linking the object of a program whose last zero region is `mp_mac_end`, with segments filled
to whole pages, gives an image whose last segment ends at the first page boundary after the
region. -/
theorem link_end {cfg : Link.Config} {P : Asm.Prog arch} {obj : Obj} {img : Image} {m0 : String}
    {M : Nat} (hbss : P.bss = [(m0, M), (saveSym, saveSize), (endSym, endSize)])
    (ho : Asm.assemble asm P = .ok obj) (hk : Link.link cfg [obj] = .ok img)
    (hfp : cfg.fullPages = true) :
    ∃ A o2 o, Link.defAddr (Link.layout cfg [obj]) [obj] m0 = some (UInt64.ofNat A) ∧
      Link.defAddr (Link.layout cfg [obj]) [obj] saveSym = some (UInt64.ofNat (A + o2)) ∧
      Link.defAddr (Link.layout cfg [obj]) [obj] endSym = some (UInt64.ofNat (A + o)) ∧
      M ≤ o2 ∧ o2 + saveSize ≤ o ∧
      MachO.lastEnd img.segments = Link.alignUp (A + o + endSize) (2 ^ cfg.pageBits) ∧
      A + o + endSize ≤ Link.limit cfg ∧ cfg.base ≤ A := by
  obtain ⟨o2, o, hs1, hs2, hs3, ho2, hoo, hsz⟩ : ∃ o2 o,
      (⟨m0, Asm.bssSec, 0, P.entryName.contains m0⟩ : Symbol) ∈ (Asm.asmBss P.entryName 0 P.bss).2 ∧
      (⟨saveSym, Asm.bssSec, o2, P.entryName.contains saveSym⟩ : Symbol) ∈
        (Asm.asmBss P.entryName 0 P.bss).2 ∧
      (⟨endSym, Asm.bssSec, o, P.entryName.contains endSym⟩ : Symbol) ∈
        (Asm.asmBss P.entryName 0 P.bss).2 ∧
      M ≤ o2 ∧ o2 + saveSize ≤ o ∧ (Asm.asmBss P.entryName 0 P.bss).1 = o + endSize := by
    rw [hbss]
    refine ⟨(M + 15) / 16 * 16, ((M + 15) / 16 * 16 + saveSize + 15) / 16 * 16, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try simp [Asm.asmBss, saveSize])
    all_goals (try omega)
  obtain ⟨A, hbase, hlim, hat, l, s, hseg, hend⟩ :=
    link_bss ho hk (by rw [hsz]; exact Nat.lt_add_left _ (by decide))
  have h0 := hat _ _ _ hs1
  rw [Nat.add_zero] at h0
  simp only [hsz, hfp, ite_true, ← Nat.add_assoc] at hend
  refine ⟨A, o2, o, h0, hat _ _ _ hs2, hat _ _ _ hs3, ho2, hoo, ?_, by omega, hbase⟩
  rw [hseg, lastEnd_snoc, hend]


/-! ## The image that the Mach-O writer accepts -/

/-- What the Mach-O writer checks of an image that the loader's segments rely on: the segments
lie above `__PAGEZERO` and the header page, they end on a page boundary `lastEnd`, a page above
which the stack starts, and none is writable and executable. -/
structure MacImg (img : Image) : Prop where
  lo : ∀ sg ∈ img.segments, 2 ^ 32 + 2 ^ 14 ≤ sg.vaddr.toNat
  fin : ∀ sg ∈ img.segments, sg.vaddr.toNat + sg.memSize ≤ MachO.lastEnd img.segments
  pos : ∀ sg ∈ img.segments, 0 < sg.memSize
  mod : MachO.lastEnd img.segments % 2 ^ 14 = 0
  endLo : 2 ^ 32 + 2 ^ 14 < MachO.lastEnd img.segments
  endHi : MachO.lastEnd img.segments + 2 ^ 14 ≤
    (Mac.stackTop.toNat / 2 ^ 14 - img.stackPages 14) * 2 ^ 14
  wx : ∀ sg ∈ img.segments, ¬ (sg.perm.w = true ∧ sg.perm.x = true)

theorem macImg {img : Image} {bs : List UInt8} (hw : fmt.write img = .ok bs) : MacImg img := by
  have hok : MachO.imageOk MachO.Config.a64MacosLib 14 Mac.stackTop img = true :=
    (MachO.write_inv hw).1
  have hv := MachO.imageOk_valid hok
  obtain ⟨hmod, -, hfin⟩ := MachO.got_place hok
  simp only [Elf.validAt, Bool.and_eq_true, List.all_eq_true] at hv
  have hseg : ∀ sg ∈ img.segments, 0 < sg.memSize ∧ ¬ (sg.perm.w = true ∧ sg.perm.x = true) := by
    intro sg hs
    have := hv.1.2 sg hs
    simp only [Image.segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1.1, fun ⟨h1, h2⟩ => by simp [h1, h2] at this⟩
  cases hs : img.segments with
  | nil => simp [MachO.imageOk, hs] at hok
  | cons s0 rest =>
    obtain ⟨h0, -, -, -, -, hhi⟩ := MachO.imageOk_cons hok hs
    have hge := vaddr_ge (pb := 14) s0 rest (hs ▸ hv.2) (hs ▸ fun sg h => (hseg sg h).1)
    have hz : MachO.Config.a64MacosLib.pageZero = 2 ^ 32 := rfl
    have hg : Millipede.alignUp (MachO.gotSize MachO.Config.a64MacosLib) (2 ^ 14) = 2 ^ 14 := by decide
    rw [hz] at h0; rw [hg] at hhi
    have hf0 := hfin s0 (hs ▸ List.mem_cons_self)
    have hp0 := (hseg s0 (hs ▸ List.mem_cons_self)).1
    exact ⟨fun sg h => Nat.le_trans h0 (hge sg (hs ▸ h)), hfin, fun sg h => (hseg sg (hs ▸ h)).1, hmod,
      by omega, hhi, fun sg h => (hseg sg (hs ▸ h)).2⟩

/-! ## The loader's memory -/

/-- The GOT that the loader adds after `img`. -/
abbrev got (img : Image) : Segment :=
  MachO.gotSeg MachO.Config.a64MacosLib (2 ^ 14) img [libAddr 0, libAddr 1, libAddr 2, libAddr 3]

/-- The segments that the loader adds. -/
abbrev sysSegs (img : Image) : List Segment := [got img, libPage, libData]

theorem got_memSize (img : Image) : (got img).memSize = 2 ^ 14 := rfl

namespace MacImg

variable {img : Image} (hI : MacImg img)
include hI

theorem got_vaddr : (got img).vaddr.toNat = MachO.lastEnd img.segments :=
  UInt64.toNat_ofNat_of_lt' (by
    have := hI.endHi; have : Mac.stackTop.toNat < 2 ^ 47 := by decide
    simp only [UInt64.size]; omega)

/-- A page that a loader's segment touches lies past the image or below it, and below the
stack. -/
theorem sys_page {sg : Segment} (hsg : sg ∈ sysSegs img) {p : Nat} (hc : sg.coversPage 14 p = true) :
    (MachO.lastEnd img.segments ≤ p * 2 ^ 14 ∨ (p + 1) * 2 ^ 14 ≤ 2 ^ 32 + 2 ^ 14) ∧
      (p + 1) * 2 ^ 14 ≤ (Mac.stackTop.toNat / 2 ^ 14 - img.stackPages 14) * 2 ^ 14 := by
  obtain ⟨b1, b2⟩ := covers_bounds hc
  have hlo := hI.endLo; have hhi := hI.endHi
  simp only [sysSegs, List.mem_cons, List.not_mem_nil, or_false] at hsg
  rcases hsg with rfl | rfl | rfl
  · rw [hI.got_vaddr] at b1 b2; rw [got_memSize] at b1
    have : MachO.lastEnd img.segments = MachO.lastEnd img.segments / 2 ^ 14 * 2 ^ 14 := by
      have := hI.mod; omega
    omega
  · simp only [show libPage.vaddr.toNat = 0xffff8000 from rfl,
      show libPage.memSize = 0x4000 from rfl] at b1 b2
    omega
  · simp only [show libData.vaddr.toNat = 0xffffc000 from rfl,
      show libData.memSize = 0x4000 from rfl] at b1 b2
    omega

/-- The loader's segments touch no page that the image maps. -/
theorem sys_none : ∀ sg ∈ sysSegs img, ∀ p, sg.coversPage 14 p = true →
    img.pagePerm 14 Mac.stackTop p = Perm.none := by
  intro sg hsg p hc
  have key := hI.sys_page hsg hc
  have hlo := hI.endLo; have hhi := hI.endHi
  have hseg : Image.segPerm 14 img.segments p = none := by
    rw [← List.append_nil img.segments, Seg.segPerm_head [] img.segments fun s hs => covers_false ?_]
    · rfl
    · have := hI.lo s hs; have := hI.fin s hs; omega
  have hstk : img.isStackPage 14 Mac.stackTop p = false := by
    simp only [Image.isStackPage, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    intro h
    have := Nat.mul_le_mul_right (2 ^ 14) h
    omega
  simp [Image.pagePerm, hseg, hstk]

end MacImg

set_option maxRecDepth 20000 in
theorem libPage_length : libPage.bytes.length = 2048 := by decide

theorem gotBytes_eq (img : Image) : (got img).bytes = gotBytes := rfl

/-- The memory that the loader gives for an image the writer accepts. -/
abbrev sysMem (img : Image) (e : UInt64) : Memory :=
  (img.withSystem (sysSegs img) e).mem 14 Mac.stackTop

namespace MacImg

variable {img : Image} (hI : MacImg img)
include hI

theorem at_got (e : UInt64) {i : Nat} (hi : i < 2 ^ 14) :
    (sysMem img e).permAt ((got img).vaddr + UInt64.ofNat i) = Perm.r_ ∧
      (sysMem img e).bytes ((got img).vaddr + UInt64.ofNat i) = (got img).bytes.getD i 0 := by
  have hhi := hI.endHi; have : Mac.stackTop.toNat < 2 ^ 47 := by decide
  refine seg_at (l := img.segments) rfl (fun s hs p hc => covers_false ?_) ?_ hi
  · have := (hI.sys_page List.mem_cons_self hc).1; have := hI.fin s hs; have := hI.lo s hs
    have := covers_bounds hc; rw [hI.got_vaddr, got_memSize] at this; omega
  · rw [hI.got_vaddr, got_memSize]; omega

theorem at_lib (e : UInt64) {i : Nat} (hi : i < 2 ^ 14) :
    (sysMem img e).permAt (libBase + UInt64.ofNat i) = Perm.rx ∧
      (sysMem img e).bytes (libBase + UInt64.ofNat i) = libPage.bytes.getD i 0 := by
  have hlo := hI.endLo
  refine seg_at (l := img.segments ++ [got img]) (sg := libPage) (r := [libData])
    (by simp only [Image.withSystem, sysSegs, List.append_assoc, List.cons_append, List.nil_append])
    (fun s hs p hc => covers_false (Or.inr ?_))
    (by rw [show libPage.vaddr.toNat = 0xffff8000 from rfl, show libPage.memSize = 0x4000 from rfl]
        omega) hi
  have := covers_bounds hc
  simp only [show libPage.vaddr.toNat = 0xffff8000 from rfl,
    show libPage.memSize = 0x4000 from rfl] at this
  rcases List.mem_append.mp hs with hs | hs
  · have := hI.lo s hs; omega
  · simp only [List.mem_singleton] at hs; subst hs; rw [hI.got_vaddr]; omega

theorem at_data (e : UInt64) {i : Nat} (hi : i < 2 ^ 14) :
    (sysMem img e).permAt (errnoAddr + UInt64.ofNat i) = Perm.rw := by
  have hlo := hI.endLo
  refine (seg_at (l := img.segments ++ [got img, libPage]) (sg := libData) (r := [])
    (by simp only [Image.withSystem, sysSegs, List.append_assoc, List.cons_append, List.nil_append])
    (fun s hs p hc => covers_false ?_)
    (by rw [show libData.vaddr.toNat = 0xffffc000 from rfl, show libData.memSize = 0x4000 from rfl]
        omega) hi).1
  have := covers_bounds hc
  simp only [show libData.vaddr.toNat = 0xffffc000 from rfl,
    show libData.memSize = 0x4000 from rfl] at this
  rcases List.mem_append.mp hs with hs | hs
  · have := hI.lo s hs; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [hI.got_vaddr]; omega
    · left; simp only [show libPage.vaddr.toNat = 0xffff8000 from rfl,
        show libPage.memSize = 0x4000 from rfl]; omega

/-- The loader's memory holds what the routine relies on, when the GOT is where the routine
computes it. -/
theorem sys (e : UInt64) {symTab : String → Option UInt64}
    (hgot : ∀ D, symTab endSym = some D → gotAt D = (got img).vaddr) (hsave : SaveOk symTab (sysMem img e)) :
    Sys symTab (sysMem img e) := by
  have hL := libPage_length
  refine ⟨⟨Link.codeAt_of _ _ _ fun k hk => ?_, fun i hi => ?_⟩, fun D hD i hi => ?_, fun i hi => ?_,
    hsave⟩
  · obtain ⟨h1, h2⟩ := hI.at_lib e (i := k) (by omega)
    refine ⟨by simp only [Memory.executable, h1]; rfl, ?_⟩
    rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  · obtain ⟨h1, h2⟩ := hI.at_lib e (i := i) (by omega)
    exact ⟨by simp only [Memory.readable, h1]; rfl, by simp only [Memory.writable, h1]; rfl, h2⟩
  · have hl : gotBytes.length = 32 := rfl
    rw [hgot D hD]
    obtain ⟨h1, h2⟩ := hI.at_got e (i := i) (by omega)
    exact ⟨by simp only [Memory.readable, h1]; rfl, by simp only [Memory.writable, h1]; rfl,
      by rw [h2, gotBytes_eq]⟩
  · have h1 := hI.at_data e (i := i) (by omega)
    exact ⟨by simp only [Memory.readable, h1]; rfl, by simp only [Memory.writable, h1]; rfl⟩

end MacImg

/-- `gotAt` rounds `e + endSize` up to 16 KiB. -/
theorem gotAt_eq {D : Nat} (h : D + 0x400f < 2 ^ 64) :
    gotAt (UInt64.ofNat D) = UInt64.ofNat (Link.alignUp (D + endSize) (2 ^ 14)) := by
  apply UInt64.toNat_inj.mp
  have hD : (UInt64.ofNat D).toNat = D := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have e0 : (0x400f : UInt64).toNat = 0x400f := rfl
  have e1 : (UInt64.ofNat D + 0x400f).toNat = D + 0x400f := by
    rw [UInt64.toNat_add, hD, e0]; exact Nat.mod_eq_of_lt h
  have e2 : (14 : UInt64).toNat % 64 = 14 := rfl
  rw [gotAt, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, e1, e2, UInt64.toNat_ofNat',
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Link.alignUp, ite_eq_right (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 14)), Millipede.alignUp,
    Nat.add_assoc, show endSize + (2 ^ 14 - 1) = 0x400f from rfl]

/-! ## The start of the simulation -/

open RegAlloc.A64Reg in
/-- The loader's state of an image that the Mach-O writer accepts, linked from the object of a
program selected on the macOS platform with the start function as entry, is a start of the
simulation: the start sequence at the entry branches to `main`, and the state after it satisfies
`InitP` at the linker's symbol map, the stack region below the stack top and its number of words. -/
theorem init_mac {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {obj : Obj}
    {img : Image} {bs : List UInt8} (hk : k ≤ 10 ∧ c ≤ 14) (hs : select k c P mb (plat {}) = .ok A)
    (ho : Asm.assemble asm (startMain A) = .ok obj)
    (hl : Link.link (linkConfig (Compile.linkConfigA64W k c P).stackSize) [obj] = .ok img)
    (hw : fmt.write img = .ok bs) :
    ∃ e, Mac.startAt (MachO.padImage (2 ^ 14) img) = some e ∧ ∃ symTab lo N,
      InitP (plat {}) k c P A symTab lo N ((img.withSystem (sysSegs img) e).init macos) := by
  have hsel := select_ok hs
  obtain ⟨-, hml, -, hfk, hex⟩ := Sel.select_spec hsel
  have hbss : (startMain A).bss = [(Sel.memSym, P.mem), (saveSym, saveSize), (endSym, endSize)] :=
    Sel.select_bss hsel
  have hO := Asm.objectsOf_assemble ho
  have st := Sel.link_start A64.asm_laws hO hl macos rfl rfl (by show 3 ≤ 14; decide)
    (by show Mac.stackTop.toNat ≤ 2 ^ 47; decide)
  have hI := macImg hw
  obtain ⟨Am, o2, o, hm, hsv, hen, ho2, hoo, hle, hlim, hbase⟩ := link_end hbss ho hl rfl
  obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
  have hfm : f ∈ A.funs := List.mem_of_getElem? hf
  obtain ⟨t, ht⟩ := st.defined f hfm
  have hstart : Mac.startFn (Sel.fnSym P.main) ∈ A.funs := hex _ List.mem_cons_self
  obtain ⟨a, ha⟩ := st.defined _ hstart
  obtain ⟨bs', hb, hc⟩ := st.loaded.1 _ hstart a ha
  rw [st.entry _ hstart rfl] at ha; cases ha
  refine ⟨t, startAt_eq (fun x => ?_) hb hc (by rw [← hsf.name]; exact ht),
    Link.defAddr (Link.layout (linkConfig (Compile.linkConfigA64W k c P).stackSize) [obj]) [obj],
    Link.limit (linkConfig (Compile.linkConfigA64W k c P).stackSize),
    Sel.stackWords (linkConfig (Compile.linkConfigA64W k c P).stackSize), ?_⟩
  · have := Image.segByte_map_pads (f := MachO.padSeg (2 ^ 14)) [] img.segments
      (fun sg _ => MachO.padSeg_pads _ sg) x
    simp only [List.append_nil] at this
    exact this.symm
  have hE : Ext (img.init macos).mem (sysMem img t) := ext_withSystem hI.sys_none
  have hlimit : MachO.lastEnd img.segments + 2 ^ 14 ≤
      Link.limit (linkConfig (Compile.linkConfigA64W k c P).stackSize) := by
    have h := hI.endHi
    simp only [Image.stackPages, Sel.link_stackSize hl] at h
    exact h
  have hsz : P.stackBytes (A64.frameModel.words k c) ≤ (linkConfig (Compile.linkConfigA64W k c P).stackSize).stackSize := by
    simp only [linkConfig, Compile.linkConfigA64W, Link.Config.a64Linux]
    have := Nat.div_add_mod (P.stackBytes (A64.frameModel.words k c) + libStack + 2 ^ 14 - 1) (2 ^ 14)
    have := Nat.mod_lt (P.stackBytes (A64.frameModel.words k c) + libStack + 2 ^ 14 - 1) (Nat.two_pow_pos 14)
    omega
  have hst := (linkConfig (Compile.linkConfigA64W k c P).stackSize).stackTop.toNat_lt
  have hpb : (linkConfig (Compile.linkConfigA64W k c P).stackSize).pageBits = 14 := rfl
  have hbs : (linkConfig (Compile.linkConfigA64W k c P).stackSize).base = 2 ^ 32 + 2 ^ 14 := rfl
  have hlt := Link.limit_le (linkConfig (Compile.linkConfigA64W k c P).stackSize)
  have h47 : (linkConfig (Compile.linkConfigA64W k c P).stackSize).stackTop.toNat ≤ 2 ^ 47 := by
    show Mac.stackTop.toNat ≤ 2 ^ 47; decide
  generalize linkConfig (Compile.linkConfigA64W k c P).stackSize = cfg at *
  have hlo := hI.endLo
  refine ⟨⟨⟨st.world, wxorx_of fun sg hsg => ?_, hE.loaded st.loaded, hE.region st.region,
    ⟨f, hf, ht⟩, fun g hg a h => ?_, by rw [st.top]; rfl, ?_, ?_, fun fn' hfn' x hx => ?_,
    by have := st.size; omega, hE.bssAt st.bss, st.below⟩, fun x hx => ?_⟩,
    hI.sys t (fun D hD => ?_) (fun b hb => ?_), fun i y hy => ?_⟩
  · rcases List.mem_append.mp hsg with h | h
    · exact hI.wx sg h
    · simp only [sysSegs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · show ¬ (Perm.r_.w = true ∧ Perm.r_.x = true); decide
      · decide
      · decide
  · have := Asm.link_fn_dvd A64.asm_laws (k := 4) (fun _ => Nat.dvd_refl 4) (Nat.dvd_refl 4)
      (by decide) (by decide) hO hl g hg a h
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_mod]
    exact Nat.mod_eq_zero_of_dvd this
  · have := st.lo_page; change _ % 2 ^ 14 = 0 at this; omega
  · rw [st.words]; show 2 ^ 11 * _ % 2 = 0; omega
  · have h1 := Lin.frameBytes_le (A64.frameModel.words k c) P P.main
    have h2 : P.frameBytes (A64.frameModel.words k c) P.main = A64.fsize (Sel.frameW k c fn'.frame) := by
      simp [Lin.Prog.frameBytes, hfn', A64.frameModel, FrameModel.words]
    have h3 : P.stackBytes (A64.frameModel.words k c) = (Lin.needs (A64.frameModel.words k c) P.funs).getD P.main 0 :=
      rfl
    have := st.size
    have := (A64.fsize_eq (Sel.frameW k c fn'.frame)).symm
    exact (hE.word st.region (by omega)).trans (st.zero _ (by omega))
  · show (if loc k x = 31 then _ else 0) = 0
    exact ite_eq_right_iff.2 fun h => absurd h (loc_ne31 hk hx)
  · rw [hen] at hD; cases hD
    rw [gotAt_eq (by omega), ← hpb, ← hle]
    rfl
  · rw [hsv] at hb; cases hb
    simp only [SaveAt, saveSize] at hoo ⊢
    have hb' : (UInt64.ofNat (Am + o2)).toNat = Am + o2 :=
      UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    obtain ⟨a', ha', hz⟩ := st.bss (saveSym, saveSize) (by rw [hbss]; simp)
    rw [hsv] at ha'; cases ha'
    refine ⟨by rw [hb']; omega, by rw [hb']; omega, fun j hj => ?_⟩
    obtain ⟨hrd, hwr, -⟩ := hz j hj
    simp only [Memory.writable, Memory.readable, (hE _ (Or.inr (Or.inl hwr))).1]
    exact ⟨hrd, hwr⟩
  · rcases hy with ⟨b, hb', j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [hsv] at hb'; cases hb'
      have hy : (UInt64.ofNat (Am + o2) + UInt64.ofNat j).toNat = Am + o2 + j := by
        simp only [saveSize] at hj hoo
        rw [← UInt64.ofNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
      obtain ⟨a', ha', hz⟩ := st.bss (saveSym, saveSize) (by rw [hbss]; simp)
      rw [hsv] at ha'; cases ha'
      obtain ⟨-, hwr, -⟩ := hz j hj
      refine ⟨by rw [hy]; omega, fun D hD => Or.inr ?_, ?_⟩
      · rw [hm] at hD; cases hD
        rw [hy, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega
      · show (sysMem img t).writable _ = true
        simp only [Memory.writable, (hE _ (Or.inr (Or.inl hwr))).1]
        exact hwr
    · have hy : (errnoAddr + UInt64.ofNat j).toNat = 0xffffc000 + j := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
        exact Nat.mod_eq_of_lt (by show 0xffffc000 + j < 2 ^ 64; omega)
      refine ⟨by rw [hy]; omega, fun D hD => Or.inl ?_, ?_⟩
      · rw [hm] at hD; cases hD
        rw [hy, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega
      · show (sysMem img t).writable _ = true
        simp only [Memory.writable, hI.at_data t (i := j) (by omega)]; rfl

end Millipede.A64.MacLib
