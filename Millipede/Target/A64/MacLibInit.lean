module

public import Millipede.Target.A64.MacLib
public import Millipede.RegAlloc.A64RegSound
public import Millipede.Object.MachO.Laws
public import Millipede.Object.ModuleInit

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

theorem loaded {A : Asm.Arch} {P : Asm.Prog A} {σ : String → Option UInt64} (h : Ext m m')
    (hL : P.Loaded σ m) : P.Loaded σ m' := by
  refine ⟨fun f hf => ?_, fun d hd => ?_⟩
  · obtain ⟨a, bs, h1, h2, h3⟩ := hL.1 f hf
    exact ⟨a, bs, h1, h2, h.codeAt bs a h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hL.2 d hd
    refine ⟨a, h1, h.read _ a _ h2, fun i hi => ?_⟩
    have hr := Memory.read_readable _ m a _ h2 i hi
    simp only [Memory.writable, (h.readable hr).1]; exact h3 i hi

theorem bssAt {A : Asm.Arch} {P : Asm.Prog A} {σ : String → Option UInt64} (h : Ext m m')
    (hB : P.BssAt σ m) : P.BssAt σ m' := fun b hb => by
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

/-- Adding segments that touch no page the image maps, neither one of its segments nor a stack
page, gives a memory that agrees with the image's on every address the image maps. -/
theorem ext_withSystem {img : Image} {sys : List Segment} {e : UInt64} {pb : Nat} {st : UInt64}
    (h : ∀ sg ∈ sys, ∀ p, sg.coversPage pb p = true → img.pagePerm pb st p = Perm.none) :
    Ext (img.mem pb st) ((img.withSystem sys e).mem pb st) := by
  intro a hm
  have hp : ∀ sg ∈ sys, sg.coversPage pb (a.toNat / 2 ^ pb) = false := fun sg hs => by
    cases hc : sg.coversPage pb (a.toNat / 2 ^ pb) with
    | false => rfl
    | true =>
      have := h sg hs _ hc
      simp only [Memory.permAt, Memory.page, Image.mem, this, Mapped, Perm.none] at hm
      simp at hm
  have hc : ∀ sg ∈ sys, sg.contains a = false := fun sg hs => by
    cases hc : sg.contains a with
    | false => rfl
    | true => have := hp sg hs; rw [Seg.covers_of_contains hc] at this; cases this
  refine ⟨?_, ?_⟩
  · show Image.pagePerm pb st (img.withSystem sys e) (a.toNat / 2 ^ pb) =
      Image.pagePerm pb st img (a.toNat / 2 ^ pb)
    simp only [Image.pagePerm, Image.withSystem, Seg.segPerm_tail hp]
    rfl
  · show Image.segByte (img.segments ++ sys) a = Image.segByte img.segments a
    exact Seg.segByte_tail hc _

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

theorem codeAt_get {m : Memory} : ∀ (bs : List UInt8) (a : UInt64), m.CodeAt a bs →
    ∀ k (hk : k < bs.length), m.bytes (a + UInt64.ofNat k) = bs[k]
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, a, ⟨_, hb, _⟩, 0, _ => by simpa using hb
  | _ :: bs, a, ⟨_, _, hr⟩, k + 1, hk => by
    rw [← Sel.add_one_ofNat]
    exact codeAt_get bs (a + 1) hr k (by simpa using hk)

/-- The start sequence at an image's entry, as `Mac.startFn ms` placed there, branches to the
address of `ms`. -/
theorem startAt_eq {img : Image} {σ : String → Option UInt64} {m : Memory}
    (hm : ∀ a, m.bytes a = img.byteAt a) {ms : String} {bs : List UInt8} {t : UInt64}
    (hb : (Mac.startFn ms).bytes σ img.entry = some bs) (hc : m.CodeAt img.entry bs)
    (ht : σ ms = some t) : Mac.startAt img = some t := by
  obtain ⟨ins, hr, he⟩ := Option.bind_eq_some_iff.mp hb
  have hcode : (Mac.startFn ms).code = ops Mac.startIs ++ [.fix .branch26 (.b false 0) (.sym ms)] := by
    simp [Asm.Fn.code, Mac.startFn]
  rw [Asm.Fn.resolve, hcode] at hr
  obtain ⟨is', rfl, hr'⟩ := resolveAt_ops_append hr
  obtain ⟨i, rfl, hi⟩ := resolveAt_single hr'
  obtain ⟨t', imm, ht', rfl, hoff⟩ := resolve_b hi
  have htt : t' = t := by
    have : σ ms = some t' := ht'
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

theorem lastEnd_filter_snoc (l : List Segment) (s : Segment) (h : 0 < s.memSize) :
    MachO.lastEnd ((l ++ [s]).filter fun sg => decide (0 < sg.memSize)) = s.vaddr.toNat + s.memSize := by
  rw [List.filter_append, List.filter_cons_of_pos (by simpa using h), List.filter_nil]
  exact lastEnd_snoc _ _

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
  obtain ⟨A, hA, hpl⟩ := Link.secAddr_spec (cfg := cfg) (objs := [obj]) (j := 0) (o := obj) rfl
    (show obj.sections[2]? = some bsec by rw [hsec]; rfl)
  have hA' : A = Link.alignUp (Link.layout cfg [obj]).rwBase 16 := by
    simp only [Link.layout, List.mem_append] at hpl
    rcases hpl with (h | h) | h
    · have := hgT _ (Link.place_mem _ _ _ h).1; simp at this
    · have := hgR _ (Link.place_mem _ _ _ h).1; simp at this
    · rw [hgW] at h; simp [Link.place] at h; rw [hb] at h; exact h
  have hat : ∀ n off g, (⟨n, Asm.bssSec, off, g⟩ : Symbol) ∈ (Asm.asmBss P.entryName 0 P.bss).2 →
      Link.defAddr (Link.layout cfg [obj]) [obj] n = some (UInt64.ofNat (A + off)) := by
    intro n off g hs
    have hsym : (⟨n, Asm.bssSec, off, g⟩ : Symbol) ∈ obj.symbols := by
      rw [hobj]; exact List.mem_append_right _ hs
    obtain ⟨A2, hA2, hres, -⟩ := Link.link_symbol hk (j := 0) (o := obj) (by rfl) hsym
    have hA3 : Link.secAddr (Link.layout cfg [obj]) 0 2 = some A2 := hA2
    rw [hA] at hA3; cases hA3
    exact Link.resolve_defAddr hO.names hres
  obtain ⟨o2, o, hs1, hs2, hs3, ho2, ho, hsz⟩ : ∃ o2 o,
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
  have hE' : (Link.layout cfg [obj]).rwEnd = A + (o + endSize) := by
    rw [hE, ← hA', hb, ← hsz]; simp [Section.size]
  have hfit := hok.fits
  have h0 := hat _ _ _ hs1
  rw [Nat.add_zero] at h0
  have hAge : (Link.layout cfg [obj]).rwBase ≤ A := hA' ▸ Link.le_alignUp _ _
  have hord := Link.layout_order cfg [obj]
  refine ⟨A, o2, o, h0, hat _ _ _ hs2, hat _ _ _ hs3, ho2, ho, ?_, by omega,
    by simp only at hord; have : (Link.layout cfg [obj]).textBase = cfg.base := rfl; omega⟩
  have hP := Nat.two_pow_pos cfg.pageBits
  have he16 : endSize = 16 := rfl
  have hWl : (Link.layout cfg [obj]).rwBase + W.length = (Link.layout cfg [obj]).rwEnd :=
    (Link.emit_spec _ (fun _ _ _ h => Link.content_length h) _ _ _ hW).1
  have hlim := Link.limit_le cfg
  have hst := cfg.stackTop.toNat_lt
  have hal := Link.le_alignUp (A + o + endSize) (2 ^ cfg.pageBits)
  have hfill : (Link.fill cfg (Link.layout cfg [obj]).rwBase W).length =
      Link.alignUp (A + o + endSize) (2 ^ cfg.pageBits) - (Link.layout cfg [obj]).rwBase := by
    simp only [Link.fill, hfp, ite_true, List.length_append, List.length_replicate]
    rw [hWl, hE', ← Nat.add_assoc]; omega
  have hwb : (UInt64.ofNat (Link.layout cfg [obj]).rwBase).toNat = (Link.layout cfg [obj]).rwBase :=
    UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have hpos : 0 < (Link.fill cfg (Link.layout cfg [obj]).rwBase W).length := by rw [hfill]; omega
  rw [himg]
  dsimp only
  rw [show ∀ a b c : Segment, [a, b, c] = [a, b] ++ [c] from fun _ _ _ => rfl,
    lastEnd_filter_snoc _ _ (by simpa [Link.mkSeg] using hpos)]
  simp only [Link.mkSeg, hwb, hfill]
  omega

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
theorem sys (e : UInt64) {σ : String → Option UInt64}
    (hgot : ∀ D, σ endSym = some D → gotAt D = (got img).vaddr) (hsave : SaveOk σ (sysMem img e)) :
    Sys σ (sysMem img e) := by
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
    ∃ e, Mac.startAt (MachO.padImage (2 ^ 14) img) = some e ∧ ∃ σ lo N,
      InitP (plat {}) k c P A σ lo N ((img.withSystem (sysSegs img) e).init macos) := by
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
  obtain ⟨t, -, ht, -, -⟩ := st.loaded.1 f hfm
  have hstart : Mac.startFn (Sel.fnSym P.main) ∈ A.funs := hex _ List.mem_cons_self
  obtain ⟨a, bs', ha, hb, hc⟩ := st.loaded.1 _ hstart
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
  have hsz : P.stackBytes (A64.φ.words k c) ≤ (linkConfig (Compile.linkConfigA64W k c P).stackSize).stackSize := by
    simp only [linkConfig, Compile.linkConfigA64W, Link.Config.a64Linux]
    have := Nat.div_add_mod (P.stackBytes (A64.φ.words k c) + libStack + 2 ^ 14 - 1) (2 ^ 14)
    have := Nat.mod_lt (P.stackBytes (A64.φ.words k c) + libStack + 2 ^ 14 - 1) (Nat.two_pow_pos 14)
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
  · have h1 := Lin.frameBytes_le (A64.φ.words k c) P P.main
    have h2 : P.frameBytes (A64.φ.words k c) P.main = A64.fsize (Sel.frameW k c fn'.frame) := by
      simp [Lin.Prog.frameBytes, hfn', A64.φ, FrameModel.words]
    have h3 : P.stackBytes (A64.φ.words k c) = (Lin.needs (A64.φ.words k c) P.funs).getD P.main 0 :=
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
