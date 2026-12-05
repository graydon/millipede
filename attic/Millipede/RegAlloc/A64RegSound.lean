module

public import Millipede.RegAlloc.A64RegAbi
public import Millipede.Target.SelInit

@[expose] public section

/-!
# arm64 with register locations: the loader's start and `main`'s entry

The start state `Init` is the loader's start with the location registers `x19, …` zero, which
holds because Linux and the loader model start with every register but `sp` zero. This module
also defines the simulation package `pkg` of the register selector and proves `entry_ok`, which
says that `main`'s entry sequence establishes the relation at the convention `conv k c`. Together
with the cases of the selector, these make the arm64 backend lawful.
-/
namespace Millipede.RegAlloc.A64Reg

open Millipede.A64 (State)

/-- The loader's start with the registers of the locations zero. -/
def Init (k c : Nat) (P : Lin.Prog) (A : Asm.Prog A64.arch) (symTab : String → Option UInt64)
    (lo N : Nat) (m : State) : Prop :=
  A64.Init P A symTab lo N k c m ∧ ∀ x, x < k + c → m.regs.x (loc k x) = 0

/-- The start state on a platform `pl`: `Init`, the memory invariant of `pl` and the bytes that
its system calls write besides their own below every stack word, outside the data region and
writable. -/
def InitP (pl : Plat) (k c : Nat) (P : Lin.Prog) (A : Asm.Prog A64.arch) (symTab : String → Option UInt64)
    (lo N : Nat) (m : State) : Prop :=
  Init k c P A symTab lo N m ∧ pl.sys symTab m.mem ∧ ∀ i y, pl.scr symTab lo (Sel.wa lo i) y → y.toNat < lo + 8 * i ∧
    (∀ D, symTab Sel.memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
    m.mem.writable y = true

/-- The simulation package of the register selector on platform `pl`. -/
abbrev pkgP (pl : Plat) (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog A64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) : Sel.SimPkg (A := A64.arch) A64.linux P :=
  Sel.pkg A64.linux (conv k c mb pl) P A symTab lo N (Live.flex P) (InitP pl k c P A symTab lo N)
    (counts k c mb (Live.of P) pl)

/-- The simulation package of the register selector. -/
abbrev pkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog A64.arch) (symTab : String → Option UInt64)
    (lo N : Nat) : Sel.SimPkg (A := A64.arch) A64.linux P :=
  Sel.pkg A64.linux (conv k c mb) P A symTab lo N (Live.flex P) (Init k c P A symTab lo N) (counts k c mb (Live.of P))

/-- Lin runs at the address of `mp_mem`, which the loader puts below the stack region and so below
`2^47`, and `lower` accepts only programs of fewer than `2^47` bytes, so the data region ends below
`2^64`. -/
theorem pkg_fits {pl : Plat} {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog A64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} (hsel : select k c P mb pl = .ok A) {m₀ : State}
    (hI : A64.Init P A symTab lo N k c m₀) (F : Flex P) (I : State → Prop) (cnt : Sel.Counts)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) :
    (Sel.pkg A64.linux (conv k c mb pl) P A symTab lo N F I cnt).D.toNat + p.memBytes < UInt64.size := by
  have h47 := Flat.lower_memBytes47 hl
  have htop := hI.region.top
  show ((conv k c mb pl).base symTab).toNat + _ < _
  rw [Sel.Conv.base]
  simp only [conv, ite_true]
  cases hD : symTab Sel.memSym with
  | none => simp only [Option.getD_none, UInt64.toNat_zero]; show _ < 2 ^ 64; omega
  | some D =>
    have := hI.below _ (by rw [Sel.select_bss (select_ok hsel)]; exact List.mem_cons_self) D hD
    simp only [Option.getD_some]; show _ < 2 ^ 64; omega

/-- The loader model starts with every register but `sp` zero. -/
theorem init_zero (img : Image) {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (hx : x < k + c) :
    (img.init A64.linux).regs.x (loc k x) = 0 := by
  have : loc k x ≠ 31 := loc_ne31 hk hx
  simp only [Image.init, A64.linux, Abi.linux]
  exact ite_eq_right_iff.2 fun h => absurd h this

/-- `main`'s entry sequence establishes the relation with register locations, because `main`'s
register locations start zero and the loader zeroes its frame words. -/
theorem entry_okP (pl : Plat) (k c : Nat) (mb : Sel.Flags) (hk : k ≤ 10 ∧ c ≤ 14) (P : Lin.Prog)
    (A : Asm.Prog A64.arch) (symTab : String → Option UInt64) (lo N : Nat) (hsel : select k c P mb pl = .ok A)
    (hB : P.stackBytes (A64.frameModel.words k c) ≤ 8 * N) (oracle : Oracle) (m₀ : State) (cy : Nat)
    (hI0 : InitP pl k c P A symTab lo N m₀) :
    ∃ m₁, (Sel.M (A := A64.arch) A64.linux).run oracle (m₀, cy) ((counts k c mb (Live.of P) pl).entry P) =
        some (m₁, cy + (counts k c mb (Live.of P) pl).entry P) ∧
      (∃ fn f a j, Sel.MatchAt (conv k c mb pl) P A symTab lo N P.init m₁ fn f a j) ∧
      Sel.RunAll (A := A64.arch) A64.linux oracle (Sel.SpBound (conv k c mb pl) P lo N) (m₀, cy)
        ((counts k c mb (Live.of P) pl).entry P) := by
  obtain ⟨⟨hI, hz⟩, hsys, hscr⟩ := hI0
  obtain ⟨-, hml, _, hk', -⟩ := Sel.select_spec (select_ok hsel)
  obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨f, hf, hsf⟩ := hk' P.main fn hfn
  obtain ⟨f', hf', hσ⟩ := hI.entry
  rw [hf] at hf'; cases hf'
  have hmem : f ∈ A.funs := List.mem_of_getElem? hf
  obtain ⟨a, ha, ⟨is, code, hr, hen, hcode⟩, _⟩ := Sel.fn_code A64.asm_laws hI.loaded hmem hσ
  rw [hσ] at ha; cases ha
  rw [hsf.entry] at hr
  obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hsf.ok
  obtain ⟨W, hW⟩ : ∃ W, Sel.frameW k c fn.frame = W := ⟨_, rfl⟩
  have hWF : W ≤ fn.frame := hW ▸ Sel.frameW_le k c fn.frame
  have hfit : A64.fw W ≤ N := by
    have h1 := Lin.frameBytes_le (A64.frameModel.words k c) P P.main
    simp only [Lin.Prog.frameBytes, hfn] at h1
    have h2 := hB
    simp only [Lin.Prog.stackBytes] at h2
    have : (A64.frameModel.words k c).frame fn.frame = A64.fsize W := by
      simp [FrameModel.words, A64.frameModel, hW]
    rw [A64.fsize_eq] at this; omega
  have hgt := A64.fw_gt W
  have htop := hI.region.top
  have ha4 : m₀.regs.pc % 4 = 0 := hI.aligned f hmem _ hσ
  obtain ⟨ss, hss⟩ : ∃ ss, (if mb.abi then Sel.abiSaveList k P fn else []) = ss := ⟨_, rfl⟩
  have hssk : ∀ x ∈ ss, x < k ∧ x < W := by
    rw [← hss]
    cases hab : mb.abi
    · simp
    · intro x hx
      have hx' : x ∈ Sel.saveList (conv k c mb pl) P P.main := by
        rw [Sel.saveList_of_saves (conv_saves_abi hab) hfn]; simpa using hx
      have := save_bound hfn hx'; rw [hW] at this; exact this
  replace hr : Asm.resolveAt A64.arch (f.refAddr symTab m₀.regs.pc) m₀.regs.pc
      (A64.ops (A64.entryIs (leafRa pl fn) W ++ saveIs ss)) = some is := by
    rw [← hW, ← hss]; exact hr
  obtain rfl := A64.resolveAt_ops_inv hr
  obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ hen
  obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hcode
  obtain ⟨t₁, hrun1, hsp1, hpc1, hw1, hF1, hwx1, hlow1, hR1, -, hrest1, hall1, hregs1⟩ :=
    A64.run_entry (oracle := oracle) cy (leafRa pl fn) (F := W) (by unfold A64.maxFrame at hsm ⊢; omega) hfit
      (Nat.le_refl _) hI.region hI.sp hI.lo16 hI.even
      (by rw [hI.world]; rfl) ha4 hI.wx he₁ hc₁
  have hj2 : (N - A64.fw W) % 2 = 0 := by
    have := hI.even; have := A64.fw_even W; omega
  obtain ⟨t, hr2, hw2, hx2, -, hR', hF2, hl2, -, hq2⟩ := run_saveIs (oracle := oracle) (j := N - A64.fw W) ss t₁
    (fun x hx => by have := hssk x hx; omega) hsp1
    (by rw [hsp1]; exact A64.wa16 hI.lo16 hj2 (by omega)) hR1 (by rw [hw1, hI.world]; rfl)
    (by rw [hpc1]; exact A64.aligned_add ha4 (Nat.mul_mod_right 4 _))
  obtain ⟨hrun2, -, hwx, hpc2, hall2⟩ := Sel.run_straight (A := A64.arch) (abi := A64.linux) A64.laws
    (cy + (A64.entryIs (leafRa pl fn) W).length) hwx1 he₂
    (by show t₁.mem.CodeAt t₁.regs.pc c₂
        rw [hpc1, ← A64.encodeAll_length he₁]; exact Sel.codeAt_frame hI.wx hF1 _ _ hc₂)
    (A64.straight_all (saveIs_plain ss)) hr2
  have hsp : t.regs.x 31 = Sel.wa lo (N - A64.fw W) := by rw [hx2 _ (by decide)]; exact hsp1
  have hF := hF1.trans hF2
  have hlow := hlow1.trans hl2
  have hM : Sel.MatchAt (conv k c mb pl) P A symTab lo N P.init t fn f m₀.regs.pc (N - A64.fw W) := by
    refine ⟨hw2.trans (hw1.trans hI.world), rfl, hwx, Sel.loaded_frame hI.loaded hI.wx hF, hR', hfn,
      hf, hσ, ⟨ha4, hI.lo16, hj2⟩, Nat.zero_le _, ?_, hsp, ?_, rfl,
      Sel.dataOk_keep (by omega) (Sel.dataOk_init_mem (by rw [Sel.select_bss (select_ok hsel)]; exact List.mem_cons_self) hI.bss hI.below) hF hlow,
      hI.aligned, trivial,
      pl.sys_frame _ _ _ hsys hF, fun i y hy => ⟨(hscr i y hy).1, (hscr i y hy).2.1,
        by rw [Sel.writable_frame hF]; exact (hscr i y hy).2.2⟩⟩
    · have hpc2' : t.regs.pc = t₁.regs.pc + UInt64.ofNat c₂.length := hpc2
      show t.regs.pc = m₀.regs.pc + UInt64.ofNat (f.labelOff 0)
      rw [hpc2', hpc1, A64.encodeAll_length he₂, Asm.Fn.labelOff, hsf.entry]
      simp [Asm.blocksOff, selector, abiEntry, hss, hW, A64.seqSize_si, A64.ops, List.length_map,
        UInt64.add_assoc, Nat.mul_add]
    · show _ ∧ _
      rw [show Sel.calleeFn P P.init.fn = fn from Sel.calleeFn_eq hfn,
        show Sel.calleeFrame P P.init.fn = fn.frame from Sel.calleeFrame_eq hfn]
      refine ⟨by show N - A64.fw W + A64.fw (Sel.frameW k c fn.frame) = N; rw [hW]; omega,
        fun x hx => ?_⟩
      show (if x < k + c then t.regs.x (loc k x) else _) = 0
      split
      · rename_i hxk
        rw [hx2 _ (loc_ne hk hxk (by decide)), hregs1 _ (loc_ne31 hk hxk) (loc_ne hk hxk (by decide)),
          hz x hxk]
      · rename_i hxk
        have := Sel.slot_lt_frameW (c := c) hx (by simp at hxk; omega)
        rw [hW] at this
        have hz' := hI.zero fn hfn (x - c) (by rw [hW]; omega); rw [hW] at hz'
        show Sel.word t.mem lo (N - A64.fw W + x - c) = 0
        rw [show N - A64.fw W + x - c = N - A64.fw W + (x - c) by omega,
          hq2 _ (by omega) (fun y hy => by have := hssk y hy; simp at hxk; omega),
          hrest1 _ (by omega) (by omega), hz']
  have sb : ∀ x : State, ∀ i, N - A64.fw W ≤ i → i ≤ N → x.regs.x 31 = Sel.wa lo i →
      Sel.SpBound (conv k c mb pl) P lo N x := fun x i h1 h2 h3 => Sel.spBound_of_match hM h1 h2 h3
  have hcf : (counts k c mb (Live.of P) pl).entry P = (A64.entryIs (leafRa pl fn) W).length + (saveIs ss).length := by
    rw [saveIs_length fun x hx => by have := hssk x hx; omega, ← hss]
    simp only [counts, Sel.calleeFrame_eq hfn, Sel.calleeFn_eq hfn, hW, hfn]
    cases mb.abi <;> simp
  have L := (⟨hrun1, Sel.RunAll.mono (fun (x : State)
    (h : x.regs.x 31 = Sel.wa lo N ∨ x.regs.x 31 = Sel.wa lo (N - A64.fw W)) => h.elim
    (sb x N (by omega) (Nat.le_refl _)) (sb x _ (Nat.le_refl _) (by omega))) hall1⟩ :
      Sel.Leg (A := A64.arch) A64.linux oracle (Sel.SpBound (conv k c mb pl) P lo N) m₀ cy _ t₁).trans
    (⟨hrun2, hall2.mono fun x hx => sb x _ (Nat.le_refl _) (by omega) (hx.trans hsp1)⟩ :
      Sel.Leg (A := A64.arch) A64.linux oracle (Sel.SpBound (conv k c mb pl) P lo N) t₁
        (cy + (A64.entryIs (leafRa pl fn) W).length) _ t)
  rw [hcf]
  exact ⟨t, L.run, ⟨_, _, _, _, hM⟩, L.all⟩

/-- `main`'s entry sequence establishes the relation on Linux. -/
theorem entry_ok (k c : Nat) (mb : Sel.Flags) (hk : k ≤ 10 ∧ c ≤ 14) (P : Lin.Prog) (A : Asm.Prog A64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (hsel : select k c P mb = .ok A)
    (hB : P.stackBytes (A64.frameModel.words k c) ≤ 8 * N) (oracle : Oracle) (m₀ : State) (cy : Nat)
    (hI0 : Init k c P A symTab lo N m₀) :
    ∃ m₁, (Sel.M (A := A64.arch) A64.linux).run oracle (m₀, cy) ((counts k c mb (Live.of P)).entry P) =
        some (m₁, cy + (counts k c mb (Live.of P)).entry P) ∧
      (∃ fn f a j, Sel.MatchAt (conv k c mb) P A symTab lo N P.init m₁ fn f a j) ∧
      Sel.RunAll (A := A64.arch) A64.linux oracle (Sel.SpBound (conv k c mb) P lo N) (m₀, cy)
        ((counts k c mb (Live.of P)).entry P) :=
  entry_okP {} k c mb hk P A symTab lo N hsel hB oracle m₀ cy ⟨hI0, trivial, fun _ _ h => h.elim⟩

end Millipede.RegAlloc.A64Reg
