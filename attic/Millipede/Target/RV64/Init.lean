module

public import Millipede.Target.RV64.Cases
public import Millipede.Target.SelInit

@[expose] public section

/-!
# The RV64 loader's start and `main`'s entry

The start state `Init` is what the RV64 Linux loader provides at the entry of a linked image: the
program loaded in W^X memory, a zero stack region whose top is `sp`, the data region below it, and
every register but `sp` zero, so in particular the registers of the locations. `init_of_link`
derives it from the link of the program's objects. `entry_ok` says that `main`'s entry sequence
establishes the relation of the selection at the convention `conv k c`, and with the cases of the
selector it makes the simulation package `pkg` lawful.
-/

namespace Millipede.RV64.Select

open Millipede.RegAlloc
open Sel (wa)

section Rel
variable (P : Lin.Prog) (A : Asm.Prog arch) (symTab : String → Option UInt64) (lo N : Nat)

/-- What the loader provides at the start of a run, for a selection with `k` preserved and `c`
caller-saved register locations. `sp` is the top of a stack region of `N` words from `lo`, it is
16-byte aligned because `lo` is a multiple of 16 and `N` is even, every function's symbol is
4-byte aligned, the words of `main`'s frame below the top are zero, and so are the registers of
the locations. -/
structure Init (k c : Nat) (m₀ : State) : Prop where
  world : m₀.world = World.init
  wx : m₀.mem.WxorX
  loaded : A.Loaded symTab m₀.mem
  region : Sel.Region m₀.mem lo N
  entry : ∃ f, A.funs[P.main]? = some f ∧ symTab f.name = some m₀.regs.pc
  aligned : ∀ f ∈ A.funs, ∀ a, symTab f.name = some a → a % 4 = 0
  sp : m₀.regs.x Reg.sp = wa lo N
  lo16 : lo % 16 = 0
  even : N % 2 = 0
  zero : ∀ fn, P.funs[P.main]? = some fn → ∀ x, x < fw (Sel.frameW k c fn.frame) →
    Sel.word m₀.mem lo (N - fw (Sel.frameW k c fn.frame) + x) = 0
  bound : P.stackBytes (frameModel.words k c) ≤ 8 * N
  bss : A.BssAt symTab m₀.mem
  below : ∀ b ∈ A.bss, ∀ D, symTab b.1 = some D → D.toNat + b.2 ≤ lo
  locs : ∀ x, x < k + c → m₀.regs.get (loc k x) = 0

end Rel

/-- The simulation package of the selector. -/
abbrev pkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) : Sel.SimPkg (A := arch) linux P :=
  Sel.pkg linux (conv k c mb) P A symTab lo N (Live.flex P) (Init P A symTab lo N k c)
    (counts k c mb (Live.of P) (farOf k c P mb))

/-- Lin runs at the address of `mp_mem`, which the loader puts below the stack region and so below
`2^47`, and `lower` accepts only programs of fewer than `2^47` bytes, so the data region ends below
`2^64`. -/
theorem pkg_fits {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} (hsel : select k c P mb = .ok A) {m₀ : State}
    (hI : Init P A symTab lo N k c m₀) (F : Flex P) (I : State → Prop) (cnt : Sel.Counts)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) :
    (Sel.pkg linux (conv k c mb) P A symTab lo N F I cnt).D.toNat + p.memBytes < UInt64.size := by
  have h47 := Flat.lower_memBytes47 hl
  have htop := hI.region.top
  show ((conv k c mb).base symTab).toNat + _ < _
  rw [Sel.Conv.base]
  simp only [conv, ite_true]
  cases hD : symTab Sel.memSym with
  | none => simp only [Option.getD_none, UInt64.toNat_zero]; show _ < 2 ^ 64; omega
  | some D =>
    have := hI.below _ (by rw [Sel.select_bss (select_ok hsel)]; exact List.mem_cons_self) D hD
    simp only [Option.getD_some]; show _ < 2 ^ 64; omega

/-- Linking the objects of a selected program with the RV64 Linux settings gives `Init`. -/
theorem init_of_link {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} {D : Sel.Selector arch}
    {objs : List Obj} {img : Image} (hk : k ≤ 12 ∧ c ≤ 10) (hs : Sel.select D P = .ok A)
    (ha : Asm.ObjectsOf asm A objs)
    (hl : Link.link (Link.Config.rv64Linux (Sel.fnSym P.main) (P.stackBytes (frameModel.words k c))) objs =
      .ok img) :
    ∃ symTab lo N, Init P A symTab lo N k c (img.init linux) := by
  have st := Sel.link_start asm_laws ha hl linux rfl rfl (by show 3 ≤ 12; decide)
    (by show (0x3ffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  obtain ⟨-, hml, _, hfk, -⟩ := Sel.select_spec hs
  have hpg : linux.pageBits = 12 := rfl
  refine ⟨_, _, _, ⟨st.world, st.wx, st.loaded, st.region, ?_, fun f hf a h => ?_, st.top.symm,
    ?_, ?_, fun fn hfn x hx => ?_, st.size, st.bss, st.below, fun x hx => ?_⟩⟩
  · obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
    exact ⟨f, hf, st.entry f (List.mem_of_getElem? hf) (by rw [hsf.name]; rfl)⟩
  · have := Asm.link_fn_dvd asm_laws (k := 4) (fun _ => Nat.dvd_refl 4) (Nat.dvd_refl 4)
      (by decide) (by decide) ha hl f hf a h
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_mod]
    exact Nat.mod_eq_zero_of_dvd this
  · have := st.lo_page
    rw [hpg] at this
    omega
  · rw [st.words, hpg]
    show 2 ^ 9 * _ % 2 = 0
    omega
  · have h1 := Lin.frameBytes_le (frameModel.words k c) P P.main
    have h2 : P.frameBytes (frameModel.words k c) P.main = fsize (Sel.frameW k c fn.frame) := by
      simp [Lin.Prog.frameBytes, hfn, frameModel, FrameModel.words]
    have h3 : P.stackBytes (frameModel.words k c) = (Lin.needs (frameModel.words k c) P.funs).getD P.main 0 :=
      rfl
    have : P.stackBytes (frameModel.words k c) ≤ 8 * Sel.stackWords _ := st.size
    have := fsize_eq (Sel.frameW k c fn.frame)
    exact st.zero _ (by omega)
  · have hne : loc k x ≠ Reg.sp := loc_ne hk hx (show Free Reg.sp by decide)
    simp only [Image.init, linux, Abi.linux, entryRegs, Regs.get]
    split <;> simp_all

/-- `main`'s entry sequence establishes the relation, because `main`'s register locations start
zero and the loader zeroes its frame words. -/
theorem entry_ok (k c : Nat) (mb : Sel.Flags) (hk : k ≤ 12 ∧ c ≤ 10) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (hsel : select k c P mb = .ok A) (oracle : Oracle)
    (m₀ : State) (cy : Nat) (hI : Init P A symTab lo N k c m₀) :
    ∃ m₁, (Sel.M (A := arch) linux).run oracle (m₀, cy) ((counts k c mb (Live.of P) (farOf k c P mb)).entry P) =
        some (m₁, cy + (counts k c mb (Live.of P) (farOf k c P mb)).entry P) ∧
      (∃ fn f a j, Sel.MatchAt (conv k c mb) P A symTab lo N P.init m₁ fn f a j) ∧
      Sel.RunAll (A := arch) linux oracle (Sel.SpBound (conv k c mb) P lo N) (m₀, cy)
        ((counts k c mb (Live.of P) (farOf k c P mb)).entry P) := by
  obtain ⟨-, hml, _, hk', -⟩ := Sel.select_spec (select_ok hsel)
  obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨f, hf, hsf⟩ := hk' P.main fn hfn
  obtain ⟨f', hf', hσ⟩ := hI.entry
  rw [hf] at hf'; cases hf'
  have hmem : f ∈ A.funs := List.mem_of_getElem? hf
  obtain ⟨a, ha, hen, _⟩ := Sel.fn_code asm_laws hI.loaded hmem hσ
  rw [hσ] at ha; cases ha
  rw [hsf.entry] at hen
  obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hsf.ok
  obtain ⟨W, hW⟩ : ∃ W, Sel.frameW k c fn.frame = W := ⟨_, rfl⟩
  have hWF : W ≤ fn.frame := hW ▸ Sel.frameW_le k c fn.frame
  have hfit : fw W ≤ N := by
    have h1 := Lin.frameBytes_le (frameModel.words k c) P P.main
    simp only [Lin.Prog.frameBytes, hfn] at h1
    have h2 := hI.bound
    simp only [Lin.Prog.stackBytes] at h2
    have : (frameModel.words k c).frame fn.frame = fsize W := by
      simp [FrameModel.words, frameModel, hW]
    rw [fsize_eq] at this; omega
  have hgt := fw_gt W
  have htop := hI.region.top
  have ha4 : m₀.regs.pc % 4 = 0 := hI.aligned f hmem _ hσ
  obtain ⟨ss, hss⟩ : ∃ ss, (if mb.abi then Sel.abiSaveList k P fn else []) = ss := ⟨_, rfl⟩
  have hssk : ∀ x ∈ ss, x < k ∧ x < W := by
    rw [← hss]
    cases hab : mb.abi
    · simp
    · intro x hx
      have hx' : x ∈ Sel.saveList (conv k c mb) P P.main := by
        rw [Sel.saveList_of_saves (conv_saves_abi hab) hfn]; simpa using hx
      have := save_bound hfn hx'; rw [hW] at this; exact this
  obtain ⟨is, code, hr, hen, hcode⟩ := hen
  replace hr : Asm.resolveAt arch (f.refAddr symTab m₀.regs.pc) m₀.regs.pc
      (ops (entryIs (leafRa fn) W ++ saveIs ss)) = some is := by
    rw [← hW, ← hss]; exact hr
  obtain rfl := resolveAt_ops_inv hr
  obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ hen
  obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hcode
  obtain ⟨t₁, hleg, hpc1, hsp1, hra, hw1, hF1, hlow1, hR1, hrest1, hregs1⟩ :=
    run_entryT (oracle := oracle) (cy := cy) (j' := N - fw W) (W := W) (ρ := f.refAddr symTab m₀.regs.pc) (leafRa fn) rfl
      (by rw [hI.sp, Nat.sub_add_cancel hfit]) (by unfold maxFrame at hsm ⊢; omega)
      ⟨entryIs (leafRa fn) W, c₁, resolveAt_ops _ _, he₁, hc₁⟩ rfl ha4 (by omega) hI.region
      (by rw [hI.world]; rfl)
  have hwx1 : t₁.mem.WxorX := hF1.wxorx hI.wx
  obtain ⟨t, hr2, hw2, hg2, -, hR', hF2, hl2, -, hq2⟩ := run_saveIs (oracle := oracle) (j := N - fw W) ss t₁
    (fun x hx => by have := hssk x hx; unfold maxFrame at hsm; omega) hsp1 hR1
    (by rw [hw1, hI.world]; rfl) (by rw [hpc1]; exact aligned_add ha4 (by omega))
  have hc₁l : c₁.length = 4 * (entryIs (leafRa fn) W).length := encodeAll_length he₁
  obtain ⟨hrun2, -, -, hpc2, hall2⟩ := Sel.run_straight (A := arch) (abi := linux) laws
    (cy + (entryIs (leafRa fn) W).length) hwx1 he₂
    (by show t₁.mem.CodeAt t₁.regs.pc c₂
        rw [hpc1, ← hc₁l]
        exact Sel.codeAt_frame hI.wx hF1 _ _ hc₂)
    (fun i hi => straight_plain (plain_saveIs ss i hi)) hr2
  have hsp : t.regs.x Reg.sp = Sel.wa lo (N - fw W) :=
    (x_sp _).trans ((hg2 _).trans ((x_sp _).symm.trans hsp1))
  have hw : t.world = m₀.world := hw2.trans hw1
  have hF := hF1.trans hF2
  have hlow := hlow1.trans hl2
  have hregs : ∀ q, q ≠ Reg.sp → t.regs.get q = m₀.regs.get q := fun q hq => (hg2 q).trans (hregs1 q hq)
  have hrest : ∀ q, q < N → q ≠ N - fw W + W → (∀ x ∈ ss, q ≠ N - fw W + x) →
      Sel.word t.mem lo q = Sel.word m₀.mem lo q := fun q hq h1 h2 =>
    (hq2 q hq h2).trans (hrest1 q hq h1)
  have hj2 : (N - fw W) % 2 = 0 := by
    have := hI.even; have := fw_even W; omega
  have hD0 := Sel.dataOk_init (Sel.select_bss (select_ok hsel)) hI.bss hI.below (C := conv k c mb) (P := P) (lo := lo)
  have hM : Sel.MatchAt (conv k c mb) P A symTab lo N P.init t fn f m₀.regs.pc (N - fw W) := by
    refine ⟨hw.trans hI.world, rfl, ?_, Sel.loaded_frame hI.loaded hI.wx hF, hR', hfn, hf, hσ,
      ⟨ha4, hI.lo16, hj2⟩, Nat.zero_le _, ?_, hsp, ?_, rfl,
      Sel.dataOk_keep (by omega) hD0 hF hlow, hI.aligned, trivial, trivial,
      fun _ _ h => h.elim⟩
    · exact hF.wxorx hI.wx
    · have hpc2' : t.regs.pc = t₁.regs.pc + UInt64.ofNat c₂.length := hpc2
      show t.regs.pc = m₀.regs.pc + UInt64.ofNat (f.labelOff 0)
      rw [hpc2', hpc1, encodeAll_length he₂, Asm.Fn.labelOff, hsf.entry, seqSize_eq]
      simp only [selector, Asm.blocksOff, Nat.add_zero, hW, hss]
      erw [abiEntry_length]
      simp only [saveIs, List.length_map, Nat.mul_add, UInt64.ofNat_add, UInt64.add_assoc]
    · show _ ∧ _
      rw [show Sel.calleeFn P P.init.fn = fn from Sel.calleeFn_eq hfn,
        show Sel.calleeFrame P P.init.fn = fn.frame from Sel.calleeFrame_eq hfn]
      refine ⟨by show N - fw W + fw (Sel.frameW k c fn.frame) = N; rw [hW]; omega,
        fun x hx => ?_⟩
      show (if x < k + c then t.regs.get (loc k x) else _) = 0
      split
      · rename_i hxk
        rw [hregs _ (loc_nesp hk hxk), hI.locs x hxk]
      · rename_i hxk
        have := Sel.slot_lt_frameW (c := c) hx (by simp at hxk; omega)
        rw [hW] at this
        have hz' := hI.zero fn hfn (x - c) (by rw [hW]; omega); rw [hW] at hz'
        show Sel.word t.mem lo (N - fw W + x - c) = 0
        rw [show N - fw W + x - c = N - fw W + (x - c) by omega,
          hrest _ (by omega) (by omega) (fun y hy => by have := hssk y hy; simp at hxk; omega), hz']
  have hcf : (counts k c mb (Live.of P) (farOf k c P mb)).entry P =
      (entryIs (leafRa fn) W).length + (saveIs ss).length := by
    rw [← hss]
    simp only [counts, hfn, Sel.calleeFn_eq hfn, entryIs_length, saveIs, List.length_map]
    cases mb.abi <;> simp
  have sb : ∀ x : State, ∀ i, N - fw W ≤ i → i ≤ N → x.regs.x Reg.sp = Sel.wa lo i →
      Sel.SpBound (conv k c mb) P lo N x := fun x i h1 h2 h3 => Sel.spBound_of_match hM h1 h2 h3
  have L := (⟨hleg.run, hleg.all.mono fun x ⟨i, h1, h2, h3⟩ => sb x i h1 (by omega) h3⟩ :
      Sel.Leg (A := arch) linux oracle (Sel.SpBound (conv k c mb) P lo N) m₀ cy (entryIs (leafRa fn) W).length t₁).trans
    (⟨hrun2, hall2.mono fun x hx => sb x _ (Nat.le_refl _) (by omega) (hx.trans hsp1)⟩ :
      Sel.Leg (A := arch) linux oracle (Sel.SpBound (conv k c mb) P lo N) t₁ (cy + (entryIs (leafRa fn) W).length) _ t)
  rw [hcf]
  exact ⟨t, L.run, ⟨_, _, _, _, hM⟩, L.all⟩

end Millipede.RV64.Select
