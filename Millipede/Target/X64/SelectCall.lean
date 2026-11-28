module

public import Millipede.Target.X64.AbiLaws
public import Millipede.RegAlloc.Live

@[expose] public section

/-!
# The x64 cases and the loader's start

This module assembles the cases of one Lin step for the x64 selector with `k ≤ 6` preserved and
`c ≤ 6` caller-saved register locations into the package of laws that the shared simulation
needs. The `call` and `ret` cases are the shared ones, proved from x64's call operations and
their laws, `calls_laws` or, under the standard convention, `abiOps_laws`. The loader starts
`main` from the state `Init` describes, and `sim_entry` runs `main`'s entry from it to a related
state.

The main declarations are `cases`, the loader's start state `Init`, `sim_entry`, the package
`pkg k` and `pkg_laws`.
-/

namespace Millipede.X64

open Flat (Operand BinOp)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

open Sel

theorem frameBytes_eq {k c : Nat} {P : Lin.Prog} {g : Nat} {gf : Lin.Fn} (h : P.funs[g]? = some gf) :
    P.frameBytes (φ.words k c) g = 8 * (Sel.frameW k c gf.frame + 1) := by
  simp [Lin.Prog.frameBytes, h, φ, FrameModel.words]

/-! ## One Lin step -/

section Sim
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {σ : String → Option UInt64} {lo N : Nat}

/-- A state whose `rsp` is at a stack word of the running frame or above it, up to the top,
satisfies the stack bound. -/
theorem spBound_of_match' {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch}
    {a : UInt64} {j : Nat} (hM : MatchAt k c mb {} P A σ lo N s m fn f a j) {x : State}
    (h : SpIn lo N j x) : Sel.SpBound (conv k c mb) P lo N x :=
  let ⟨_, h1, h2, h3⟩ := h
  Sel.spBound_of_match hM h1 h2 h3

theorem selInstr_ext {P : Lin.Prog} {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool}
    {x : Nat} {args : List Flat.ExtArg} {b : List SI} {d : List (String × List UInt8)}
    {lvo : Option RegAlloc.LiveSets}
    (h : (selector k c mb lvo).instr P i pc fn (.ext sym nr x args) = .ok (b, d)) :
    Sel.ExtShape sym nr args := by
  simp only [selector, selInstr] at h
  split at h
  · exact Or.inl ⟨_, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, rfl⟩)))
  · cases h

/-- x64's cases of one Lin step with `k ≤ 6` register locations, one for each kind of Lin
instruction. -/
theorem cases (hk : KC k c) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (conv k c mb).φ ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb) P A σ lo N (RegAlloc.Live.flex P)
      ((counts k c mb (RegAlloc.Live.of P)).ins P) (selector k c mb (RegAlloc.Live.of P) (P := P)) where
  mov := ((Ops.sim_mov (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel) hwf).at _).of_eq
    fun _ _ _ _ ⟨_, _, h⟩ => by rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl
  bin := ((Ops.sim_bin (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  load := ((Ops.sim_load (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel))
    (selOps_memLaws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel) hwf).step.at
    _).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  store := ((Ops.sim_store (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel))
    (selOps_memLaws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel) hwf).step.at
    _).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  jmp := (brOps_laws (lvo := RegAlloc.Live.of P)).sim_jmp
    (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel)
    hwf _
  jz := (brOps_laws (lvo := RegAlloc.Live.of P)).sim_cmp
    (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel)
    hwf _ fun _ ⟨o, l, h⟩ => ⟨_, l, h ▸ Ops.cmpAs_jz (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩
  jcmp := (brOps_laws (lvo := RegAlloc.Live.of P)).sim_jcmp
    (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) asmLaws laws (select_ok hsel)
    hwf _
  call := by
    cases ha : mb.abi
    · exact (calls_laws (base_of_select hsel) ha).sim_call
        (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws
        (select_ok hsel) hwf hB
    · have h := abiArgs_of_select hsel ha
      simp only [abiArgs, Bool.and_eq_true] at h
      exact (abiOps_laws ha).sim_call
        (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws
        (select_ok hsel) hwf hB h.1 (Sel.AbiOps.argsCover_of h.2)
  ret := by
    cases ha : mb.abi
    · exact (calls_laws (base_of_select hsel) ha).sim_ret
        (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws
        (select_ok hsel) hwf (clob_of_select hsel)
    · exact (abiOps_laws ha).sim_ret
        (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws
        (select_ok hsel) hwf (clob_of_select hsel)
  exit := ((Ops.sim_exit (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws (select_ok hsel)
    hwf).step.at _).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  write := ((Ops.sim_write (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws (select_ok hsel)
    hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, h⟩ => by subst h; rfl
  writeMem := ((Ops.sim_writeMem (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws
    (select_ok hsel) hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  read := ((Ops.sim_read (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws (select_ok hsel)
    hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  readMem := ((Ops.sim_readMem (selOps_laws (lvo := RegAlloc.Live.of P) hk (base_of_select hsel)) (selOps_ext hk) asmLaws laws
    (select_ok hsel) hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  tick _ _ _ _ := ⟨by simp [counts, instrs, selInstr], fun _ _ _ _ h => by
    simp only [selector, selInstr] at h; cases h; rfl⟩
  ext _ _ _ _ _ _ _ _ _ h := selInstr_ext h

end Sim

/-! ## The forward simulation -/

section Sim
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {σ : String → Option UInt64} {lo N : Nat}

/-- The state the loader must provide, for `k` preserved and `c` caller-saved register
locations. The program is loaded under `σ` in W^X memory, with a stack region of `N` words below
`wa lo N` whose top words, `main`'s frame, read as zero and which has room for the static stack
bound. `rip` is at `main`'s symbol, `rsp` at the top of the
region, the world is empty and the location registers are zero, since Linux and the loader
model start every register but `rsp` at zero. -/
structure Init (k c : Nat) (P : Lin.Prog) (A : Asm.Prog arch) (σ : String → Option UInt64)
    (lo N : Nat) (m₀ : State) : Prop where
  world : m₀.world = World.init
  wx : m₀.mem.WxorX
  loaded : A.Loaded σ m₀.mem
  region : Region m₀.mem lo N
  entry : ∃ f, A.funs[P.main]? = some f ∧ σ f.name = some m₀.regs.rip
  sp : m₀.regs.gpr .rsp = wa lo N
  zero : ∀ fn, P.funs[P.main]? = some fn → ∀ x, x < Sel.frameW k c fn.frame →
    load64 m₀.mem (wa lo (N - Sel.frameW k c fn.frame + x)) = some 0
  bound : P.stackBytes (φ.words k c) ≤ 8 * N
  /-- The program's zero-initialised writable regions, such as the data region `mp_mem`, are in
  place, readable, writable and zero. -/
  bss : A.BssAt σ m₀.mem
  /-- Those regions lie below the stack region. -/
  below : ∀ b ∈ A.bss, ∀ D, σ b.1 = some D → D.toNat + b.2 ≤ lo
  /-- Every register but `rsp` is zero. -/
  regs0 : ∀ r, r ≠ .rsp → m₀.regs.gpr r = 0

/-- A function's entry is `sub rsp, 8F` followed, under the standard convention, by the stores of
its save set. -/
theorem selector_entry (lvo : Option RegAlloc.LiveSets) (pl : Plat) (ms : String) (fn : Lin.Fn) :
    (selector k c mb lvo pl ms P).entry fn =
      abiEntry (Sel.frameW k c fn.frame) (if mb.abi then abiSaveList k P fn else []) := by
  cases h : mb.abi <;> simp [selector, h, calls, abiEntry]

/-- From the loaded state, `main`'s entry, `sub rsp, 8F` and under the standard convention the
stores of its save set, runs to a state related to the initial Lin state `P.init`. -/
theorem sim_entry (hsel : select k c P mb = .ok A) {ω : Oracle} {m₀ : State}
    (hI : Init k c P A σ lo N m₀) (cy : Nat) :
    ∃ m₁ fn f a j, M.run ω (m₀, cy) ((counts k c mb (RegAlloc.Live.of P)).entry P) =
        some (m₁, cy + (counts k c mb (RegAlloc.Live.of P)).entry P) ∧
      MatchAt k c mb {} P A σ lo N P.init m₁ fn f a j ∧
      RunAll ω (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨ x.regs.gpr .rsp = m₁.regs.gpr .rsp)
        (m₀, cy) ((counts k c mb (RegAlloc.Live.of P)).entry P) := by
  obtain ⟨hmain, hml, _, hk, -⟩ := Sel.select_spec (select_ok hsel)
  obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨f, hf, hsf⟩ := hk P.main fn hfn
  obtain ⟨f', hf', hσ⟩ := hI.entry
  rw [hf] at hf'; cases hf'
  obtain ⟨a, ha, hentry, _⟩ := Sel.fn_code asmLaws hI.loaded (List.mem_of_getElem? hf)
  rw [hσ] at ha; cases ha
  have hok := (fnOk_iff.1 hsf.ok).1
  obtain ⟨W, hW⟩ : ∃ W, Sel.frameW k c fn.frame = W := ⟨_, rfl⟩
  have hWF : W ≤ fn.frame := hW ▸ Sel.frameW_le k c fn.frame
  have hroom : W + 1 ≤ N := by
    have h1 := Lin.frameBytes_le (φ.words k c) P P.main
    rw [frameBytes_eq hfn] at h1
    have h2 := hI.bound
    simp only [Lin.Prog.stackBytes] at h2
    omega
  obtain ⟨ss, hss⟩ : ∃ ss, (if mb.abi then abiSaveList k P fn else []) = ss := ⟨_, rfl⟩
  have hcnt : (counts k c mb (RegAlloc.Live.of P)).entry P = 1 + ss.length := by
    rw [← hss]; cases h : mb.abi <;> simp [counts, h, hfn]
  have hb : ∀ x ∈ ss, x < k ∧ x < W := by
    rw [← hss]; cases h : mb.abi
    · simp
    · intro x hx
      simp only [ite_true] at hx
      rw [← saveList_abi (pl := {}) h hfn] at hx
      exact hW ▸ save_bound hfn hx
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hentry
  rw [hsf.entry, selector_entry, hW, hss, abiEntry_eq] at he
  obtain rfl := resolveAt_ops_inv he
  rw [List.flatMap_cons] at hecode
  obtain ⟨hcs, hcr⟩ := codeAt_append _ _ _ _ hecode
  have h31 : 8 * W < 2 ^ 31 := by omega
  obtain ⟨m₂, e1, hmem, hw, hsp1, hrip2⟩ := exec_subSp (trap := linux.trap ω) (G := W)
    (n := (encode (Instr.aluRI .sub .rsp (UInt32.ofNat (8 * W)))).length) hI.sp
    h31 (by omega)
  have hst := step_exec (c := cy) (by rw [hI.world]; rfl) hcs e1
  have hsp : m₂.regs.gpr .rsp = wa lo (N - W) := hsp1
  have hregs : ∀ x, m₂.regs.gpr (loc k x) = 0 := fun x => by
    rw [exec_gpr (by nofun) e1 _ (by simp only [Instr.writes, Alu.writes]; exact fun h => loc_ne_rsp k x (List.mem_singleton.1 h))]
    exact hI.regs0 _ (loc_ne_rsp k x)
  obtain ⟨m₃, hr3, hw3, hg3, hR3, -, hl3, -, hq3⟩ := run_saveStores (ω := ω) (lo := lo) (N := N) (j := N - W) ss m₂
    (fun x hx => by have := hb x hx; exact ⟨by omega, by omega⟩) hsp (by rw [hmem]; exact hI.region)
    (by rw [hw, hI.world]; rfl)
  obtain ⟨hrun3, hF3, hwx3, hrip3, hall3⟩ := run_straight (ω := ω) (cy + 1)
    (by rw [hmem]; exact hI.wx) (by rw [hrip2, hmem]; exact hcr)
    (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩) hr3
  have hsp3 : m₃.regs.gpr .rsp = m₂.regs.gpr .rsp := by rw [hg3]
  have L1 : Sel.Leg (A := arch) linux ω (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) m₀ cy 1 m₂ :=
    Sel.Leg.one hst (Or.inl rfl) (Or.inr hsp3.symm)
  have L2 : Sel.Leg (A := arch) linux ω (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) m₂ (cy + 1) (ss.map fun x => Instr.store (slotMem x) (preg x)).length m₃ :=
    ⟨hrun3, hall3.mono fun x hx => Or.inr (hx.trans hsp3.symm)⟩
  have L := L1.trans L2
  rw [List.length_map, ← hcnt] at L
  have hF0 : Memory.Frame m₀.mem m₃.mem := by rw [← hmem]; exact hF3
  have hl0 : LowSame lo m₀.mem m₃.mem := by rw [← hmem]; exact hl3
  refine ⟨m₃, fn, f, m₀.regs.rip, N - W, L.run, ?_, L.all⟩
  refine ⟨hw3.trans (hw.trans hI.world), rfl, hwx3, loaded_frame hI.loaded hI.wx hF0, hR3, hfn, hf,
    hσ, trivial, Nat.zero_le _, ?_, show m₃.regs.gpr .rsp = _ by rw [hsp3]; exact hsp, ?_, ?_, rfl,
    dataOk_keep (by have := hI.region.top; omega)
      (dataOk_init (Sel.select_bss (select_ok hsel)) hI.bss hI.below) hF0 hl0,
    fun _ _ _ _ => trivial, trivial, trivial, fun _ _ h => h.elim⟩
  · show m₃.regs.rip = m₀.regs.rip + UInt64.ofNat (f.labelOff 0)
    rw [hrip3, hrip2]
    simp only [Asm.Fn.labelOff, hsf.entry, Asm.blocksOff, Nat.add_zero, selector_entry, hW, hss,
      abiEntry_eq, seqSize_ops, List.flatMap_cons, List.length_append, UInt64.ofNat_add,
      UInt64.add_assoc]
  · show Frames (conv k c mb) P A σ lo N m₃.mem P.main Flat.Frame.zero [] (N - W) _
    refine ⟨show N - W + Sel.frameW k c (calleeFrame P P.main) = N by
      rw [calleeFrame_eq hfn, hW]; omega, fun x hx => ?_⟩
    rw [calleeFrame_eq hfn] at hx
    show (if x < k + c then m₃.regs.gpr (loc k x) else _) = 0
    split
    · rw [hg3]; exact hregs x
    · have hx' : x - c < W := hW ▸ Sel.slot_lt_frameW hx (by omega)
      rw [conv_c, show N - W + x - c = N - W + (x - c) by omega,
        hq3 _ (by omega) (fun y hy => by have := hb y hy; omega), hmem]
      have hz := hI.zero fn hfn (x - c) (hW ▸ hx'); rw [hW] at hz
      exact word_eq_of_load hI.region (by omega) hz
  · show 8 * (N - W) + Lin.State.depth (φ.words k c) P P.init = 8 * N + 8
    simp only [Lin.State.depth, Lin.Prog.init, List.map_nil, List.sum_nil, frameBytes_eq hfn, hW]
    omega

/-- x64's package for the shared simulation. Related states satisfy `MatchAt`, the loader
provides `Init`, the stack pointer stays within `P.stackBytes φ` of the top, and a Lin step takes
`instrs` machine instructions. -/
abbrev pkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch) (σ : String → Option UInt64) (lo N : Nat) :
    Sel.SimPkg (A := arch) linux P :=
  Sel.pkg linux (conv k c mb) P A σ lo N (RegAlloc.Live.flex P) (Init k c P A σ lo N)
    (counts k c mb (RegAlloc.Live.of P))

/-- x64's package satisfies the laws of the shared simulation, so the shared soundness, stack
and cost theorems hold for x64. -/
theorem pkg_laws (hk : KC k c) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (φ.words k c) ≤ 8 * N) : (pkg k c mb P A σ lo N).Laws :=
  Sel.pkg_laws asmLaws (select_ok hsel) hwf (cases hk hsel hwf hB) (fun _ hI => hI.world)
    (fun m₀ hI => by show (wa lo N - m₀.regs.gpr .rsp).toNat ≤ _; rw [hI.sp]; simp)
    (by simp only [counts]; split <;> omega)
    fun ω m₀ cy hI => by
      obtain ⟨m₁, fn, f, a, j, hst, hM, hall⟩ := sim_entry hsel hI cy
      refine ⟨m₁, hst, ⟨fn, f, a, j, hM⟩, ?_⟩
      exact hall.mono fun x hx => hx.elim
        (fun h => show (wa lo N - x.regs.gpr .rsp).toNat ≤ _ by rw [h, hI.sp]; simp)
        (fun h => spBound_of_match' hM ⟨j, Nat.le_refl _, (matchAt_room hM).1, h.trans hM.sp⟩)

/-- Lin runs at the address of `mp_mem`, which the loader puts below the stack region and so below
`2^47`, and `lower` accepts only programs of fewer than `2^47` bytes, so the data region ends below
`2^64`. -/
theorem pkg_fits (hsel : select k c P mb = .ok A) {m₀ : State} (hI : Init k c P A σ lo N m₀)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) :
    (pkg k c mb P A σ lo N).D.toNat + p.memBytes < UInt64.size := by
  have h47 := Flat.lower_memBytes47 hl
  have htop := hI.region.top
  rw [Sel.pkg_D, Sel.Conv.base]
  simp only [conv_absData, ite_true]
  cases hD : σ Sel.memSym with
  | none => simp only [Option.getD_none, UInt64.toNat_zero]; show _ < 2 ^ 64; omega
  | some D =>
    have := hI.below _ (by rw [Sel.select_bss (select_ok hsel)]; exact List.mem_cons_self) D hD
    simp only [Option.getD_some]; show _ < 2 ^ 64; omega

end Sim

end Millipede.X64
