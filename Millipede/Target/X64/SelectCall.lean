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
    P.frameBytes (frameModel.words k c) g = 8 * (Sel.frameW k c gf.frame + 2) := by
  simp [Lin.Prog.frameBytes, h, frameModel, FrameModel.words]

/-! ## One Lin step -/

section Sim
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}

/-- A state whose `rsp` is at a stack word of the running frame or above it, up to the top,
satisfies the stack bound. -/
theorem spBound_of_match' {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch}
    {a : UInt64} {j : Nat} (hM : MatchAt (bt := .main) (lf := .of) k c mb {} P A symTab lo N s m fn f a j) {x : State}
    (h : SpIn lo N j x) : Sel.SpBound (conv k c mb) P lo N x :=
  let ⟨_, h1, h2, h3⟩ := h
  Sel.spBound_of_match hM h1 h2 h3

/-- An extern call the selector accepts is a system call of one of the five shapes, or a call of a
C function on a platform that accepts them. -/
theorem selInstr_extC {P : Lin.Prog} {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool}
    {x : Nat} {args : List Flat.ExtArg} {cs : Option Nat} {b : List SI}
    {d : List (String × List UInt8)} {lvo : Option RegAlloc.LiveSets} {pl : Plat} {ms : String}
    {Ps : Lin.Prog}
    (h : (selector k c mb lvo pl ms Ps).instr P i pc fn (.ext sym nr x args cs) = .ok (b, d)) :
    (cs = none ∧ Sel.ExtShape sym nr args) ∨ (pl.cCalls = true ∧ cs.isSome = true) := by
  cases cs with
  | some _ =>
    cases hc : pl.cCalls
    · simp [selector, selInstr, hc] at h
    · exact .inr ⟨rfl, rfl⟩
  | none =>
  refine .inl ⟨rfl, ?_⟩
  simp only [selector, selInstr] at h
  split at h
  · exact Or.inl ⟨_, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, rfl⟩)))
  · cases h

/-- On a platform that refuses calls of C functions, every extern call the selector accepts is a
system call of one of the five shapes. -/
theorem selInstr_ext {P : Lin.Prog} {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool}
    {x : Nat} {args : List Flat.ExtArg} {cs : Option Nat} {b : List SI}
    {d : List (String × List UInt8)} {lvo : Option RegAlloc.LiveSets} {pl : Plat} {ms : String}
    {Ps : Lin.Prog} (hc : pl.cCalls = false)
    (h : (selector k c mb lvo pl ms Ps).instr P i pc fn (.ext sym nr x args cs) = .ok (b, d)) :
    cs = none ∧ Sel.ExtShape sym nr args := by
  rcases selInstr_extC h with h | ⟨h, -⟩
  · exact h
  · rw [hc] at h; cases h

/-- x64's cases of one Lin step with `k ≤ 6` register locations on a platform `pl` whose
system-call code satisfies `PlatOk`, when the stack region has room for the program's stack bound and
the window of the system-call code below it. The cases cover calls of C functions only as steps to
leave out, on a platform that accepts them. -/
theorem casesP {pl : Plat} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn} (hk : KC k c) (hpl : PlatOk pl)
    (hsel : SelectedWith k c mb lf P A pl)
    (hwf : P.Wf) (hB : (conv k c mb pl bt lf).need P + pl.sysWin ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb pl bt lf) P A symTab lo N ((conv k c mb pl bt lf).flex P)
      ((counts k c mb (lf.live P) pl).ins P)
      (selector k c mb (lf.live P) pl (Sel.fnSym P.main) P) pl.cCalls where
  mov := ((Ops.sim_mov (selOps_laws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel hwf).at _).of_eq
    fun _ _ _ _ ⟨_, _, h⟩ => by rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl
  bin := ((Ops.sim_bin (selOps_laws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel hwf
    hsel.clobOk).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  load := ((Ops.sim_load (selOps_laws (lvo := lf.live P) hk hsel.base)
    (selOps_memLaws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel hwf).step.at
    _).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  store := ((Ops.sim_store (selOps_laws (lvo := lf.live P) hk hsel.base)
    (selOps_memLaws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel hwf).step.at
    _).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  jmp := (brOps_laws (lvo := lf.live P)).sim_jmp
    (selOps_laws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel
    hwf _
  jz := (brOps_laws (lvo := lf.live P)).sim_cmp
    (selOps_laws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel
    hwf _ fun _ ⟨o, l, h⟩ => ⟨_, l, h ▸ Ops.cmpAs_jz (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩
  jcmp := (brOps_laws (lvo := lf.live P)).sim_jcmp
    (selOps_laws (lvo := lf.live P) hk hsel.base) asmLaws laws hsel.sel
    hwf _
  call := by
    have hB' : (conv k c mb pl bt lf).need P ≤ 8 * N := by omega
    cases ha : mb.abi
    · exact (calls_laws hsel.base ha).sim_call
        (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws
        hsel.sel hwf hB'
    · have h := hsel.args ha
      simp only [abiArgs, Bool.and_eq_true] at h
      exact (abiOps_laws ha).sim_call
        (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws
        hsel.sel hwf hB' h.1 (Sel.AbiOps.argsCover_of h.2)
  ret := by
    cases ha : mb.abi
    · exact (calls_laws hsel.base ha).sim_ret
        (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws
        hsel.sel hwf hsel.clobOk
    · exact (abiOps_laws ha).sim_ret
        (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws
        hsel.sel hwf hsel.clobOk
  exit := ((Ops.sim_exit (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws hsel.sel
    hwf).stepW (fun _ h => h) (Nat.le_refl _) (.inr hB)).at _ |>.of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  write := ((Ops.sim_write (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws hsel.sel
    hwf hsel.clobOk).stepAtW (fun _ h => h) (Nat.le_refl _) (.inr hB)).of_eq fun _ _ _ _ ⟨_, _, _, h⟩ => by subst h; rfl
  writeMem := ((Ops.sim_writeMem (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws
    hsel.sel hwf hsel.clobOk).stepAtW (fun _ h => h) (Nat.le_refl _) (.inr hB)).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  read := ((Ops.sim_read (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws hsel.sel
    hwf hsel.clobOk).stepAtW (fun _ h => h) (Nat.le_refl _) (.inr hB)).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  readMem := ((Ops.sim_readMem (selOps_laws (lvo := lf.live P) hk hsel.base) (selOps_extP hk hpl) asmLaws laws
    hsel.sel hwf hsel.clobOk).stepAtW (fun _ h => h) (Nat.le_refl _) (.inr hB)).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  tick _ _ _ _ := ⟨by simp [counts, instrs, selInstr], fun _ _ _ _ h => by
    simp only [selector, selInstr] at h; cases h; rfl⟩
  ext _ _ _ _ _ _ _ _ _ _ h := selInstr_extC h

/-- x64's cases of one Lin step with `k ≤ 6` register locations on Linux. -/
theorem cases (hk : KC k c) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (conv k c mb).frameModel ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb) P A symTab lo N (RegAlloc.Live.flex P)
      ((counts k c mb (RegAlloc.Live.of P)).ins P) (selector k c mb (RegAlloc.Live.of P) (P := P)) :=
  casesP hk platOk_linux (.of_select hsel) hwf hB

end Sim

/-! ## The forward simulation -/

section Sim
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}

/-- The state the loader must provide, for `k` preserved and `c` caller-saved register locations.
The program is loaded under `symTab` in W^X memory, with a stack region of `N` words below `wa lo N`
whose top words, `main`'s frame and one word more, read as zero and which has room for the static
stack bound. `rip` is at `main`'s symbol, `rsp` at the top of the region, the world is empty and the
location registers are zero, since Linux and the loader model start every register but `rsp` at
zero. -/
structure Init (k c : Nat) (P : Lin.Prog) (A : Asm.Prog arch) (symTab : String → Option UInt64)
    (lo N : Nat) (m₀ : State) : Prop where
  world : m₀.world = World.init
  wx : m₀.mem.WxorX
  loaded : A.Loaded symTab m₀.mem
  region : Region m₀.mem lo N
  entry : ∃ f, A.funs[P.main]? = some f ∧ symTab f.name = some m₀.regs.rip
  sp : m₀.regs.gpr .rsp = wa lo N
  zero : ∀ fn, P.funs[P.main]? = some fn → ∀ x, x < Sel.frameW k c fn.frame + 1 →
    load64 m₀.mem (wa lo (N - (Sel.frameW k c fn.frame + 1) + x)) = some 0
  bound : P.stackBytes (frameModel.words k c) ≤ 8 * N
  /-- The program's zero-initialised writable regions, such as the data region `mp_mem`, are in
  place, readable, writable and zero. -/
  bss : A.BssAt symTab m₀.mem
  /-- Those regions lie below the stack region. -/
  below : ∀ b ∈ A.bss, ∀ D, symTab b.1 = some D → D.toNat + b.2 ≤ lo
  /-- Every register but `rsp` is zero. -/
  regs0 : ∀ r, r ≠ .rsp → m₀.regs.gpr r = 0

/-- The start state on a platform `pl`: `Init`, the memory invariant of `pl` and the bytes that
its system calls write besides their own below every stack word, outside the data region and
writable. -/
def InitP (pl : Plat) (k c : Nat) (P : Lin.Prog) (A : Asm.Prog arch) (symTab : String → Option UInt64)
    (lo N : Nat) (m : State) : Prop :=
  Init k c P A symTab lo N m ∧ pl.sys symTab m.mem ∧ ∀ i y, pl.scr symTab lo (Sel.wa lo i) y → y.toNat < lo + 8 * i ∧
    (∀ D, symTab Sel.memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
    m.mem.writable y = true

/-- The adjustment of `rsp` at a function's entry: `sub rsp, 8W` for its frame of `W` words, which
the standard convention omits when `W = 0`. -/
def entrySub (k c : Nat) (mb : Sel.Flags) (fn : Lin.Fn) : List Instr :=
  if mb.abi then adjSp .sub (fwX k c mb fn) else [.aluRI .sub .rsp (UInt32.ofNat (8 * fwX k c mb fn))]

theorem entrySub_cases (k c : Nat) (mb : Sel.Flags) (fn : Lin.Fn) :
    (entrySub k c mb fn = [] ∧ fwX k c mb fn = 0) ∨
      entrySub k c mb fn = [.aluRI .sub .rsp (UInt32.ofNat (8 * fwX k c mb fn))] := by
  unfold entrySub; split
  · exact adjSp_cases .sub _
  · exact Or.inr rfl

/-- A function's entry is `entrySub` followed, under the standard convention, by the stores of
its save set. -/
theorem selector_entry (lvo : Option RegAlloc.LiveSets) (pl : Plat) (ms : String) {fn : Lin.Fn}
    (hc : fn.code ≠ []) :
    (selector k c mb lvo pl ms P).entry fn = ops (entrySub k c mb fn ++
      (if mb.abi then Sel.abiSaveList k P fn else []).map fun x => .store (slotMem x) (preg x)) := by
  cases h : mb.abi <;> simp [selector, h, hc, calls, abiEntry, entrySub, fwX, ops]

/-- A function's frame under the chosen convention holds its whole slot frame, unless the
function is frameless and all its locations are registers. -/
theorem frameW_le_fwX (fn : Lin.Fn) :
    Sel.frameW k c fn.frame ≤ fwX k c mb fn ∨ fn.frame ≤ k + c := by
  unfold fwX; split
  · rcases abiW_cases k c fn with h | h
    · exact Or.inr (frameless_frame h.2)
    · exact Or.inl h.1
  · exact Or.inl (Nat.le_refl _)

/-- The stack region of the initial state has room for `main`'s frame and the return address
word above it. -/
theorem main_room {pl : Plat} {m₀ : State} (hIP : InitP pl k c P A symTab lo N m₀)
    {fn : Lin.Fn} (hfn : P.funs[P.main]? = some fn) : fwX k c mb fn + 1 ≤ N := by
  have h1 := Lin.frameBytes_le (frameModel.words k c) P P.main
  rw [frameBytes_eq hfn] at h1
  have h2 := hIP.1.bound
  simp only [Lin.Prog.stackBytes] at h2
  have := fwX_le k c mb fn
  omega

/-- From the loaded state, `main`'s entry, `sub rsp, 8F` and under the standard convention the
stores of its save set, runs to a state related to the initial Lin state `P.init`. The selection
reads any live sets `lf` that the checker accepts, and `main` has code. -/
theorem sim_entryW {pl : Plat} {lf : RegAlloc.LiveFn} (hsel : SelectedWith k c mb lf P A pl)
    (hcm : Sel.HasCode P P.main) {oracle : Oracle} {m₀ : State}
    (hIP : InitP pl k c P A symTab lo N m₀) (cy : Nat) :
    ∃ m₁ fn f a j, M.run oracle (m₀, cy) ((counts k c mb (lf.live P) pl).entry P) =
        some (m₁, cy + (counts k c mb (lf.live P) pl).entry P) ∧
      MatchAt (bt := .main) (lf := lf) k c mb pl P A symTab lo N P.init m₁ fn f a j ∧
      RunAll oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨ x.regs.gpr .rsp = m₁.regs.gpr .rsp)
        (m₀, cy) ((counts k c mb (lf.live P) pl).entry P) := by
  have hI := hIP.1
  obtain ⟨hmain, hml, _, hk, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨f, hf, hsf⟩ := hk P.main fn hfn
  obtain ⟨f', hf', hσ⟩ := hI.entry
  rw [hf] at hf'; cases hf'
  obtain ⟨a, ha, hentry, _⟩ := Sel.fn_code asmLaws hI.loaded (List.mem_of_getElem? hf) hσ
  rw [hσ] at ha; cases ha
  have hok := (fnOk_iff.1 hsf.ok).1
  obtain ⟨W, hW⟩ : ∃ W, fwX k c mb fn = W := ⟨_, rfl⟩
  have hWle : W ≤ Sel.frameW k c fn.frame + 1 := hW ▸ fwX_le k c mb fn
  have hWF : W ≤ fn.frame + 1 := by have := Sel.frameW_le k c fn.frame; omega
  have hWc : Sel.frameW k c fn.frame ≤ W ∨ fn.frame ≤ k + c := hW ▸ frameW_le_fwX (mb := mb) fn
  have hroom : W + 1 ≤ N := hW ▸ main_room (mb := mb) hIP hfn
  obtain ⟨ss, hss⟩ : ∃ ss, (if mb.abi then Sel.abiSaveList k P fn else []) = ss := ⟨_, rfl⟩
  have hcnt : (counts k c mb (lf.live P)).entry P = (entrySub k c mb fn).length + ss.length := by
    rw [← hss]; cases h : mb.abi <;> simp [counts, h, hfn, entrySub, abiEntry, fwX, ops]
  have hb : ∀ x ∈ ss, x < k ∧ x < W := by
    rw [← hss]; cases h : mb.abi
    · simp
    · intro x hx
      simp only [ite_true] at hx
      rw [← saveList_abi (pl := pl) (bt := .main) (lf := lf) h hfn] at hx
      exact hW ▸ save_bound hfn hx
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hentry
  have hcode := hcm fn hfn
  rw [hsf.entry, selector_entry _ _ _ hcode, hss] at he
  obtain rfl := resolveAt_ops_inv he
  rw [List.flatMap_append] at hecode
  obtain ⟨hcs, hcr⟩ := codeAt_append _ _ _ _ hecode
  have h31 : 8 * W < 2 ^ 31 := by omega
  obtain ⟨m₂, L1, hmem, hw, hsp, hg2, hrip2⟩ := run_subSp (oracle := oracle) (cy := cy) (j := N - W)
    (hW ▸ entrySub_cases k c mb fn) (by rw [hI.sp, Nat.sub_add_cancel (by omega)]) h31 hcs
    (by rw [hI.world]; rfl)
  have hregs : ∀ x, m₂.regs.gpr (loc k x) = 0 := fun x => by
    rw [hg2 _ (loc_ne_rsp k x)]
    exact hI.regs0 _ (loc_ne_rsp k x)
  obtain ⟨m₃, hr3, hw3, hg3, hR3, -, hl3, -, hq3⟩ := run_saveStores (oracle := oracle) (lo := lo) (N := N) (j := N - W) ss m₂
    (fun x hx => by have := hb x hx; exact ⟨by omega, by omega⟩) hsp (by rw [hmem]; exact hI.region)
    (by rw [hw, hI.world]; rfl)
  obtain ⟨hrun3, hF3, hwx3, hrip3, hall3⟩ := run_straight (oracle := oracle) (cy + (entrySub k c mb fn).length)
    (by rw [hmem]; exact hI.wx) (by rw [hrip2, hmem]; exact hcr)
    (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩) hr3
  have hsp3 : m₃.regs.gpr .rsp = m₂.regs.gpr .rsp := by rw [hg3]
  have L1' : Sel.Leg (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) m₀ cy (entrySub k c mb fn).length m₂ :=
    L1.mono fun x hx => hx.imp (fun h => h.trans (by rw [hI.sp, Nat.sub_add_cancel (by omega)]))
      (fun h => h.trans (hsp3.trans hsp).symm)
  have L2 : Sel.Leg (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) m₂ (cy + (entrySub k c mb fn).length)
      (ss.map fun x => Instr.store (slotMem x) (preg x)).length m₃ :=
    ⟨hrun3, hall3.mono fun x hx => Or.inr (hx.trans hsp3.symm)⟩
  have L := L1'.trans L2
  rw [List.length_map, ← hcnt] at L
  have hF0 : Memory.Frame m₀.mem m₃.mem := by rw [← hmem]; exact hF3
  have hl0 : LowSame lo m₀.mem m₃.mem := by rw [← hmem]; exact hl3
  refine ⟨m₃, fn, f, m₀.regs.rip, N - W, L.run, ?_, L.all⟩
  refine ⟨hw3.trans (hw.trans hI.world), rfl, hwx3, loaded_frame hI.loaded hI.wx hF0, hR3, hfn, hf,
    hσ, trivial, Nat.zero_le _, ?_, show m₃.regs.gpr .rsp = _ by rw [hsp3]; exact hsp, ?_, rfl,
    dataOk_keep (by have := hI.region.top; omega)
      (dataOk_init_mem (by rw [Sel.select_bss hsel.sel]; exact List.mem_cons_self) hI.bss
        hI.below) hF0 hl0,
    fun _ _ _ _ => trivial, trivial, pl.sys_frame _ _ _ hIP.2.1 hF0, ?_⟩
  · show m₃.regs.rip = m₀.regs.rip + UInt64.ofNat (f.labelOff 0)
    rw [hrip3, hrip2]
    simp only [Asm.Fn.labelOff, hsf.entry, Asm.blocksOff, Nat.add_zero, selector_entry _ _ _ hcode, hss,
      seqSize_ops, List.flatMap_append, List.length_append, UInt64.ofNat_add, UInt64.add_assoc]
  · show Frames (conv k c mb pl .main lf) P A symTab lo N m₃.mem P.main Flat.Frame.zero [] (N - W) _ _
    refine ⟨show N - W + fwX k c mb (calleeFn P P.main) = N by
      rw [calleeFn_eq hfn, hW]; omega, fun x hx => ?_⟩
    rw [calleeFrame_eq hfn] at hx
    show (if x < k + c then m₃.regs.gpr (loc k x) else _) = 0
    split
    · rw [hg3]; exact hregs x
    · have hWe : Sel.frameW k c fn.frame ≤ W := hWc.resolve_right (by omega)
      have hx0 : x - c < Sel.frameW k c fn.frame := Sel.slot_lt_frameW hx (by omega)
      have hx' : x - c < W := by omega
      rw [conv_c, show N - W + x - c = N - W + (x - c) by omega,
        hq3 _ (by omega) (fun y hy => by have := hb y hy; omega), hmem]
      have hz := hI.zero fn hfn (Sel.frameW k c fn.frame + 1 - W + (x - c)) (by omega)
      rw [show N - (Sel.frameW k c fn.frame + 1) + (Sel.frameW k c fn.frame + 1 - W + (x - c)) =
        N - W + (x - c) by omega] at hz
      exact word_eq_of_load hI.region (by omega) hz
  · intro i y h
    obtain ⟨h1, h2, h3⟩ := hIP.2.2 i y h
    exact ⟨h1, h2, by rw [writable_frame hF0]; exact h3⟩

/-- `sim_entryW` for a whole program's selection. -/
theorem sim_entryP {pl : Plat} (hsel : select k c P mb pl = .ok A) {oracle : Oracle} {m₀ : State}
    (hIP : InitP pl k c P A symTab lo N m₀) (cy : Nat) :
    ∃ m₁ fn f a j, M.run oracle (m₀, cy) ((counts k c mb (RegAlloc.Live.of P) pl).entry P) =
        some (m₁, cy + (counts k c mb (RegAlloc.Live.of P) pl).entry P) ∧
      MatchAt (bt := .main) (lf := .of) k c mb pl P A symTab lo N P.init m₁ fn f a j ∧
      RunAll oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨ x.regs.gpr .rsp = m₁.regs.gpr .rsp)
        (m₀, cy) ((counts k c mb (RegAlloc.Live.of P) pl).entry P) :=
  sim_entryW (.of_select hsel) (select_code hsel P.main) hIP cy

/-- `sim_entryP` on Linux, where `Init` is the whole start state. -/
theorem sim_entry (hsel : select k c P mb = .ok A) {oracle : Oracle} {m₀ : State}
    (hI : Init k c P A symTab lo N m₀) (cy : Nat) :
    ∃ m₁ fn f a j, M.run oracle (m₀, cy) ((counts k c mb (RegAlloc.Live.of P)).entry P) =
        some (m₁, cy + (counts k c mb (RegAlloc.Live.of P)).entry P) ∧
      MatchAt (bt := .main) (lf := .of) k c mb {} P A symTab lo N P.init m₁ fn f a j ∧
      RunAll oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨ x.regs.gpr .rsp = m₁.regs.gpr .rsp)
        (m₀, cy) ((counts k c mb (RegAlloc.Live.of P)).entry P) :=
  sim_entryP hsel ⟨hI, trivial, fun _ _ h => h.elim⟩ cy

/-- x64's package for the shared simulation on platform `pl`. Related states satisfy `MatchAt`, the
loader provides `InitP`, the stack pointer stays within `P.stackBytes frameModel` and the window of
the system-call code of the top, and a Lin step takes `instrs` machine instructions. -/
abbrev pkgP (pl : Plat) (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) : Sel.SimPkg (A := arch) linux P :=
  Sel.pkg linux (conv k c mb pl) P A symTab lo N (RegAlloc.Live.flex P) (InitP pl k c P A symTab lo N)
    (counts k c mb (RegAlloc.Live.of P) pl)

/-- x64's package on a platform whose system-call code satisfies `PlatOk` and that refuses calls of
C functions satisfies the laws of the shared simulation, when the stack region has room for the stack bound and the window. -/
theorem pkgP_laws {pl : Plat} (hk : KC k c) (hpl : PlatOk pl) (hsel : select k c P mb pl = .ok A)
    (hwf : P.Wf) (hB : P.stackBytes (frameModel.words k c) + pl.sysWin ≤ 8 * N)
    (hnoC : pl.cCalls = false := by rfl) :
    (pkgP pl k c mb P A symTab lo N).Laws :=
  Sel.pkg_laws asmLaws (select_okP hsel) hwf (select_code hsel) (hnoC ▸ casesP hk hpl (.of_select hsel) hwf hB) (fun _ hI => hI.1.world)
    (fun m₀ hI => by show (wa lo N - m₀.regs.gpr .rsp).toNat ≤ _; rw [hI.1.sp]; simp)
    fun oracle m₀ cy hI => by
      obtain ⟨m₁, fn, f, a, j, hst, hM, hall⟩ := sim_entryP hsel hI cy
      refine ⟨m₁, hst, ⟨fn, f, a, j, hM⟩, ?_⟩
      exact hall.mono fun x hx => hx.elim
        (fun h => show (wa lo N - x.regs.gpr .rsp).toNat ≤ _ by rw [h, hI.1.sp]; simp)
        (fun h => Sel.spBound_of_match hM (Nat.le_refl _) (matchAt_room hM).1 (h.trans hM.sp))

/-- x64's package for the shared simulation on Linux. -/
abbrev pkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch) (symTab : String → Option UInt64) (lo N : Nat) :
    Sel.SimPkg (A := arch) linux P :=
  Sel.pkg linux (conv k c mb) P A symTab lo N (RegAlloc.Live.flex P) (Init k c P A symTab lo N)
    (counts k c mb (RegAlloc.Live.of P))

/-- x64's package on Linux satisfies the laws of the shared simulation, so the shared soundness,
stack and cost theorems hold for x64. -/
theorem pkg_laws (hk : KC k c) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (frameModel.words k c) ≤ 8 * N) : (pkg k c mb P A symTab lo N).Laws :=
  Sel.pkg_laws asmLaws (select_ok hsel) hwf (select_code hsel) (cases hk hsel hwf hB) (fun _ hI => hI.world)
    (fun m₀ hI => by show (wa lo N - m₀.regs.gpr .rsp).toNat ≤ _; rw [hI.sp]; simp)
    fun oracle m₀ cy hI => by
      obtain ⟨m₁, fn, f, a, j, hst, hM, hall⟩ := sim_entry hsel hI cy
      refine ⟨m₁, hst, ⟨fn, f, a, j, hM⟩, ?_⟩
      exact hall.mono fun x hx => hx.elim
        (fun h => show (wa lo N - x.regs.gpr .rsp).toNat ≤ _ by rw [h, hI.sp]; simp)
        (fun h => spBound_of_match' hM ⟨j, Nat.le_refl _, (matchAt_room hM).1, h.trans hM.sp⟩)

/-- Lin runs at the address of `mp_mem`, which the loader puts below the stack region and so below
`2^47`, and `lower` accepts only programs of fewer than `2^47` bytes, so the data region ends below
`2^64`. -/
theorem pkgP_fits {pl : Plat} (hsel : select k c P mb pl = .ok A) {m₀ : State}
    (hI : Init k c P A symTab lo N m₀) {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) :
    (pkgP pl k c mb P A symTab lo N).D.toNat + p.memBytes < UInt64.size := by
  have h47 := Flat.lower_memBytes47 hl
  have htop := hI.region.top
  rw [Sel.pkg_D, Sel.Conv.base]
  simp only [conv_absData, ite_true]
  cases hD : symTab Sel.memSym with
  | none => simp only [Option.getD_none, UInt64.toNat_zero]; show _ < 2 ^ 64; omega
  | some D =>
    have := hI.below _ (by rw [Sel.select_bss (select_okP hsel)]; exact List.mem_cons_self) D hD
    simp only [Option.getD_some]; show _ < 2 ^ 64; omega

/-- `pkgP_fits` on Linux. -/
theorem pkg_fits (hsel : select k c P mb = .ok A) {m₀ : State} (hI : Init k c P A symTab lo N m₀)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) :
    (pkg k c mb P A symTab lo N).D.toNat + p.memBytes < UInt64.size :=
  pkgP_fits hsel hI hl

end Sim

end Millipede.X64
