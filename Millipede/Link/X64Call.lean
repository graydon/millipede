module

public import Millipede.Link.X64Link
public import Millipede.Target.X64.SelectProof
public import Millipede.Target.X64.AbiFoot
public import Millipede.Link.Statements

@[expose] public section

/-!
# A function of a selected program called from outside it

A caller outside the program calls a function of the selected program by the System V call. The
entry state that the contract's `Pre` describes is then an entry of the run that
`Millipede.X64.call_ext_foot` simulates, with a stack region of the function's stack need, a whole
number of words, that ends after the return address. The end of that run gives the contract's
`Post`, so each function of a program compiled as a whole meets the contract, as `selectAbi` proves.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-! ## A call from outside the program -/

/-! ## A call from outside the program -/

/-- A function of the selected program entered by an outside caller from an `ExtEntry` state runs
along its Lin run, rooted at its own block with the stack oracle of the machine run from the entry,
to the end that `ExtEnd` describes, bytes outside the stack window included. This is
`Millipede.X64.call_ext_out`. -/
theorem callExt : Millipede.X64.CallExt.Statement := by
  intro k c mb lf P A symTab lo N g fn costModel Ct v oracle m₀ fr d s cy hk hsel hwf hcode hb hg hB hv
    hE hfr _ _ _ hrun hend
  obtain ⟨e, t, hr, hle, hall, hend', -⟩ :=
    Millipede.X64.call_ext_out hk hsel hwf hcode hb hg hB hv hE hfr hrun hend cy
  exact ⟨e, t, hr, hle, hall, hend'⟩

/-! ## Stack needs are whole words -/

/-- The callee need of code is a whole number of words when the needs `acc` are, because a C call
counts its declared stack rounded up to whole words. -/
theorem callMax_dvd (acc : List Nat) (h : ∀ x ∈ acc, 8 ∣ x) :
    ∀ code : List Lin.Instr, 8 ∣ Lin.callMax acc code
  | [] => Nat.dvd_zero 8
  | i :: is => by
    have ih := callMax_dvd acc h is
    cases i with
    | call g _ _ =>
      have hg : 8 ∣ acc.getD g 0 := by
        rw [List.getD_eq_getElem?_getD]
        cases hx : acc[g]? with
        | none => exact Nat.dvd_zero 8
        | some x => exact h x (List.mem_of_getElem? hx)
      simp only [Lin.callMax]
      rcases Nat.le_total (acc.getD g 0) (Lin.callMax acc is) with hle | hle
      · rw [Nat.max_eq_right hle]; exact ih
      · rw [Nat.max_eq_left hle]; exact hg
    | ext _ _ _ _ cs =>
      simp only [Lin.callMax]
      rcases Nat.le_total (cCallStack cs) (Lin.callMax acc is) with hle | hle
      · rw [Nat.max_eq_right hle]; exact ih
      · rw [Nat.max_eq_left hle]; exact dvd_cCallStack _
    | _ => exact ih

/-- The needs that `needsFrom` appends are whole numbers of words when the frames and the needs
`acc` it starts from are. -/
theorem needsFrom_dvd (frameModel : FrameModel) (hφ : ∀ w, 8 ∣ frameModel.frame w) :
    ∀ (fs : List Lin.Fn) (acc : List Nat), (∀ x ∈ acc, 8 ∣ x) →
      ∀ x ∈ Lin.needsFrom frameModel acc fs, 8 ∣ x
  | [], _, h => h
  | f :: fs, acc, h =>
    needsFrom_dvd frameModel hφ fs _ fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.1 hx]
      exact Nat.dvd_add (Nat.dvd_add (hφ _) ⟨_, rfl⟩) (callMax_dvd acc h f.code)

/-- The x64 stack need of every function of a program is a whole number of words. -/
theorem needs_dvd (k c : Nat) (P : Lin.Prog)
    (g : Nat) : 8 ∣ (Lin.needs (Millipede.X64.frameModel.words k c) P.funs).getD g 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (Lin.needs (Millipede.X64.frameModel.words k c) P.funs)[g]? with
  | none => exact Nat.dvd_zero 8
  | some x =>
    exact needsFrom_dvd _ (fun _ => ⟨_, rfl⟩) _ [] (by simp) x (List.mem_of_getElem? hx)

/-! ## The entry -/

section Entry
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64}

/-- The stack need of function `g` of `P`. -/
abbrev needOf (k c : Nat) (P : Lin.Prog) (g : Nat) : Nat :=
  (Lin.needs (Millipede.X64.frameModel.words k c) P.funs).getD g 0

/-- An address `i` bytes above `lo`, with `lo = rsp - S`, is `i` bytes above `rsp - S`. -/
theorem sub_ofNat_lo {sp : UInt64} {S i : Nat} (hS : S ≤ sp.toNat) :
    UInt64.ofNat (sp.toNat - S + i) - (sp - UInt64.ofNat S) = UInt64.ofNat i := by
  apply UInt64.toNat_inj.mp
  have := sp.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat']
  omega

/-- The entry state of a call of function `g` with a signature `sg` whose stack is `w + 1` words
is an `ExtEntry` state with the stack region of those words, which ends after the return address,
when the program's own functions with code lie at distinct addresses and have code of positive
size. -/
theorem extEntry_of_pre {sg : Sig} {w g : Nat} (hw : sg.stack = 8 * (w + 1)) {a : UInt64}
    {args : List UInt64} {s : MState Regs}
    (hC : A.Loaded symTab s.mem ∧ s.mem.WxorX) (ha : symTab (Sel.fnSym g) = some a) (hp : Pre sg a args s)
    (hdist : Sel.OwnDistinct P A symTab) (hsized : Sel.CodeSized P A) :
    Millipede.X64.ExtEntry k c mb P A symTab ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) g s := by
  have htop := hp.top
  have hsp := (s.regs.gpr .rsp).toNat_lt
  have hS : sg.stack - 8 = 8 * w := by omega
  refine ⟨hC.1, hC.2, by rw [hp.pc]; exact ha, ?_, ⟨fun i hi => ?_, by omega⟩, hdist, hsized, hp.running⟩
  · apply UInt64.toNat_inj.mp
    simp only [Sel.wa, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hiS : i < 8 * w
    · -- a byte below the return address is a stack byte of the call
      refine hp.rw _ (Or.inr ?_)
      simp only [Sig.Scratch, Memory.InRange, hS]
      rw [sub_ofNat_lo (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hiS
    · -- a byte of the return address
      have he : UInt64.ofNat ((s.regs.gpr .rsp).toNat - 8 * w + i) =
          s.regs.gpr .rsp + UInt64.ofNat (i - 8 * w) := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (a := i - 8 * w) (by omega)]
        congr 1; omega
      obtain ⟨ra, hra⟩ := hp.ret
      simp only [Memory.readWord, Option.map_eq_some_iff] at hra
      obtain ⟨bs, hbs, -⟩ := hra
      rw [he]
      exact ⟨Memory.read_readable 8 _ _ _ hbs _ (by omega), hp.retW _ (by omega)⟩

/-- The stack need of a function of a program is one word or more, and a whole number of words,
because its frame holds at least the return address. -/
theorem needOf_words {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) : ∃ w, needOf k c P g = 8 * (w + 1) := by
  obtain ⟨w, hw⟩ := needs_dvd k c P g
  have h := Lin.needs_get (Millipede.X64.frameModel.words k c) P.funs g fn hg
  have hge : 8 ≤ needOf k c P g := by
    simp only [needOf, List.getD_eq_getElem?_getD, h, Option.getD_some, Lin.fnNeed]
    have : 8 ≤ (Millipede.X64.frameModel.words k c).frame fn.frame := by
      simp only [Millipede.X64.frameModel, FrameModel.words]; omega
    omega
  exact ⟨w - 1, by simp only [needOf] at hw hge ⊢; omega⟩

/-! ## The contract -/

/-- The register of returned word `i < 2` is the standard convention's. -/
theorem resReg_eq {i : Nat} (hi : i < 2) : resReg i = Millipede.X64.abiRes i := by
  match i, hi with
  | 0, _ | 1, _ => rfl

/-- The register of the location that the allocator pins argument word `q < 6` to is the standard
convention's argument register `q`. -/
theorem stub_reg {q : Nat} (hq : q < 6) :
    Millipede.X64.creg (Compile.x64Args.getD q 0) = argReg q := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- The registers a callee keeps are the kept registers `0 … 5`: the five preserved location
registers and `rbp`. -/
theorem savedRegs_eq : savedRegs = (List.range (Millipede.X64.maxK + 1)).map Millipede.X64.keptReg := by
  decide

/-- The top of the stack region of `extEntry_of_pre` is the caller's `rsp` before the call. -/
theorem wa_top {sp : UInt64} {w : Nat} (h : 8 * w ≤ sp.toNat) (h' : sp.toNat + 8 ≤ 2 ^ 47) :
    Sel.wa (sp.toNat - 8 * w) (w + 1) = sp + 8 := by
  apply UInt64.toNat_inj.mp
  simp only [Sel.wa, UInt64.toNat_ofNat', UInt64.toNat_add]
  have := sp.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A byte of the stack region of `extEntry_of_pre` that is not a stack byte of the call is a byte
of the return address, so a run that leaves the region's last word as it was keeps it. -/
theorem keep_ret {sp a : UInt64} {w : Nat} {m m' : Memory} (h : 8 * w ≤ sp.toNat)
    (h' : sp.toNat + 8 ≤ 2 ^ 47)
    (hin : Memory.InRange (UInt64.ofNat (sp.toNat - 8 * w)) (8 * (w + 1)) a)
    (hns : ¬ Memory.InRange (sp - UInt64.ofNat (8 * (w + 1) - 8)) (8 * (w + 1) - 8) a)
    (hra : Sel.word m' (sp.toNat - 8 * w) w = Sel.word m (sp.toNat - 8 * w) w) :
    m'.bytes a = m.bytes a := by
  have hsp := sp.toNat_lt
  have ha := a.toNat_lt
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat'] at hin hns
  rw [Nat.mod_eq_of_lt (a := sp.toNat - 8 * w) (by omega)] at hin
  rw [Nat.mod_eq_of_lt (a := 8 * (w + 1) - 8) (by omega)] at hns
  have hlo : sp.toNat ≤ a.toNat := by omega
  have := Sel.word_bytes (i := a.toNat - sp.toNat) hra (by omega)
  rwa [Sel.wa_add, show sp.toNat - 8 * w + 8 * w + (a.toNat - sp.toNat) = a.toNat by omega,
    UInt64.ofNat_toNat] at this

/-- Each function of a program compiled as a whole meets the contract with the meaning of its Lin
code, as `SelectAbi.Statement` states. The caller's entry is an `ExtEntry` state whose stack window
ends after the return address, and the Lin run from the machine's own placement of the blocks keeps
them apart (`Millipede.X64.ext_sep`), so the answer is that run's. `Millipede.X64.call_ext_out`
runs the machine along it to the end that `ExtEnd` describes. That end is the contract's return:
the bytes outside the window are the entry's because Lin's heap keeps them, and the bytes of the
return address are the entry's because the window's last word still holds it. -/
theorem selectAbi : SelectAbi.Statement := by
  intro p fp k c P' mb A C hm hl hs hk ⟨L⟩ hA hb g fn hg hmain hr hC
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hC
  have hwf : P'.Wf := L.wf (Lin.lower_linearize_wf hl p.mainData)
  have hsel := Millipede.X64.SelectedWith.of_select hA
  have hent : RegAlloc.Live.entryIn k c (RegAlloc.Live.of P') = true := by
    have := Millipede.X64.abiArgs_of_select hA
    simp only [Millipede.X64.abiArgs, Bool.and_eq_true] at this
    exact this.1
  refine ⟨(Millipede.X64.entryIs (Millipede.X64.abiW k c fn) (Millipede.X64.saveBase k c fn) (Sel.abiSaveList k P' fn)).length + v.toNat + 8, ?_⟩
  intro symTab a q hdist ha' hq hq6 hEA oracle args s o clk hctx hp _ hR
  -- the entry is an `ExtEntry` state with a window of the function's stack
  obtain ⟨w, hw⟩ := needOf_words hg
  have hw' : (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0 = 8 * (w + 1) := hw
  have hE : Millipede.X64.ExtEntry k c mb P' A symTab ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) g s :=
    extEntry_of_pre (sg := linSig k c P' fn g q _) hw' hctx ha' hp hdist
      (Millipede.X64.select_codeSized hA)
  have htop : 8 * w ≤ (s.regs.gpr .rsp).toNat ∧ (s.regs.gpr .rsp).toNat + 8 ≤ 2 ^ 47 := by
    have := hp.top; simp only [linSig] at this; rw [hw'] at this
    omega
  -- the frame of the answer agrees with the argument registers on the locations live at the entry
  obtain ⟨f, hargs, hans⟩ := hR
  have hfr : ∀ x, RegAlloc.Live.liveIn (RegAlloc.Live.of P') g 0 x = true →
      x < k + c ∧ f x = s.regs.gpr (Millipede.X64.loc k x) := by
    intro x hx
    obtain ⟨-, hxk⟩ := RegAlloc.Live.liveIn_entry hent hx
    obtain ⟨j, hj, rfl⟩ := hEA x hx
    have hjl : j < args.length := by rw [hp.len]; exact hj
    refine ⟨hxk, ?_⟩
    have hj6 : j < 6 := by simp only [linSig] at hjl hp; omega
    rw [hargs j hjl, ← hp.argv j hjl hj6 rfl, Millipede.X64.loc, ite_eq_right_iff.2 (by omega),
      Nat.add_sub_cancel_left, stub_reg hj6]
  have hB : (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0 ≤ 8 * (w + 1) :=
    Nat.le_of_eq hw'
  -- the answer from the machine's own placement, which keeps the blocks apart
  obtain ⟨o', ⟨n, s₁, hrun, hclk, hmem, hwo, hend⟩, rfl⟩ := hans _ _ rfl
    (Millipede.X64.ext_sep hk hsel hwf (Millipede.X64.select_code hA) hb hg hB hv hE hfr)
  obtain ⟨e, t, hrt, hcost, hall, hend', hheap⟩ := Millipede.X64.call_ext_out hk hsel hwf
    (Millipede.X64.select_code hA) hb hg hB hv hE hfr hrun
    (hend.imp id fun ⟨fn', h1, h2, h3, _⟩ => ⟨fn', h1, h2, h3⟩) 0
  have hwa := wa_top htop.1 htop.2
  have hrt : msem.run oracle (s, 0) e = some t := hrt
  refine ⟨e, t.1, t.2, hrt, ?_, fun i hi => ?_, ?_⟩
  · have := Int.self_le_toNat v
    subst hclk
    omega
  · obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := msem) (oracle := oracle) (s := (s, 0)) hi (by rw [hrt]; rfl))
    refine ⟨t', ht', ?_⟩
    have hb' : (Sel.wa ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) - t'.1.regs.gpr .rsp).toNat ≤
        (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0 + 0 :=
      hall i hi t' ht'
    rw [hwa] at hb'
    simpa [linSig] using hb'
  · split
    · rename_i hh
      change o'.world.halted = true at hh
      rw [← hwo] at hh
      simp only [Millipede.X64.ExtEnd, hh, ite_true] at hend'
      rw [hend', hwo]; rfl
    · rename_i hh
      change ¬ o'.world.halted = true at hh
      rw [← hwo] at hh
      have hh' : s₁.world.halted = false := Bool.eq_false_iff.mpr hh
      simp only [Millipede.X64.ExtEnd, hh, Bool.false_eq_true, ite_false] at hend'
      obtain ⟨fn', hfg, hfn', hrip, hsp, hwt, hres, hregs, hra, hout⟩ := hend'
      rw [hfg, hg] at hfn'; cases hfn'
      obtain ⟨fn'', -, hfn'', -, hrets⟩ := hend.resolve_left hh
      rw [hfg, hg] at hfn''; cases hfn''
      refine ⟨?_, ?_, ?_, ?_, ?_, Millipede.X64.run_frame e _ _ hrt, ?_, ?_, by rw [hwt, hwo]; rfl⟩
      · rw [hE.sp, Sel.readWord_wa hE.region (by omega), hrip]
      · rw [hsp, hwa]
      · intro r hr
        rw [savedRegs_eq, List.mem_map] at hr
        obtain ⟨y, hy, rfl⟩ := hr
        rw [List.mem_range] at hy
        exact hregs y hy
      · show o'.rets.length = fn.ret.length
        rw [hrets, List.length_map]
      · show ∀ i (h : i < o'.rets.length), _ = o'.rets[i]
        intro i hi
        have hi' : i < fn.ret.length := by simpa [hrets] using hi
        rw [resReg_eq (by omega)]
        refine (hres i hi').trans ?_
        simp [hrets, List.getElem?_eq_getElem hi']
      · rintro x ⟨r, hr, -⟩
        simp [linSig] at hr
      · intro x _ hns
        show t.1.mem.bytes x = s.mem.bytes x
        by_cases hin : Memory.InRange (UInt64.ofNat ((s.regs.gpr .rsp).toNat - 8 * w)) (8 * (w + 1)) x
        · exact keep_ret htop.1 htop.2 hin
            (by simp only [Sig.Scratch, linSig] at hns; rw [hw'] at hns; exact hns) hra
        · rw [hout x hin]
          exact hheap hh' x hin

end Entry

end Millipede.Comp.X64
