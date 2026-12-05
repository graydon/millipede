module

public import Millipede.Link.X64Link
public import Millipede.Target.X64.SelectProof
public import Millipede.Target.X64.AbiFoot
public import Millipede.Target.X64.ExtEntry
public import Millipede.Target.SelCases
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# A function of a selected program called from outside it

A caller outside the program calls a function of the selected program by the System V call. The
entry state that the contract's `Pre` describes is then an entry of the run that
`Millipede.X64.call_ext_foot` simulates, with a stack region of the function's stack need, a whole
number of words, that ends after the return address. `extEntry_of_pre` builds that entry state.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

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

/-! ## The entry -/

section Entry
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64}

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

end Entry

end Millipede.Comp.X64
