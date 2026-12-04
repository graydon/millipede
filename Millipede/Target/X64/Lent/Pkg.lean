module

public import Millipede.Target.X64.Lent.Adapt

@[expose] public section

/-!
# The x64 package for a run with lent blocks

A function that an outside caller enters with lent memory runs from a Lin state with lent blocks.
The package `extPkgL` of this module relates such a state to the machine by `LentRel` and adds that
every running state the Lin run reaches writes only in the stack region or in the writable lent
ranges (`WritesInAll`), which the caller's contract guarantees and which keeps the machine's stores
away from read-only lent pages. It satisfies the laws of the shared simulation (`extPkgL_laws`),
and `run_extL` runs that simulation from an outside caller's entry to the return to the caller or a halted world, as `run_ext` does without lent blocks.

Theorem map: `lentStep` gives `extPkgL_laws`; `extPkgL_laws`, the shared
`Sel.rcRun_all` and the return block's law `run_botRet` give `run_extL`.
-/

namespace Millipede.X64

open Sel

section Pkg
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- Lin state `s'` is reached from `s` by steps of `P` under the oracle `oracle`, each under some
cost model. -/
inductive Reach (P : Lin.Prog) (oracle : Oracle) : Lin.State → Lin.State → Prop
  /-- a state reaches itself -/
  | refl (s : Lin.State) : Reach P oracle s s
  /-- a step and then more -/
  | step {s s₁ s' : Lin.State} (costModel : CostModel) :
      Lin.step costModel P oracle s = some s₁ → Reach P oracle s₁ s' → Reach P oracle s s'

/-- A run under one cost model reaches its end. -/
theorem Reach.of_run {oracle : Oracle} {costModel : CostModel} :
    ∀ (n : Nat) {s s' : Lin.State}, (Lin.sem costModel P).run oracle s n = some s' → Reach P oracle s s'
  | 0, _, _, h => by cases h; exact .refl _
  | n + 1, _, _, h => by
    obtain ⟨s₁, hs, h⟩ := Sem.run_succ_some h
    exact .step costModel hs (Reach.of_run n h)

/-- Every running state that Lin's steps of `P` reach from `s` writes only in the stack region of
`N` words from `lo` or in the writable lent ranges `wr`. -/
def WritesInAll (P : Lin.Prog) (lo N : Nat) (wr : List (UInt64 × Nat)) (oracle : Oracle)
    (s : Lin.State) : Prop :=
  ∀ s', Reach P oracle s s' → s'.world.halted = false → WritesIn P lo N wr s'

/-- A Lin step keeps `WritesInAll`. -/
theorem WritesInAll.step {wr : List (UInt64 × Nat)} {oracle : Oracle} {s s' : Lin.State}
    {costModel : CostModel} (h : WritesInAll P lo N wr oracle s)
    (hs : Lin.step costModel P oracle s = some s') : WritesInAll P lo N wr oracle s' :=
  fun x hx => h x (.step costModel hs hx)

/-- x64's package for a run with lent blocks below the bottom activation `bt`, with the writable
lent ranges `wr`. It has no start states, because such a run starts from a related state. Its
relation is `LentRel` with every reachable running state writing only in the stack region or in
`wr`. -/
noncomputable abbrev extPkgL (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn)
    (wr : List (UInt64 × Nat)) : Sel.SimPkg (A := arch) linux P :=
  { Sel.pkg linux (conv k c mb {} bt lf) P A symTab lo N ((conv k c mb {} bt lf).flex P) (fun _ => False)
      (counts k c mb (lf.live P)) 0 with
    Match := fun oracle m₀ s t =>
      LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s t ∧ WritesInAll P lo N wr oracle s }


/-- x64's package with lent blocks satisfies the laws of the shared simulation when the stack
region has room for the bottom function's need and every own function has code of positive size. A step from a related state writes only in the stack region or the writable
lent ranges, because `WritesInAll` covers the state itself, and `lentStep` matches it. -/
theorem extPkgL_laws {bt : Sel.Bottom} {wr : List (UInt64 × Nat)} (hk : KC k c)
    (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf) (hcode : ∀ g, Sel.HasCode P g)
    (hsize : Sel.CodeSized P A) (hB : (conv k c mb {} bt lf).need P ≤ 8 * N) :
    (extPkgL k c mb P A symTab lo N bt lf wr).Laws where
  run oracle m₀ s t h := Sel.pkg_run oracle m₀ (strip s) t h.1.1
  init_world _ h := h.elim
  init_sp _ h := h.elim
  root _ _ h := h.elim
  nested _ _ s t h := by
    obtain ⟨⟨⟨-, u, hR, -, _, _, _, _, hM⟩, -, -⟩, -⟩ := h
    have hb : u.blocks = (strip s).blocks := ((conv k c mb {} bt lf).flex P).blocks hR
    have hn := hM.nested.2
    rw [hb] at hn
    exact ⟨lo, lo + 8 * N, by have := hM.nested.1; omega, hn⟩
  entry _ _ h := h.elim
  step oracle m₀ costModel s s' m cy _ hM hs := by
    obtain ⟨hR, hA⟩ := hM
    have hrun := (Sel.pkg_run oracle m₀ (strip s) _ hR.1).1
    obtain ⟨n, m', h1, h2, h3, h4, h5, -⟩ := lentStep hk hsel hwf hsize hB hR
      (hA s (.refl _) hrun) hs (fun _ g _ _ _ _ => hcode g)
    exact ⟨n, m', h1, h2.imp_left fun h => ⟨h, hA.step hs⟩, h3, h4, h5⟩

/-- The selected code entered by an outside caller that left return address `ra` and preserved
registers `regs` runs from a state related by `extPkgL` to the end of
the Lin run: to the caller's return address once Lin reaches `ret` with no activation suspended,
or to a halted world when Lin halts. Every state of the run is within the stack bound, the machine
executes at most the Lin clock's advance plus the starting potential and eight, and at a running
end the machine holds Lin's bytes outside the stack region. The proof is `run_ext`'s with the lent
relation: the shared simulation runs to the end, and the return block, which writes no memory,
runs from the state without lent blocks. -/
theorem run_extL {wr : List (UInt64 × Nat)} (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g) (hsize : Sel.CodeSized P A)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {ra : UInt64} {regs : Nat → UInt64}
    (hB : (conv k c mb {} (.ext g ra regs) lf).need P ≤ 8 * N)
    {oracle : Oracle} {m₀ m : State} {s₀ s : Lin.State} {d cy : Nat}
    (hM : (extPkgL k c mb P A symTab lo N (.ext g ra regs) lf wr).Match oracle m₀ s₀ (m, cy))
    (hp : Sel.PotOk P Ct s₀)
    (hrun : (Lin.sem costModel P).run oracle s₀ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m, cy) e = some t ∧
      (t.2 : Int) + s₀.clock ≤ cy + Sel.pot P Ct s₀ + s.clock + 8 ∧
      RunAll oracle (SpBound (conv k c mb {} (.ext g ra regs) lf) P lo N) (m, cy) e ∧
      ExtEndRegs k c mb P lo N g ra regs s t.1 ∧ (s.world.halted = false → MemOut lo N s t.1.mem) := by
  have hS := extPkgL_laws (symTab := symTab) (lo := lo) (wr := wr) hk hsel hwf hcode hsize hB
  obtain ⟨-, u₀, -, -, fn₀, f₀, a₀, j₀, hM₀⟩ := id hM.1.1
  obtain ⟨e, ⟨m₁, c₁⟩, q₁, hrun₁, hR₁, hle₁, hall₁⟩ :=
    Sel.rcRun_all (S := extPkgL k c mb P A symTab lo N (.ext g ra regs) lf wr) (t := (m, cy)) hS hb trivial d
      (Or.inl ⟨hM, hp, rfl⟩)
      (spBound_of_match hM₀ (Nat.le_refl _) (matchAt_room hM₀).1 hM₀.sp) hrun
  rcases hR₁ with ⟨⟨⟨⟨-, u, hu, -, fn, f, a, j, hMu⟩, -, hMO⟩, -⟩, hpu, rfl⟩ | ⟨hh, hw, rfl⟩
  · -- Lin returns from the function the caller entered
    have hrunning : s.world.halted = false := by
      obtain ⟨-, -, hw⟩ := ((conv k c mb {} (.ext g ra regs) lf).flex P).same hu
      simp only [strip_world] at hw
      rw [← hw]; exact hMu.run
    obtain ⟨fn', hst, hfn', hi⟩ := hend.resolve_left (by rw [hrunning]; decide)
    obtain ⟨hfu, hpcu, hstu, hmemu, hwu, -, hretu⟩ := flex_ret hu hfn' hi hst
    simp only [strip_fn, strip_pc, strip_world, strip_frame] at hfu hpcu hwu hretu
    have hfnu : P.funs[u.fn]? = some fn' := by rw [hfu]; exact hfn'
    rw [hMu.hfn] at hfnu; cases hfnu
    have hiu : fn.code[u.pc]? = some .ret := by rw [hpcu]; exact hi
    obtain ⟨n, t, L, -, hn, hpc, hsp, hmem, hwt, hres, hregs, hto, hbk, hro⟩ :=
      (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main)).run_botRet
        (selOps_laws (lvo := lf.live P) (lf := lf) hk) (selOps_extP hk platOk_linux)
        asmLaws laws hsel.sel hwf rfl hMu hstu hiu (fun _ _ => trivial) c₁
    -- the return block's count is within the certified potential and the returned words
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpu.1
    have hok := (Sel.budgetOk_spec hb).2 u.fn fn hMu.hfn u.pc .ret hiu v (by rw [hfu, hpcu]; exact hv)
    simp only [Sel.instrOk, decide_eq_true_eq] at hok
    have hpot : Sel.pot P Ct s = v := by simp [Sel.pot, hv, hst, Sel.stackPot]
    have hret2 : fn.ret.length ≤ 8 := by
      have := (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main) (bt := .ext g ra regs) (lf := lf)).fnOk_ret fn
        (ctx_of asmLaws hsel.sel hwf hMu hiu).choose_spec.sel.ok
      simpa [abiOps, AbiOps.res] using this
    refine ⟨e + n, (t, c₁ + n), by rw [Sem.run_add_of hrun₁]; exact L.run, ?_,
      hall₁.add hrun₁ (L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hMu h1 h2 h3), ?_,
      fun _ => by rw [show t.mem = m₁.mem from hmem]; exact hMO⟩
    · have hn' : (n : Int) ≤ v + fn.ret.length := by
        have : (n : Int) ≤ ((counts k c mb (lf.live P)).ins P u.fn u.pc fn .ret : Int) := by
          exact_mod_cast hn
        omega
      push_cast
      omega
    · simp only [ExtEndRegs, hrunning, Bool.false_eq_true, ite_false]
      refine ⟨fn, by have h := hMu.chain; rw [hstu] at h; exact hfu.symm.trans h, by rw [← hfu]; exact hMu.hfn,
        hpc, hsp, by rw [hwt, hMu.world, hwu], fun i hi => ?_, fun y hy => ?_, ?_⟩
      · rw [← hretu]; exact hres i hi
      · rcases Nat.lt_or_ge y maxK with hyK | hyK
        · rw [keptReg_of_lt hyK]
          by_cases hyk : y < k
          · rw [← loc_of_lt hyk]; exact hregs y hyk
          · exact hro y (by omega) hyK
        · -- the return tail restores `rbp` from the word the entry saved it in
          obtain rfl : y = maxK := by omega
          have hto' : t.regs.gpr .rbp = word m₁.mem lo (j + abiW k c fn) := hto
          have hbk' : word m₁.mem lo (j + abiW k c fn) = regs maxK := hbk
          rw [keptReg_maxK, hto', hbk']
      · -- the return-address word is the bottom activation's return address
        have hbot := hMu.frames
        rw [hstu] at hbot
        obtain ⟨-, -, ⟨hjN, hlra, hra, -, -⟩, -⟩ := hbot
        simp only [retVal, hlra, Bool.false_eq_true, ite_false] at hra
        rw [hmem, ← hra]
        congr 1
        change j + (abiW k c (calleeFn P u.fn) + 2) = N at hjN
        change N - 1 = j + (abiW k c (calleeFn P u.fn) + 1)
        omega
  · -- Lin halts
    refine ⟨e, (m₁, c₁), hrun₁, by have := hh; omega, hall₁, ?_, fun h => by rw [hh] at h; cases h⟩
    simp only [ExtEndRegs, hh, ite_true]
    exact hw


end Pkg

end Millipede.X64
