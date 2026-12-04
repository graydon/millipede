module

public import Millipede.Link.Lent.OpenDrive

@[expose] public section

/-!
# The run of the entry module from the loader's start

The module that holds the entry function runs from the loader's start, with `main` at the bottom
of the stack and no caller below it. Its imports are the functions of modules linked before it,
and in its open semantics a call of one of them is one step that runs the import's meaning. This
module runs the entry module's selected code from the start along the open run of `main`, using
the open driver's step for a call of an import and the backend's cases for every other step.

`orun_main` states the result. When the open run never gets stuck, the machine never gets stuck
and produces the open run's events, every machine state keeps its stack within the open bound of
`main`, and at each state of the open run the machine's instruction count plus the potential of
that state is at most the open clock plus the cost of `main`'s entry sequence and its certified
entry potential.

The open driver's relation `ORc` serves the entry module with no lent blocks, because nothing calls
`main` and so nothing lends it memory.

Theorem map. `main_begin` runs `main`'s entry sequence to Lin's start `mainLin`, related by
`LentRel`, which asks that the machine hold Lin's bytes outside the stack region; the entry sequence
keeps those bytes, as its run from the loader's memory narrowed by `init_restrict` shows. The open
driver's `orc_step` is one open step with the progress the simulation's index needs; `entrySim`
builds the forward simulation from them and `orun_main` reads its consequences off.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- A machine run that returns to the state it started from after some steps has halted, because
every step of a running machine counts one instruction. -/
theorem run_self_halted {oracle : Oracle} {t : Millipede.X64.M.State} {j : Nat}
    (h : Millipede.X64.M.run oracle t j = some t) (hj : 0 < j) : t.1.world.halted = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [Nat.zero_add, Sem.run_succ] at h
  cases hh : t.1.world.halted with
  | true => rfl
  | false =>
    exfalso
    cases hs : Millipede.X64.M.step oracle t with
    | none => rw [hs] at h; cases h
    | some t₁ =>
      rw [hs, Option.bind_some] at h
      have h1 : t₁.2 = t.2 + 1 := by
        simp only [Millipede.X64.M, Asm.msem, hh, Bool.false_eq_true, ite_false] at hs
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs
        rfl
      have h2 := (Sem.run_mono (Sel.M_mono (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws) h).2
      change t₁.2 ≤ t.2 at h2
      omega

section Entry
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {bt : Sel.Bottom}
  {avoid : UInt64 → Bool}

/-- The open semantics of a module `P` with the imports `es`. -/
abbrev mainSem (k : Nat) (P : Lin.Prog) (es : List Export) (costModel : CostModel) : Sem :=
  osem costModel P (es.map (Export.imp k))

/-- Lin's start for the entry module loaded at machine state `m₀`: `main` at the bottom, its block
in the top words of the stack region, the loader's bytes as the heap and the stack oracle of the
module's machine run from `m₀`. -/
noncomputable abbrev mainLin (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (P : Lin.Prog)
    (A : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64) (lo N : Nat) (oracle : Oracle)
    (m₀ : Millipede.X64.State) : Lin.State :=
  P.init ((oC k c mb lf .main).start P lo
    (Sel.ownRun Millipede.X64.linux (oC k c mb lf .main) P A symTab oracle m₀).oracle m₀.mem.bytes
    (Millipede.X64.rootWord k c P N))

/-- Related states have one world. -/
theorem ORc.world {oracle : Oracle} {m₀ : Millipede.X64.State} {s : Lin.State}
    {t : Millipede.X64.M.State} {q : Int}
    (h : ORc k c mb P A symTab lo N lf Ctx Ct bt [] [] oracle m₀ s t q) : t.1.world = s.world := by
  rcases h with ⟨hM, -⟩ | ⟨-, hw, -⟩
  · exact (Sel.pkg_run _ _ _ _ hM.1).2
  · exact hw

open Millipede.X64 in
/-- The loader's start stays a loader's start when write permission is kept only on the stack
region, because the region stays writable and nothing else in `Init` reads write permission. -/
theorem init_restrict {m₀ : State} (hI : Init k c P A symTab lo N m₀) :
    Init k c P A symTab lo N { m₀ with mem := m₀.mem.restrict (footW lo N) } := by
  have hn := Memory.restrict_narrow m₀.mem (footW lo N)
  have htop := hI.region.top
  refine ⟨hI.world, Memory.restrict_wx hI.wx _, ⟨fun f hf => ?_, fun d hd => ?_⟩,
    ⟨fun i hi => ?_, htop⟩, hI.entry, hI.sp, fun fn hf x h1 h2 => ?_, hI.bound, hI.regs0, hI.distinct⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hI.loaded.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hI.loaded.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]
  · refine ⟨by rw [hn.readable]; exact (hI.region.rw i hi).1, ?_⟩
    simp only [Memory.restrict_writable, (hI.region.rw i hi).2, Bool.true_and, footW,
      decide_eq_true_eq, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [load64, hn.readWord]; exact hI.zero fn hf x h1 h2

open Millipede.X64 in
/-- From the loader's start `m₀`, `main`'s entry sequence runs to a state related by `LentRel`,
with no lent blocks, to Lin's start `mainLin`, within the stack bound throughout. The entry
sequence passes no counted call, so Lin's start sits at the beginning of the module's machine run.
Lin's heap is the loader's memory, and the entry sequence keeps every byte outside the stack region,
because it runs as well from the loader's memory with write permission kept only on the region. -/
theorem main_begin (hsel : SelectedWith k c mb lf P A) (hcm : Sel.HasCode P P.main)
    {oracle : Oracle} {m₀ : State} (hI : Init k c P A symTab lo N m₀) :
    ∃ m₁, M.run oracle (m₀, 0) ((counts k c mb (lf.live P)).entry P) =
        some (m₁, (counts k c mb (lf.live P)).entry P) ∧
      RunAll oracle (Sel.SpBound (oC k c mb lf .main) P lo N) (m₀, 0) ((counts k c mb (lf.live P)).entry P) ∧
      (∃ fn f a j, Sel.MatchAt (oC k c mb lf .main) P A symTab lo N
        (mainLin k c mb lf P A symTab lo N oracle m₀) m₁ fn f a j) ∧
      LentRel k c mb P A symTab lo N .main lf [] oracle m₀
        (mainLin k c mb lf P A symTab lo N oracle m₀) (m₁, (counts k c mb (lf.live P)).entry P) := by
  obtain ⟨m₁, fn, f, a, j, L, hM⟩ := sim_entryW (pl := {}) hsel hcm ⟨hI, trivial, fun _ _ h => h.elim⟩
    (oracle := oracle) (so := (Sel.ownRun linux (oC k c mb lf .main) P A symTab oracle m₀).oracle) 0
  have hL : M.run oracle (m₀, 0) ((counts k c mb (lf.live P)).entry P) =
      some (m₁, (counts k c mb (lf.live P)).entry P) := by simpa using L.run
  -- the entry leg passes no counted entry, so Lin's start sits in the machine run
  have h0 : (Sel.ownRun linux (oC k c mb lf .main) P A symTab oracle m₀).state 0 = some (m₀, 0) := rfl
  have hst := Sel.machRun_state_add h0 hL
  rw [Nat.zero_add] at hst
  have hcnt := Sel.entryCount_none (Sel.ownRun linux (oC k c mb lf .main) P A symTab oracle m₀)
    (k := 0) (n := (counts k c mb (lf.live P)).entry P) fun i hi => by
      obtain ⟨t, ht⟩ := Sel.M_run_mid (A := arch) (abi := linux) (oracle := oracle) (m' := m₁) (m := m₀)
        (c := 0) (n' := i) (by rw [Nat.zero_add]; exact hL) (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add h0 ht)).trans
        (Sel.quiet_of_noCall (P := P) (AP := A) (symTab := symTab) L.quiet i hi _ ht)
  rw [Nat.zero_add] at hcnt
  -- the entry sequence keeps every byte outside the stack region
  obtain ⟨m₁W, _, _, _, _, LW, -⟩ := sim_entryW (pl := {}) hsel hcm
    ⟨init_restrict hI, trivial, fun _ _ h => h.elim⟩ (oracle := oracle)
    (so := (Sel.ownRun linux (oC k c mb lf .main) P A symTab oracle m₀).oracle) 0
  have hLW : M.run oracle ({ m₀ with mem := m₀.mem.restrict (footW lo N) }, 0)
      ((counts k c mb (lf.live P)).entry P) = some (m₁W, (counts k c mb (lf.live P)).entry P) := by
    have h := LW.run; simp only [Nat.zero_add] at h; exact h
  have hout := run_keepsOut (by have := hI.region.top; omega) hL hLW
  exact ⟨m₁, hL, L.all.mono fun x ⟨i, h1, h2, h3⟩ => Sel.spBound_of_match hM h1 h2 h3, ⟨fn, f, a, j, hM⟩,
    ⟨⟨hI.distinct, _, ((oC k c mb lf .main).flex P).refl _, ⟨hst, rfl, (hcnt.trans rfl).symm⟩,
      fn, f, a, j, hM⟩, ⟨nofun, nofun, nofun, nofun⟩, hout⟩⟩

/-- The start state of the entry module's machine run: the loader's start `Init` of the selected
code with `main` at the bottom, in a memory of the context (evidence). -/
structure EStart (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (es : List Export) (costModel : CostModel) (Ct : Sel.Cert) (m₀ : Millipede.X64.State) : Prop where
  /-- what the open run below `main` needs -/
  hyp : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct .main (fun _ => false)
  /-- the loader's start of the selected code -/
  init : Millipede.X64.Init k c P A symTab lo N m₀
  /-- the loader's memory is in the context -/
  ctx : Ctx m₀.mem
  /-- the budget certificate gives `main`'s entry a potential, as the emit check requires -/
  pot0 : (Ct P.main 0).isSome = true

open Millipede.X64 in
/-- From the start, `main`'s entry sequence runs to a state related to Lin's start by `ORc`, within
the open bound, with the potential of `main`'s entry. -/
theorem EStart.entry {m₀ : State} (S : EStart k c mb P A symTab lo N lf Ctx es costModel Ct m₀) (oracle : Oracle) :
    ∃ m₁, M.run oracle (m₀, 0) ((counts k c mb (lf.live P)).entry P) =
        some (m₁, (counts k c mb (lf.live P)).entry P) ∧
      ORc k c mb P A symTab lo N lf Ctx Ct .main [] [] oracle m₀ (mainLin k c mb lf P A symTab lo N oracle m₀)
        (m₁, (counts k c mb (lf.live P)).entry P)
        (Sel.pot P Ct (mainLin k c mb lf P A symTab lo N oracle m₀)) ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P .main) lo N) (m₀, 0)
        ((counts k c mb (lf.live P)).entry P) := by
  have H := S.hyp
  obtain ⟨m₁, hst, hall, ⟨fn, f, a, j, hM⟩, hX⟩ := main_begin H.sel (H.code P.main H.own) S.init
    (oracle := oracle)
  have hF : Memory.Frame m₀.mem m₁.mem := run_frame _ _ _ hst
  refine ⟨m₁, hst, Or.inl ⟨hX, rfl, ⟨by simpa [Lin.Prog.init] using S.pot0, trivial⟩, rfl,
    H.stable _ _ hF S.ctx⟩, ?_⟩
  exact hall.mono fun x hx => H.osp x hx

/-- The relation of the entry module's simulation, from the machine state `m₀` at the loader's
start and with the entry cost `E` (proof-only). The Lin state is reached by the open run from
Lin's start, the machine state by `K` steps from `m₀` that all keep the stack within the open
bound, and either the two are related by `ORc` with the machine's count plus the potential at most
`E` plus the open clock, the index being the silent instructions ahead, or both are still at the
start. -/
def ERel (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (es : List Export) (costModel : CostModel) (Ct : Sel.Cert) (oracle : Oracle) (m₀ : Millipede.X64.State)
    (E : Int) (i : Nat) (s : Lin.State) (t : Millipede.X64.M.State) : Prop :=
  (∃ n, (mainSem k P es costModel).run oracle (mainLin k c mb lf P A symTab lo N oracle m₀) n = some s) ∧
  (∃ K, Millipede.X64.M.run oracle (m₀, 0) K = some t ∧
    Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle (OSp k c P es (botRoot P .main) lo N)
      (m₀, 0) K) ∧
  ((∃ q, ORc k c mb P A symTab lo N lf Ctx Ct .main [] [] oracle m₀ s t q ∧ (t.2 : Int) + q ≤ E + s.clock ∧
      (s.world.halted = false → i = Sel.ticksAt P s)) ∨
    (s = mainLin k c mb lf P A symTab lo N oracle m₀ ∧ t = (m₀, 0) ∧
      Sel.ticksAt P (mainLin k c mb lf P A symTab lo N oracle m₀) < i))

open Millipede.X64 in
/-- The entry module's simulation: the machine without its instruction counter simulates the open
run of `main` from Lin's start, when every state of that run satisfies `OInv`. -/
def entrySim {m₀ : State} (S : EStart k c mb P A symTab lo N lf Ctx es costModel Ct m₀) (oracle : Oracle)
    (hinv : ∀ n x, (mainSem k P es costModel).run oracle (mainLin k c mb lf P A symTab lo N oracle m₀) n =
      some x → OInv k c P es (botRoot P .main) oracle x) :
    FwdSim (mainSem k P es costModel) (Sel.Mu (A := arch) linux) oracle where
  Idx := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  R := ERel k c mb P A symTab lo N lf Ctx es costModel Ct oracle m₀
    ((counts k c mb (lf.live P)).entry P + Sel.pot P Ct (mainLin k c mb lf P A symTab lo N oracle m₀))
  factor := 0
  events_eq := by
    intro i s t h
    rcases h.2.2 with ⟨q, hR, -⟩ | ⟨rfl, rfl, -⟩
    · show s.world.events = t.1.world.events; rw [hR.world]
    · show World.init.events = m₀.world.events; rw [S.init.world]
  step := by
    intro i s t s' hE hs
    obtain ⟨⟨r, hr⟩, ⟨K, hK, hKall⟩, hrel⟩ := hE
    have hr' : (mainSem k P es costModel).run oracle (mainLin k c mb lf P A symTab lo N oracle m₀) (r + 1) =
        some s' := by
      rw [Sem.run_add_of hr 1]; exact Sem.run_one hs
    have H := S.hyp
    rcases hrel with ⟨q, hR, hle, hi⟩ | ⟨rfl, rfl, hi⟩
    · cases hh : s.world.halted with
      | true =>
        -- a related state that has halted stutters, and the halted machine steps to itself
        have hss : s' = s := by
          change ostep _ _ _ oracle s = some s' at hs
          simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
        subst hss
        have hth : t.1.world.halted = true := by rw [hR.world]; exact hh
        have h1 : M.run oracle t 1 = some t := Sem.run_one (Sel.M_step_halted linux hth)
        refine ⟨i, t, 1, (Sel.Mu_run (A := arch) (abi := linux) oracle 1 t).trans h1,
          ⟨⟨r + 1, hr'⟩, ⟨K + 1, ?_, ?_⟩, Or.inl ⟨q, hR, hle, fun h => absurd hh (by rw [h]; decide)⟩⟩,
          Or.inl Nat.one_pos, by simp⟩
        · rw [Sem.run_add_of hK]; exact h1
        · have hq := hKall K (Nat.le_refl _) t hK
          exact hKall.add hK (Sel.RunAll.one hq (Sel.M_step_halted linux hth) hq)
      | false =>
        obtain ⟨n, t', q', hrun, hR', hle', hall, -, hprog⟩ :=
          orc_step H (by simp) hR (hKall K (Nat.le_refl _) t hK) (hinv r s hr) (fun _ => .nil) hs
        refine ⟨Sel.ticksAt P s', t', n, (Sel.Mu_run (A := arch) (abi := linux) oracle n t).trans hrun,
          ⟨⟨r + 1, hr'⟩, ⟨K + n, by rw [Sem.run_add_of hK]; exact hrun, hKall.add hK hall⟩,
            Or.inl ⟨q', hR', by omega, fun _ => rfl⟩⟩, ?_, by simp⟩
        rw [hi hh]
        by_cases h0 : n = 0
        · exact Or.inr (hprog hh h0)
        · exact Or.inl (by omega)
    · obtain ⟨m₁, hst, hR₁, hall₁⟩ := S.entry oracle
      have hsp₁ : OSp k c P es (botRoot P .main) lo N m₁ :=
        hall₁ _ (Nat.le_refl _) _ hst
      obtain ⟨n, t', q', hrun, hR', hle', hall, -, hprog⟩ :=
        orc_step H (by simp) hR₁ hsp₁ (hinv 0 _ rfl) (fun _ => .nil) hs
      have hrun' : M.run oracle (m₀, 0) ((counts k c mb (lf.live P)).entry P + n) = some t' := by
        rw [Sem.run_add_of hst]; exact hrun
      refine ⟨Sel.ticksAt P s', t', _ + n, (Sel.Mu_run (A := arch) (abi := linux) oracle _ (m₀, 0)).trans hrun',
        ⟨⟨1, by rw [Sem.run_one hs]⟩, ⟨_, hrun', hall₁.add hst hall⟩,
          Or.inl ⟨q', hR', ?_, fun _ => rfl⟩⟩, ?_, by simp⟩
      · have h0 : (mainLin k c mb lf P A symTab lo N oracle m₀).clock = 0 := rfl
        simp only [h0] at hle'
        push_cast at hle' ⊢
        omega
      · by_cases h0 : n = 0
        · exact Or.inr (by have := hprog rfl h0; omega)
        · exact Or.inl (by omega)

open Millipede.X64 in
/-- The entry module from the loader's start. When the open run of `main` from Lin's start never
gets stuck and every one of its states satisfies `OInv`, the machine started from `m₀` never gets
stuck, produces the open run's events, keeps every state's stack within the open bound of `main`,
and at every state `s` of the open run there is a machine state related to `s` by `ORc` whose
instruction count plus the potential is at most the open clock of `s` plus `main`'s entry sequence
and its certified entry potential. -/
theorem orun_main {m₀ : State} (S : EStart k c mb P A symTab lo N lf Ctx es costModel Ct m₀) (oracle : Oracle)
    (hinv : ∀ n x, (mainSem k P es costModel).run oracle (mainLin k c mb lf P A symTab lo N oracle m₀) n =
      some x → OInv k c P es (botRoot P .main) oracle x)
    (hns : (mainSem k P es costModel).NeverStuck oracle (mainLin k c mb lf P A symTab lo N oracle m₀)) :
    M.NeverStuck oracle (m₀, 0) ∧
      TraceEq ((mainSem k P es costModel).traceAt oracle (mainLin k c mb lf P A symTab lo N oracle m₀))
        (M.traceAt oracle (m₀, 0)) ∧
      (∀ n t, M.run oracle (m₀, 0) n = some t → OSp k c P es (botRoot P .main) lo N t.1) ∧
      ∀ d s, (mainSem k P es costModel).run oracle (mainLin k c mb lf P A symTab lo N oracle m₀) d = some s →
        ∃ e t q, M.run oracle (m₀, 0) e = some t ∧ ORc k c mb P A symTab lo N lf Ctx Ct .main [] [] oracle m₀ s t q ∧
        (t.2 : Int) + q ≤ (counts k c mb (lf.live P)).entry P +
          Sel.pot P Ct (mainLin k c mb lf P A symTab lo N oracle m₀) + s.clock := by
  let sim := entrySim S oracle hinv
  have h0 : sim.R (Sel.ticksAt P (mainLin k c mb lf P A symTab lo N oracle m₀) + 1)
      (mainLin k c mb lf P A symTab lo N oracle m₀) (m₀, 0) :=
    ⟨⟨0, rfl⟩, ⟨0, rfl, Sel.RunAll.zero (by
      show (Sel.wa lo N - m₀.regs.gpr .rsp).toNat ≤ _; rw [S.init.sp]; simp)⟩,
      Or.inr ⟨rfl, rfl, Nat.lt_succ_self _⟩⟩
  refine ⟨fun n => (Sel.Mu_run (A := arch) (abi := linux) oracle n (m₀, 0)) ▸ sim.neverStuck h0 hns n, ?_, ?_, ?_⟩
  · have := sim.traceEq (Sel.Mu_mono (A := arch) (abi := linux) laws) h0 hns
    have e : (Sel.Mu (A := arch) linux).traceAt oracle ((m₀, 0) : M.State) = M.traceAt oracle ((m₀, 0) : M.State) :=
      funext fun n => Sel.Mu_traceAt (A := arch) (abi := linux) oracle _ n
    exact e ▸ this
  · intro n t ht
    obtain ⟨_, s', t', -, m, -, h₂, ⟨-, ⟨K, hK, hKall⟩, -⟩, h₄⟩ := sim.reach n _ _ _ h0 hns
    replace h₂ : M.run oracle (m₀, 0) m = some t' := (Sel.Mu_run (A := arch) (abi := linux) oracle m (m₀, 0)).symm.trans h₂
    by_cases hnK : n ≤ K
    · exact hKall n hnK t ht
    · -- the machine has halted at `K`, so every later state is the one at `K`
      have hm : M.run oracle t' (m - K) = some t' := by
        have := Sem.run_add (S := M) oracle (m₀, 0) K (m - K)
        rw [Nat.add_sub_cancel' (by omega), h₂, hK] at this
        exact this.symm
      have hh := run_self_halted hm (by omega)
      have hn : M.run oracle (m₀, 0) n = some t' := by
        rw [show n = K + (n - K) by omega, Sem.run_add_of hK]; exact Sel.M_run_halted linux hh _
      rw [hn] at ht; cases ht
      exact hKall K (Nat.le_refl _) _ hK
  · intro d s hd
    obtain ⟨i', t', e, he, ⟨-, ⟨K, hK, -⟩, hrel⟩, -, -, -⟩ := sim.star d h0 hd
    rcases hrel with ⟨q, hR, hle, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨K, t', q, hK, hR, hle⟩
    · obtain ⟨m₁, hst, hR₁, -⟩ := S.entry oracle
      exact ⟨_, _, _, hst, hR₁, by simp [Lin.Prog.init]⟩

end Entry

end Millipede.Comp.X64
