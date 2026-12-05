module

public import Millipede.Target.X64.Lent.Step

@[expose] public section

/-!
# A step on live blocks with lent blocks beside them

A Lin step whose accesses lie in live blocks is matched by the selected code from a machine state
related by `MatchL` (`stepPlain`), and the lent blocks stay related after it. The old simulation
runs the step from the machine state with write permission kept only on the stack region, so the
run cannot store into a lent block, and `run_narrow` moves the run to the real state.

The narrowed state does not lie in the program's machine run from its start, which the old
simulation asks of its states, so the step is rebased. A fresh machine run starts from the
narrowed state at clock `0`, and Lin's stack oracle and call count are replaced by that run's
oracle and zero (`rebase`). A Lin step reads the oracle only at a call, at its call count
(`step_rebase`). The fresh run and the real run from the program's start agree step by step on
registers, bytes, counted entries and fills (`ownRun_rebase_state`, `ownRun_rebase_entryAt`), so
the fresh run's first fill is the fill the real run reads at Lin's call count
(`ownRun_rebase_oracle`), and the rebased step reaches the rebased successor.

Theorem map: `step_rebase`, `matchAt_rebase` and `flex_rebase` move Lin's side to the rebased
state; `ownRun_rebase_state` gives `ownRun_rebase_entryAt`, which gives `ownRun_rebase_count` and
`ownRun_rebase_oracle`; with `casesOwnP`, `run_narrow`, `run_shift`, `matchAt_perm`, `step_heapOut` and
`lentOk_keep` they give `stepPlain`.
-/

namespace Millipede.Sel

/-- Lin state `s` with stack oracle `O` and call count `k`. -/
def rebase (O : StackOracle) (k : Nat) (s : Lin.State) : Lin.State :=
  { s with blocks := { s.blocks with oracle := O, calls := k } }

/-- How one Lin step from `s` to `s'` relates to the step from `s` rebased to oracle `O` and
count `k`, which reaches `s''`. This is proof-only evidence. -/
structure RebaseStep (O : StackOracle) (k : Nat) (s s' s'' : Lin.State) : Prop where
  /-- the rebased step reaches the same function -/
  fn : s''.fn = s'.fn
  /-- the rebased step reaches the same position -/
  pc : s''.pc = s'.pc
  /-- the rebased step reaches the same world -/
  world : s''.world = s'.world
  /-- the step does not decrease the call count -/
  calls_le : s.blocks.calls ≤ s'.blocks.calls
  /-- the rebased step counts as many calls -/
  calls : s''.blocks.calls = k + (s'.blocks.calls - s.blocks.calls)
  /-- the step keeps the stack oracle -/
  oracle : s'.blocks.oracle = s.blocks.oracle
  /-- when `O` agrees at a counted call, the rebased step reaches the rebased successor -/
  agree : (s.blocks.calls < s'.blocks.calls → O k = s.blocks.oracle s.blocks.calls) →
    s'' = rebase O (k + (s'.blocks.calls - s.blocks.calls)) s'

/-- A Lin step reads the stack oracle only at a call, at the call count before it, and otherwise
only adds one to the count, so the step from the state rebased to any oracle and count succeeds as
`RebaseStep` says. -/
theorem step_rebase {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s s' : Lin.State}
    (h : Lin.step costModel P oracle s = some s') (O : StackOracle) (k : Nat) :
    ∃ s'', Lin.step costModel P oracle (rebase O k s) = some s'' ∧ RebaseStep O k s s' s'' := by
  -- an access check reads only the reachable blocks
  have key : ∀ (b : Blocks) fr (i : Lin.Instr),
      i.memOk { b with oracle := O, calls := k } fr = i.memOk b fr := by
    intro b
    have hx : ∀ (as : List Flat.ExtArg) fr,
        Lin.extMemOk { b with oracle := O, calls := k } fr as = Lin.extMemOk b fr as := by
      intro as fr; induction as with
      | nil => rfl
      | cons a as ih => cases a <;> simp only [Lin.extMemOk, ih] <;> rfl
    intro fr i; cases i <;> first | rfl | exact hx _ _
  unfold Lin.step at h ⊢
  simp only [rebase]
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true, Option.some.injEq] at h ⊢; subst h
    exact ⟨_, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp, rfl, fun _ => by simp [rebase]⟩
  simp only [hw] at h ⊢
  cases hf : P.funs[s.fn]? with
  | none => simp only [hf] at h; cases h
  | some fn =>
  simp only [hf] at h ⊢
  cases hi : fn.code[s.pc]? with
  | none => simp only [hi] at h; cases h
  | some i =>
  simp only [hi, key] at h ⊢
  cases hm : i.memOk s.blocks s.frame
  · simp only [hm] at h; cases h
  simp only [hm, ite_true] at h ⊢
  cases i <;> simp only [Lin.exec, Option.some.injEq, Bool.false_eq_true, ite_false] at h ⊢
  case call f args d =>
    subst h
    refine ⟨_, rfl, rfl, rfl, rfl, Nat.le_succ _, by simp [Blocks.push], rfl, fun hO => ?_⟩
    have h0 := hO (by simp [Blocks.push])
    simp only [rebase, Blocks.push, Blocks.enterHeap, Blocks.calleeBase, h0]
    simp
  case ret =>
    cases hst : s.stack with
    | nil => simp only [hst] at h; cases h
    | cons a st =>
      simp only [hst, Option.some.injEq] at h ⊢; subst h
      refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun _ => ?_⟩ <;>
        cases hsv : s.blocks.saved <;> simp_all [Blocks.pop, rebase]
  all_goals (subst h; exact ⟨_, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp, rfl, fun _ => by simp [rebase]⟩)

/-- `MatchAt` reads neither the stack oracle nor the call count, so it holds of the rebased
state. -/
theorem matchAt_rebase {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : MState A.isa.Regs}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (O : StackOracle) (k : Nat) :
    MatchAt C P AP symTab lo N (rebase O k s) m fn f a j :=
  ⟨hM.1, hM.2, hM.3, hM.4, hM.5, hM.6, hM.7, hM.8, hM.9, hM.10, hM.11, hM.12, hM.13, hM.14,
    hM.15, hM.16, hM.17, hM.18, hM.19⟩

/-- The program's position does not depend on the blocks, so ticks agree at equal positions. -/
theorem ticksAt_congr {P : Lin.Prog} {s t : Lin.State} (hfn : t.fn = s.fn) (hpc : t.pc = s.pc) :
    ticksAt P t = ticksAt P s := by
  simp only [ticksAt, hfn, hpc]

end Millipede.Sel

namespace Millipede.X64

open Sel Memory

section Rebase
variable {C : Sel.Conv arch} {P : Lin.Prog} {A : Asm.Prog arch} {symTab : String → Option UInt64}
  {oracle : Oracle} {m₀ m : State} {cy : Nat} {W : UInt64 → Bool}

/-- Each state of the machine run from `m` with write permission kept only where `W` says, at
clock `0`, is a state of the program's machine run from `m₀` `cy` steps later, with a wider
memory, when that run is at `m` at step `cy`. -/
theorem ownRun_rebase_state (hR : (ownRun linux C P A symTab oracle m₀).state cy = some (m, cy))
    {j : Nat} {y : M.State}
    (hj : (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).state j = some y) :
    ∃ mem, M.run oracle (m, cy) j = some ({ y.1 with mem := mem }, cy + y.2) ∧
      (ownRun linux C P A symTab oracle m₀).state (cy + j) = some ({ y.1 with mem := mem }, cy + y.2) ∧
      Narrow y.1.mem mem := by
  obtain ⟨mem, h1, h2⟩ := run_narrow j (p := ({ m with mem := m.mem.restrict W }, 0))
    (restrict_narrow m.mem W) ((ownRun_state C P A symTab oracle _ j).symm.trans hj)
  -- the run from `m` at clock `cy` is the run from clock `0` shifted
  have hrun : M.run oracle (m, cy) j = some ({ y.1 with mem := mem }, cy + y.2) := by
    have hs := run_shift oracle cy j m 0
    rw [Nat.zero_add] at hs
    have h1' : M.run oracle (m, 0) j = some ({ y.1 with mem := mem }, y.2) := h1
    rw [hs, h1']
    exact congrArg some (Prod.ext rfl (Nat.add_comm _ _))
  refine ⟨mem, hrun, ?_, h2⟩
  have hc : M.run oracle (m₀, 0) cy = some (m, cy) := (ownRun_state C P A symTab oracle m₀ cy).symm.trans hR
  rw [ownRun_state]
  exact (Sem.run_add_of (S := M) hc j).trans hrun

/-- The fresh run from the narrowed state and the program's machine run `cy` steps later count
the same entries and read the same fills. -/
theorem ownRun_rebase_entryAt (hR : (ownRun linux C P A symTab oracle m₀).state cy = some (m, cy))
    {j : Nat} {y : M.State}
    (hj : (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).state j = some y) :
    (ownRun linux C P A symTab oracle m₀).entryAt (cy + j) =
        (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).entryAt j ∧
      ∀ x, (ownRun linux C P A symTab oracle m₀).state (cy + j) = some x →
        (ownRun linux C P A symTab oracle m₀).fillOf x =
          (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).fillOf y := by
  obtain ⟨mem, -, hw, hn⟩ := ownRun_rebase_state hR hj
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [MachineRun.entryAt, hj, hw]
    show Sel.ownEntry P A symTab { y.1 with mem := mem } = Sel.ownEntry P A symTab y.1
    simp only [Sel.ownEntry, callAt_narrow hn]
  · rw [hw] at hx; cases hx
    show Sel.ownFill C P A symTab { y.1 with mem := mem } = Sel.ownFill C P A symTab y.1
    simp only [Sel.ownFill, callAt_narrow hn, ← hn.bytes]

/-- Up to any step the fresh run reaches, the program's machine run counts the entries it had
counted at step `cy` and the fresh run's. -/
theorem ownRun_rebase_count (hR : (ownRun linux C P A symTab oracle m₀).state cy = some (m, cy))
    {e : Nat} {y : M.State}
    (he : (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).state e = some y) :
    ∀ j, j ≤ e → (ownRun linux C P A symTab oracle m₀).entryCount (cy + j) =
      (ownRun linux C P A symTab oracle m₀).entryCount cy +
        (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).entryCount j
  | 0, _ => rfl
  | j + 1, hj => by
    have hs : (M.run oracle ({ m with mem := m.mem.restrict W }, 0) j).isSome :=
      Sem.run_isSome_of_le (S := M) (k := j) (n := e) (by omega)
        (by rw [(ownRun_state C P A symTab oracle _ e).symm.trans he]; rfl)
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hs
    replace hy' := (ownRun_state C P A symTab oracle _ j).trans hy'
    rw [← Nat.add_assoc]
    simp only [MachineRun.entryCount, ownRun_rebase_count hR he j (by omega),
      (ownRun_rebase_entryAt hR hy').1]
    omega

/-- When the fresh run counts an entry before a step it reaches, its first fill is the fill that
the program's machine run reads at its count of entries at step `cy`. -/
theorem ownRun_rebase_oracle (hR : (ownRun linux C P A symTab oracle m₀).state cy = some (m, cy))
    {e : Nat} {y : M.State}
    (he : (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).state e = some y)
    (hn : 0 < (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).entryCount e) :
    (ownRun linux C P A symTab oracle { m with mem := m.mem.restrict W }).oracle 0 =
      (ownRun linux C P A symTab oracle m₀).oracle
        ((ownRun linux C P A symTab oracle m₀).entryCount cy) := by
  obtain ⟨k, hk, hent, hc⟩ := entry_of_lt_count _ hn
  have hs : (M.run oracle ({ m with mem := m.mem.restrict W }, 0) k).isSome :=
    Sem.run_isSome_of_le (S := M) (Nat.le_of_lt hk)
      (by rw [(ownRun_state C P A symTab oracle _ e).symm.trans he]; rfl)
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hs
  replace hy' := (ownRun_state C P A symTab oracle _ k).trans hy'
  obtain ⟨mem, -, hw, -⟩ := ownRun_rebase_state hR hy'
  obtain ⟨hea, hfa⟩ := ownRun_rebase_entryAt hR hy'
  have h1 := MachineRun.oracle_at _ hent hy'
  have h2 := MachineRun.oracle_at _ (hea.trans hent) hw
  rw [hc] at h1
  rw [ownRun_rebase_count hR he k (Nat.le_of_lt hk), hc, Nat.add_zero, hfa _ hw] at h2
  rw [h1, h2]

end Rebase

section Plain
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- x64's package of the old simulation on Linux below the bottom activation `bt`, without
start states: its relation is `MatchAt` up to dead locations, at a state in the program's machine
run. -/
noncomputable abbrev plainPkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) :
    Sel.SimPkg (A := arch) linux P :=
  Sel.pkg linux (conv k c mb {} bt lf) P A symTab lo N ((conv k c mb {} bt lf).flex P) (fun _ => False)
    (counts k c mb (lf.live P)) 0

/-- The relation of a Lin state `s` with lent blocks to the machine state `t` in the machine run
from `m₀`, below the bottom activation `bt`, with the writable lent ranges `wr` (evidence): the
relation of `plainPkg` holds of `s` without its lent blocks, its lent blocks are related as `LentOk`
says, and outside the stack region the machine holds Lin's bytes. -/
def LentRel (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn)
    (wr : List (UInt64 × Nat)) (oracle : Oracle) (m₀ : State) (s : Lin.State) (t : M.State) : Prop :=
  (plainPkg k c mb P A symTab lo N bt lf).Match oracle m₀ (strip s) t ∧
    LentOk lo N wr s t.1.mem ∧ MemOut lo N s t.1.mem

/-- What the machine does for one Lin step from `s` to `s'` from machine state `m` at clock `cy`:
it runs `n` steps to a state related to `s'`, or to a halted world equal to Lin's when Lin halts.
The step makes progress, every state is within the stack bound, `n` is within the instruction's
count, and every state before the end runs the program's own code. -/
def LentStepOut (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn)
    (wr : List (UInt64 × Nat)) (oracle : Oracle) (m₀ : State) (s s' : Lin.State) (m : State)
    (cy : Nat) : Prop :=
  ∃ n m', M.run oracle (m, cy) n = some (m', cy + n) ∧
    (LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s' (m', cy + n) ∨
      (s'.world.halted = true ∧ m'.world = s'.world)) ∧
    (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) ∧
    Sel.RunAll (A := arch) linux oracle (SpBound (conv k c mb {} bt lf) P lo N) (m, cy) n ∧
    (∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
      n ≤ (counts k c mb (lf.live P)).ins P s.fn s.pc fn ins) ∧
    Sel.OwnBefore linux P A symTab oracle m cy n

/-- Related states stay related when both are rebased to the same oracle and count, because the
relation compares their blocks only for equality. -/
theorem flex_rebase {bt : Sel.Bottom} {s t : Lin.State} (h : ((conv k c mb {} bt lf).flex P).R s t)
    (O : StackOracle) (n : Nat) : ((conv k c mb {} bt lf).flex P).R (rebase O n s) (rebase O n t) := by
  change RegAlloc.Live.R P (lf.live P) s t at h
  change RegAlloc.Live.R P (lf.live P) (rebase O n s) (rebase O n t)
  cases hlv : lf.live P with
  | some lv =>
    simp only [RegAlloc.Live.R, hlv] at h ⊢
    exact ⟨h.fn, h.pc, h.mem, h.world, h.clock, h.frame, h.stack, by simp only [rebase, h.blocks]⟩
  | none => simp only [RegAlloc.Live.R, hlv] at h ⊢; subst h; rfl

/-- A Lin step whose accesses lie in live blocks, from a state related by `LentRel`, is matched as
`LentStepOut` says: either the successor is related again, or Lin halts with the machine's world.
The proof runs the old simulation (`casesOwnP`) from the state with write permission kept only on
the stack region, at clock `0` of a fresh machine run, with Lin's state rebased to that run's oracle
and count zero. The run is moved to the real memory by `run_narrow` and to clock `cy` by
`run_shift`; at a call the fresh run's first fill is the real run's fill at Lin's count, so the
rebased Lin step is the rebased real step. The narrowed run stores only in the region, and Lin's
step only in live blocks, which lie in the region, so every byte outside the region is kept by
both and the lent blocks stay related (`lentOk_keep`). -/
theorem stepPlain {bt : Sel.Bottom} {costModel : CostModel} (hk : KC k c)
    (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf) (hsize : Sel.CodeSized P A)
    (hB : (conv k c mb {} bt lf).need P ≤ 8 * N) {oracle : Oracle} {m₀ : State} {s s' : Lin.State}
    {m : State} {cy : Nat} {wr : List (UInt64 × Nat)}
    (hM : LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s (m, cy))
    (hlive : ∀ fn i, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
      i.memOk (strip s).blocks s.frame = true)
    (hs : Lin.step costModel P oracle s = some s') (hcc : Sel.CallsCode P s) :
    LentStepOut k c mb P A symTab lo N bt lf wr oracle m₀ s s' m cy := by
  obtain ⟨⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩, hL, hMO⟩ := hM
  have htop := hMa.region.top
  -- the stripped state steps to the stripped successor, and so does its related state `u`
  have hs0 : Lin.step costModel P oracle (strip s) = some (strip s') := by
    rw [step_strip hlive, hs]; rfl
  obtain ⟨u', hu, hR'⟩ := ((conv k c mb {} bt lf).flex P).step hR hs0
  obtain ⟨hfn, hpc, -⟩ := ((conv k c mb {} bt lf).flex P).same hR
  obtain ⟨hfn', hpc', hwd'⟩ := ((conv k c mb {} bt lf).flex P).same hR'
  -- the fresh run from the narrowed state, and `u` rebased to its oracle and count zero
  let mn : State := { m with mem := m.mem.restrict (footW lo N) }
  let Fr := ownRun linux (conv k c mb {} bt lf) P A symTab oracle mn
  obtain ⟨s'', hs'', hRb⟩ := step_rebase hu Fr.oracle 0
  have hW : ∀ i, i < 8 * N → footW lo N (UInt64.ofNat (lo + i)) = true := fun i hi => by
    simp only [footW, decide_eq_true_eq, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hMn := matchAt_rebase (matchAt_restrict hMa (footW lo N) hW trivial nofun) Fr.oracle 0
  obtain ⟨n, m'', h1, h2, h3, h4, h5, h6⟩ :=
    Sel.Cases.step_own asmLaws hsel.sel hwf
      (casesOwnP hk platOk_linux hsel hwf (by simpa using hB) ⟨rfl, rfl⟩) oracle costModel
      _ s'' mn 0 trivial _ (((conv k c mb {} bt lf).flex P).refl _) fn f a j hMn
      ⟨rfl, rfl, rfl⟩ (Sel.ownFill_ok (abi := linux) hd hsize) hs''
      (fun fn g args d hf hi => hcc fn g args d (hfn ▸ hf) (hpc ▸ hi))
  -- the fresh run's end, moved to the real memory and clock
  have hFn : Fr.state n = some (m'', 0 + n) := (ownRun_state _ P A symTab oracle mn n).trans h1
  obtain ⟨mw, hrun, hRn, hnw⟩ := ownRun_rebase_state hRA.state hFn
  rw [Nat.zero_add] at hrun hRn
  have hF : Memory.Frame m.mem mw := run_frame n _ _ hrun
  refine ⟨n, { m'' with mem := mw }, hrun, ?_, fun h0 => ?_, ?_, fun fn' ins hf hi => ?_, ?_⟩
  rotate_left
  · -- ticks: the rebased successor is at the successor's position
    have := h3 h0
    rwa [ticksAt_congr (hRb.fn.trans hfn') (hRb.pc.trans hpc'),
      ticksAt_congr (P := P) (s := s) (t := rebase Fr.oracle 0 u) hfn hpc] at this
  · -- the stack bound along the narrowed run holds along the real run, shifted to clock `cy`
    have hall := runAll_narrow (Q := SpBound (conv k c mb {} bt lf) P lo N)
      (fun x y hxy hx => by unfold SpBound at hx ⊢; rwa [← hxy]) (restrict_narrow m.mem (footW lo N))
      h4 (by rw [h1]; rfl)
    intro i hi t' ht'
    have hsh := run_shift oracle cy i m 0
    rw [Nat.zero_add] at hsh
    rw [hsh] at ht'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht'
    exact hall i hi t ht
  · have := h5 fn' ins (hfn ▸ hf) (hpc ▸ hi)
    rwa [show (rebase Fr.oracle 0 u).fn = s.fn from hfn,
      show (rebase Fr.oracle 0 u).pc = s.pc from hpc] at this
  · -- the narrowed run and the real run have the same registers, so both run own code
    intro i hi t' ht'
    have hsh := run_shift oracle cy i m 0
    rw [Nat.zero_add] at hsh
    rw [hsh] at ht'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht'
    exact runBefore_narrow (p := (mn, 0)) (fun _ _ h hx => h ▸ hx) (restrict_narrow m.mem (footW lo N))
      h6 (by rw [h1]; rfl) i hi t ht
  · rcases h2 with ⟨w, hRw, hRAw, fn', f', a', j', hMw⟩ | ⟨hh, hw⟩
    rotate_left
    · have hws : s''.world = s'.world := hRb.world.trans hwd'
      exact Or.inr ⟨hws ▸ hh, hw.trans hws⟩
    -- the fresh run counted a call exactly when Lin did, so at a call the oracles agree
    have hbw := ((conv k c mb {} bt lf).flex P).blocks hRw
    have hcw : s''.blocks.calls = Fr.entryCount n := by
      rw [← hbw]; have hc := hRAw.calls; rw [Nat.zero_add] at hc; exact hc
    have hag : u.blocks.calls < u'.blocks.calls → Fr.oracle 0 = u.blocks.oracle u.blocks.calls :=
      fun hlt => by
        rw [hRA.oracle, hRA.calls]
        exact ownRun_rebase_oracle hRA.state hFn (show 0 < Fr.entryCount n by rw [← hcw, hRb.calls]; omega)
    have heq := hRb.agree hag
    have hcount := ownRun_rebase_count hRA.state hFn n (Nat.le_refl _)
    have hu'o := hRb.oracle.trans hRA.oracle
    -- the successor's related state, rebased back to the real run
    have hback : rebase u'.blocks.oracle u'.blocks.calls s'' = u' := by
      rw [heq]; rfl
    -- the bytes outside the stack region are kept by the machine and by Lin
    have hout : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
        mw.bytes y = m.mem.bytes y ∧ s'.mem y = s.mem y := by
      intro y hy
      have hwy : mn.mem.writable y = false := by
        simp only [mn, Memory.restrict_writable, footW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine Or.inr fun ⟨h1, h2⟩ => hy ?_
        simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
        have := y.toNat_lt
        rw [Nat.mod_eq_of_lt (a := lo) (by omega)]
        omega
      refine ⟨(congrFun hnw.bytes y).symm.trans ((run_frame n _ _ h1).2.2 y hwy), ?_⟩
      have hl := step_heapOut (lo := lo) (N := N) (by omega) hu
        (fun fn₁ _ _ _ _ _ hf hi => by
          rw [hMa.hfn] at hf; cases hf; exact extShape_of hk hsel hwf hMa hB hi)
        (reach_win_of hMa) (fun blk hb => reach_win_of hMw blk (by rw [hbw, heq]; exact hb)) y hy
      rw [flex_mem hR', flex_mem hR] at hl
      exact hl
    refine Or.inl ⟨⟨hd, rebase u'.blocks.oracle u'.blocks.calls w,
      ((conv k c mb {} bt lf).flex P).trans hR' (hback ▸ flex_rebase hRw _ _),
      ⟨hRn, hu'o, ?_⟩, fn', f', a', j', ?_⟩,
      lentOk_keep htop hL (Lin.step_lent hs) hF hout,
      fun y hy => by rw [show mw.bytes y = _ from (hout y hy).1, (hout y hy).2]; exact hMO y hy⟩
    · show u'.blocks.calls = _
      have := hRb.calls_le
      have key : u'.blocks.calls = u.blocks.calls + Fr.entryCount n := by
        rw [← hcw, hRb.calls]; omega
      rw [hcount]; rw [hRA.calls] at key; exact key
    · exact matchAt_perm (matchAt_rebase hMw _ _) rfl rfl hnw.bytes.symm (Memory.Frame.wxorx hF hMa.wx)
        (loaded_frame hMa.loaded hMa.wx hF)
        ⟨fun i hi => ⟨(hnw.readable _).symm.trans (hMw.region.rw i hi).1,
          hnw.writable _ (hMw.region.rw i hi).2⟩, htop⟩ trivial nofun

end Plain

end Millipede.X64
