module

public import Millipede.Target.X64.Lent.Rebase
public import Millipede.Target.X64.Lent.Ext

@[expose] public section

/-!
# The one-step simulation of a Lin state with lent blocks

A Lin state whose run started with lent blocks is related to a machine state by `LentRel`, and
every Lin step from a related state that writes only in the stack region or in a range the caller
lends writable (`WritesIn`) is matched by machine steps to a related state, as `LentStepOut` says
(`lentStep`). The relation hides a state `t` that agrees with the Lin state on its live locations,
and the step is first simulated from `t` with the lent blocks put back (`LentAt`), where the old
relation holds of `t` without its lent blocks itself. A step from `t` whose accesses lie in live
blocks is `stepPlain`; a load, a store or an extern call that touches a lent block is the
corresponding case of `LocalOkKL` (`sim_loadLent`, `sim_storeLent`, `sim_writeMemLent`,
`sim_readMemLent`), whose machine steps pass no counted entry, so `t`'s successor stays in the
machine run (`lentLocal`). The step from `t` writes the same ranges as the Lin state's step
(`linWrites_flex`), so a store's bytes in a lent block are writable (`writable_of_writes`).

Theorem map: `lentRel_exact` gives `LentAt`; `kind_cases` splits the step from it into
`stepPlain` and `lentLocal` (`lentStepAt`); `LentStepOut.lift`, `flex_strip` and `writesIn_flex`
move the result back to the Lin state (`lentStep`).
-/

namespace Millipede.X64

open Sel

/-- The range an extern call's argument `arg` writes in frame `fr`, if any. -/
def argWrites (fr : Flat.Frame) : Flat.ExtArg → Option (UInt64 × Nat)
  | .outMem a cap => some (a.eval fr, (cap.eval fr).toNat)
  | .wordOut a => some (a.eval fr, 8)
  | _ => none

/-- The ranges instruction `i` writes in frame `fr`: a store's bytes and an extern call's output
buffers. -/
def linWrites (fr : Flat.Frame) : Lin.Instr → List (UInt64 × Nat)
  | .store w a off _ => [(a.eval fr + off, w.bytes)]
  | .ext _ _ _ args _ => args.filterMap (argWrites fr)
  | _ => []

/-- Every byte that Lin state `s`'s instruction writes lies in the stack region of `N` words from
`lo` or in one of the writable lent ranges `wr`. -/
def WritesIn (P : Lin.Prog) (lo N : Nat) (wr : List (UInt64 × Nat)) (s : Lin.State) : Prop :=
  ∀ fn i, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i → ∀ x ∈ linWrites s.frame i, ∀ y,
    Memory.InRange x.1 x.2 y →
      Memory.InRange (UInt64.ofNat lo) (8 * N) y ∨ ∃ r ∈ wr, Memory.InRange r.1 r.2 y

/-- Every access of Lin state `s`'s instruction lies in a live block. -/
def PlainAt (P : Lin.Prog) (s : Lin.State) : Prop :=
  ∀ fn i, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
    i.memOk (strip s).blocks s.frame = true

/-- Lin state `s`'s instruction is a load outside every live block. -/
def LoadLentAt (P : Lin.Prog) (s : Lin.State) : Prop :=
  ∃ fn w x a off, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.load w x a off) ∧
    (strip s).blocks.holds (a.eval s.frame + off) w.bytes = false

/-- Lin state `s`'s instruction is a store outside every live block. -/
def StoreLentAt (P : Lin.Prog) (s : Lin.State) : Prop :=
  ∃ fn w a off b, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.store w a off b) ∧
    (strip s).blocks.holds (a.eval s.frame + off) w.bytes = false

/-- Lin state `s`'s instruction is an extern call with a buffer outside every live block. -/
def ExtLentAt (P : Lin.Prog) (s : Lin.State) : Prop :=
  ∃ fn sym nr x args cs, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.ext sym nr x args cs) ∧
    Lin.extMemOk (strip s).blocks s.frame args = false

/-- Every Lin state is of one of the four kinds of step: its accesses lie in live blocks, or its
instruction is a load, a store or an extern call that touches no live block. -/
theorem kind_cases (P : Lin.Prog) (s : Lin.State) :
    PlainAt P s ∨ LoadLentAt P s ∨ StoreLentAt P s ∨ ExtLentAt P s := by
  by_cases h : PlainAt P s
  · exact Or.inl h
  simp only [PlainAt, Classical.not_forall] at h
  obtain ⟨fn, i, hf, hi, hm⟩ := h
  cases i <;> simp only [Lin.Instr.memOk, Bool.not_eq_true, not_true_eq_false] at hm
  · exact Or.inr (Or.inl ⟨fn, _, _, _, _, hf, hi, hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fn, _, _, _, _, hf, hi, hm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fn, _, _, _, _, _, hf, hi, hm⟩))

/-- The lent blocks stay related to a memory when the state's lent blocks and bytes are the same. -/
theorem _root_.Millipede.Sel.LentOk.congr {lo N : Nat} {wr : List (UInt64 × Nat)} {s s' : Lin.State}
    {m : Memory} (h : LentOk lo N wr s m) (hl : s'.blocks.lent = s.blocks.lent)
    (hm : s'.mem = s.mem) : LentOk lo N wr s' m where
  bytes blk hb t ht := by rw [hm]; exact h.bytes blk (hl ▸ hb) t ht
  apart blk hb := h.apart blk (hl ▸ hb)
  canon blk hb := h.canon blk (hl ▸ hb)
  writable := h.writable

/-- An extern call's arguments that the allocation check relates to themselves write the same
ranges in two frames that agree on the checked locations. -/
theorem argWrites_agree {M : RegAlloc.LocMap} {f g : Flat.Frame} (hA : RegAlloc.Agree M f g) :
    ∀ {as : List Flat.ExtArg}, RegAlloc.extsOk M as as = true →
      as.filterMap (argWrites g) = as.filterMap (argWrites f)
  | [], _ => rfl
  | a :: as, h => by
    simp only [RegAlloc.extsOk, Bool.and_eq_true] at h
    simp only [List.filterMap_cons, argWrites_agree hA h.2]
    cases a <;> simp only [RegAlloc.extOk, Bool.and_eq_true] at h <;> simp only [argWrites]
    · rw [RegAlloc.opOk_eval hA h.1.1, RegAlloc.opOk_eval hA h.1.2]
    · rw [RegAlloc.opOk_eval hA h.1]

section Adapt
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {bt : Sel.Bottom}

/-- A Lin state relates, up to dead locations, to the state related to it without its lent blocks
with the lent blocks put back. -/
theorem flex_lent {s u : Lin.State} (h : ((conv k c mb {} bt lf).flex P).R (strip s) u) :
    ((conv k c mb {} bt lf).flex P).R s { u with blocks := s.blocks } := by
  change RegAlloc.Live.R P (lf.live P) (strip s) u at h
  change RegAlloc.Live.R P (lf.live P) s { u with blocks := s.blocks }
  cases hlv : lf.live P with
  | some lv =>
    simp only [RegAlloc.Live.R, hlv] at h ⊢
    exact ⟨h.fn, h.pc, h.mem, h.world, h.clock, h.frame, h.stack, rfl⟩
  | none => simp only [RegAlloc.Live.R, hlv] at h ⊢; subst h; rfl

/-- Related states stay related without their lent blocks. -/
theorem flex_strip {s u : Lin.State} (h : ((conv k c mb {} bt lf).flex P).R s u) :
    ((conv k c mb {} bt lf).flex P).R (strip s) (strip u) := by
  change RegAlloc.Live.R P (lf.live P) s u at h
  change RegAlloc.Live.R P (lf.live P) (strip s) (strip u)
  cases hlv : lf.live P with
  | some lv =>
    simp only [RegAlloc.Live.R, hlv] at h ⊢
    exact ⟨h.fn, h.pc, h.mem, h.world, h.clock, h.frame, h.stack, by simp only [strip, h.blocks]⟩
  | none => simp only [RegAlloc.Live.R, hlv] at h ⊢; subst h; rfl

/-- The instructions of two related states write the same ranges, because the allocation check
relates the program to itself and the states agree on the locations it checks. -/
theorem linWrites_flex {s u : Lin.State} (h : ((conv k c mb {} bt lf).flex P).R s u) {fn : Lin.Fn}
    {i : Lin.Instr} (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some i) :
    linWrites u.frame i = linWrites s.frame i := by
  change RegAlloc.Live.R P (lf.live P) s u at h
  cases hlv : lf.live P with
  | none => simp only [RegAlloc.Live.R, hlv] at h; subst h; rfl
  | some lv =>
    simp only [RegAlloc.Live.R, hlv] at h
    -- the check relates the instruction to itself
    obtain ⟨fn', hf', hok⟩ := (RegAlloc.checked_of (lf.ok P lv hlv)).fn _ _ hf
    rw [hf] at hf'; cases hf'
    obtain ⟨-, -, -, hcode⟩ := RegAlloc.fnOk_spec hok
    obtain ⟨ins', hi', hins⟩ := hcode _ _ hi
    rw [hi] at hi'; cases hi'
    have hA := h.frame
    cases i <;> simp only [RegAlloc.instrOk, Bool.and_eq_true, beq_iff_eq] at hins <;>
      simp only [linWrites]
    · rw [RegAlloc.opOk_eval hA hins.1.1.2]
    · exact argWrites_agree hA hins.1.2

/-- A related state writes only where the Lin state does. -/
theorem writesIn_flex {wr : List (UInt64 × Nat)} {s u : Lin.State}
    (h : ((conv k c mb {} bt lf).flex P).R s u) (hW : WritesIn P lo N wr s) : WritesIn P lo N wr u :=
  fun fn i hf hi => by
    obtain ⟨hfn, hpc, -⟩ := ((conv k c mb {} bt lf).flex P).same h
    rw [hfn] at hf; rw [hpc] at hi
    rw [linWrites_flex h hf hi]; exact hW fn i hf hi

/-- The machine's match of a step between related states is a match of the Lin step, because
`LentRel` holds up to dead locations and the count and progress read only the position. -/
theorem LentStepOut.lift {wr : List (UInt64 × Nat)} {oracle : Oracle} {m₀ : State}
    {s u s' u' : Lin.State} {m : State} {cy : Nat} (hR : ((conv k c mb {} bt lf).flex P).R s u)
    (hR' : ((conv k c mb {} bt lf).flex P).R s' u')
    (h : LentStepOut k c mb P A symTab lo N bt lf wr oracle m₀ u u' m cy) :
    LentStepOut k c mb P A symTab lo N bt lf wr oracle m₀ s s' m cy := by
  obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨hfn, hpc, -⟩ := ((conv k c mb {} bt lf).flex P).same hR
  obtain ⟨hfn', hpc', hw'⟩ := ((conv k c mb {} bt lf).flex P).same hR'
  refine ⟨n, m', h1, ?_, fun h0 => ?_, h4, fun fn ins hf hi => ?_, h6⟩
  · rcases h2 with ⟨⟨hd, w, hRw, hRA, hM⟩, hL, hO⟩ | ⟨hh, hw⟩
    · have hb := ((conv k c mb {} bt lf).flex P).blocks hR'
      have hm := flex_mem hR'
      exact Or.inl ⟨⟨hd, w, ((conv k c mb {} bt lf).flex P).trans (flex_strip hR') hRw, hRA, hM⟩,
        hL.congr (by rw [hb]) hm.symm, fun y hy => (hO y hy).trans (congrFun hm y)⟩
    · exact Or.inr ⟨hw' ▸ hh, hw.trans hw'⟩
  · have := h3 h0
    rwa [ticksAt_congr hfn' hpc', ticksAt_congr hfn hpc] at this
  · have := h5 fn ins (by rwa [hfn]) (by rwa [hpc])
    rwa [hfn, hpc] at this

/-- `LentRel` with the related state being the Lin state without its lent blocks itself, in the
machine run from `m₀` and matched at function `fn` in the code `f` at `a` with frame word `j`. This is
proof-only evidence. -/
structure LentAt (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn)
    (wr : List (UInt64 × Nat)) (oracle : Oracle) (m₀ : State) (s : Lin.State) (m : State)
    (cy : Nat) (fn : Lin.Fn) (f : Asm.Fn arch) (a : UInt64) (j : Nat) : Prop where
  /-- own functions lie at distinct addresses -/
  distinct : OwnDistinct P A symTab
  /-- the state without lent blocks sits in the machine run -/
  run : RunAt linux (ownRun linux (conv k c mb {} bt lf) P A symTab oracle m₀) (strip s) (m, cy)
  /-- the state without lent blocks is matched -/
  base : Sel.MatchAt (conv k c mb {} bt lf) P A symTab lo N (strip s) m fn f a j
  /-- the lent blocks are related -/
  lent : LentOk lo N wr s m.mem
  /-- outside the stack region the machine holds Lin's bytes -/
  out : MemOut lo N s m.mem

/-- A state related by `LentAt` is related by `LentRel`, with itself as the related state. -/
theorem LentAt.rel {wr : List (UInt64 × Nat)} {oracle : Oracle} {m₀ : State} {s : Lin.State}
    {m : State} {cy : Nat} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (h : LentAt k c mb P A symTab lo N bt lf wr oracle m₀ s m cy fn f a j) :
    LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s (m, cy) :=
  ⟨⟨h.distinct, strip s, ((conv k c mb {} bt lf).flex P).refl _, h.run, fn, f, a, j, h.base⟩,
    h.lent, h.out⟩

/-- A Lin state related by `LentRel` agrees on its live locations with a state related by
`LentAt`: the related state of the stripped state with the lent blocks put back. -/
theorem lentRel_exact {wr : List (UInt64 × Nat)} {oracle : Oracle} {m₀ : State} {s : Lin.State}
    {m : State} {cy : Nat} (h : LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s (m, cy)) :
    ∃ u fn f a j, ((conv k c mb {} bt lf).flex P).R s u ∧
      LentAt k c mb P A symTab lo N bt lf wr oracle m₀ u m cy fn f a j := by
  obtain ⟨⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩, hL, hO⟩ := h
  have hb := ((conv k c mb {} bt lf).flex P).blocks hR
  have hst : strip { u with blocks := s.blocks } = u := by
    show { u with blocks := (strip s).blocks } = u
    rw [← hb]
  have hm := flex_mem hR
  exact ⟨{ u with blocks := s.blocks }, fn, f, a, j, flex_lent hR,
    ⟨hd, hst ▸ hRA, hst ▸ hMa, hL.congr rfl hm, fun y hy => (hO y hy).trans (congrFun hm y).symm⟩⟩

/-- An instruction other than a call and a return keeps the stack oracle and the call count. -/
theorem exec_blocks {costModel : CostModel} {oracle : Oracle} {fn : Lin.Fn} {ins : Lin.Instr}
    {s s' : Lin.State} (he : Lin.exec costModel oracle P fn ins s = some s')
    (hc : ∀ g args d, ins ≠ .call g args d) (hr : ins ≠ .ret) :
    s'.blocks.oracle = s.blocks.oracle ∧ s'.blocks.calls = s.blocks.calls := by
  cases ins
  case call g args d => exact absurd rfl (hc g args d)
  case ret => exact absurd rfl hr
  all_goals simp [Lin.exec] at he <;> (try split at he) <;> (try split at he) <;>
    (try cases he) <;> simp

/-- The bytes of a range that lie outside the stack region and that the step writes only in the
stack region or the writable lent ranges are writable. -/
theorem writable_of_writes {wr : List (UInt64 × Nat)} {s : Lin.State} {mem : Memory}
    (hL : LentOk lo N wr s mem) {ad : UInt64} {n : Nat} (hn : n ≤ 2 ^ 64)
    (hW : ∀ y, Memory.InRange ad n y →
      Memory.InRange (UInt64.ofNat lo) (8 * N) y ∨ ∃ r ∈ wr, Memory.InRange r.1 r.2 y)
    (hout : ∀ y, Memory.InRange ad n y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y) :
    ∀ t, t < n → mem.writable (ad + UInt64.ofNat t) = true := by
  intro t ht
  have hy := inRange_add (p := ad) ht hn
  rcases hW _ hy with h | ⟨r, hr, hin⟩
  · exact absurd h (hout _ hy)
  · have := hL.writable r hr _ hin
    rw [UInt64.ofNat_toNat] at this
    rwa [show r.1 + (ad + UInt64.ofNat t - r.1) = ad + UInt64.ofNat t by first | grind | simp | bv_omega] at this

/-- A load, store or extern call from a state related by `LentAt` whose access `acc` touches a lent
block is matched as `LentStepOut` says, given its case of `LocalOkKL`: the machine's steps pass no
counted entry, so the successor stays in the machine run. -/
theorem lentLocal {cnt : Lin.Fn → Lin.Instr → Nat} {acc : Lin.State → Memory → Lin.Instr → Prop}
    {pred : Lin.Instr → Prop} {wr : List (UInt64 × Nat)} {costModel : CostModel} {oracle : Oracle}
    {m₀ : State} {s s' : Lin.State} {m : State} {cy : Nat} {fn : Lin.Fn} {f : Asm.Fn arch}
    {a : UInt64} {j : Nat} {ins : Lin.Instr}
    (hloc : LocalOkKL linux (conv k c mb {} bt lf) P A symTab lo N cnt acc pred 0 (fun _ => True) true)
    (hcnt : (counts k c mb (lf.live P)).ins P s.fn s.pc fn ins = cnt fn ins)
    (hnc : ∀ g args d, ins ≠ .call g args d) (hnr : ins ≠ .ret)
    (h : LentAt k c mb P A symTab lo N bt lf wr oracle m₀ s m cy fn f a j)
    (hi : fn.code[s.pc]? = some ins) (hp : pred ins) (hacc : acc s m.mem ins)
    (hs : Lin.step costModel P oracle s = some s') :
    LentStepOut k c mb P A symTab lo N bt lf wr oracle m₀ s s' m cy := by
  have hM := h.base
  obtain ⟨ins', hi', -, hex⟩ := step_fetch_inv (s := s) hM.run hM.hfn hs
  rw [hi] at hi'; cases hi'
  obtain ⟨n, hpos, hn, m', h1, ⟨s'', hR', hM'⟩, hL', hO', h3, h4⟩ :=
    hloc oracle costModel s m cy fn f a j wr ins trivial (Nat.zero_le _) ⟨h.base, h.lent⟩ hi hp hacc
  rw [hex, Option.getD_some] at hR' hL' hO'
  obtain ⟨hor, hcl⟩ := exec_blocks hex hnc hnr
  have hb := ((conv k c mb {} bt lf).flex P).blocks hR'
  -- the leg passes no counted entry, so the run's count is unchanged
  have hcount : (ownRun linux (conv k c mb {} bt lf) P A symTab oracle m₀).entryCount (cy + n) =
      (ownRun linux (conv k c mb {} bt lf) P A symTab oracle m₀).entryCount cy :=
    entryCount_none _ fun i hi' => by
      obtain ⟨u, hu⟩ := M_run_mid h1 (Nat.le_of_lt hi')
      exact (machRun_entryAt (machRun_state_add h.run.state hu)).trans (h4.left i hi' _ hu)
  refine ⟨n, m', h1, Or.inl ⟨⟨h.distinct, s'', hR', ⟨machRun_state_add h.run.state h1, ?_, ?_⟩,
    fn, f, a, j, hM'⟩, hL', hO' h.out⟩, fun h0 => absurd h0 (by omega),
    RunAll.mono (fun _ hx => spBound_of_win hM (Nat.zero_le _) hx) h3,
    fun fn' ins' hf' hi'' => ?_, h4.right rfl⟩
  · rw [hb]; exact hor.trans h.run.oracle
  · rw [hb, hcount]; exact hcl.trans h.run.calls
  · rw [show P.funs[s.fn]? = some fn from hM.hfn] at hf'; cases hf'; rw [hi] at hi''; cases hi''
    rw [hcnt]; exact hn

/-- Every Lin step from a state related by `LentAt` that writes only in the stack region or the
writable lent ranges is matched as `LentStepOut` says: a step on live blocks by `stepPlain`, and a
load, store or extern call that touches a lent block by its case of `LocalOkKL`. -/
theorem lentStepAt {wr : List (UInt64 × Nat)} {costModel : CostModel} {oracle : Oracle}
    {m₀ : State} {s s' : Lin.State} {m : State} {cy : Nat} {fn : Lin.Fn} {f : Asm.Fn arch}
    {a : UInt64} {j : Nat} (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hsize : Sel.CodeSized P A) (hB : (conv k c mb {} bt lf).need P ≤ 8 * N)
    (h : LentAt k c mb P A symTab lo N bt lf wr oracle m₀ s m cy fn f a j)
    (hW : WritesIn P lo N wr s) (hs : Lin.step costModel P oracle s = some s')
    (hcc : Sel.CallsCode P s) :
    LentStepOut k c mb P A symTab lo N bt lf wr oracle m₀ s s' m cy := by
  have hM := h.base
  have htop := hM.region.top
  have hfn : P.funs[s.fn]? = some fn := hM.hfn
  obtain ⟨ins, hi, hmo, -⟩ := step_fetch_inv (s := s) hM.run hM.hfn hs
  rcases kind_cases P s with hp | ⟨fn', w, x, o, off, hf, hi', hno⟩ |
      ⟨fn', w, o, off, o', hf, hi', hno⟩ | ⟨fn', sym, nr, x, args, cs, hf, hi', hno⟩
  · exact stepPlain hk hsel hwf hsize hB h.rel hp hs hcc
  · -- a load from a lent block
    rw [hfn] at hf; cases hf; rw [hi] at hi'; cases hi'
    simp only [Lin.Instr.memOk] at hmo
    rcases holds_strip_or hmo with hh | hl
    · rw [hh] at hno; cases hno
    exact lentLocal (LocalOkL.toKL laws (Ops.sim_loadLent (selOps_laws (lvo := lf.live P) hk)
      (selOps_memLaws (lvo := lf.live P) hk) selOps_ldRead asmLaws laws hsel.sel hwf)) rfl
      (fun _ _ _ e => by cases e) (by intro e; cases e) h hi ⟨_, _, _, _, rfl⟩ hl hs
  · -- a store to a lent block, whose bytes the step may write
    rw [hfn] at hf; cases hf; rw [hi] at hi'; cases hi'
    simp only [Lin.Instr.memOk] at hmo
    rcases holds_strip_or hmo with hh | ⟨blk, hb, hin⟩
    · rw [hh] at hno; cases hno
    have hwr := writable_of_writes h.lent (by cases w <;> simp [Flat.Width.bytes])
      (hW fn _ hfn hi _ (List.mem_singleton_self _)) (h.lent.access htop hb hin).2.2
    exact lentLocal (LocalOkL.toKL laws (Ops.sim_storeLent (selOps_laws (lvo := lf.live P) hk)
      (selOps_memLaws (lvo := lf.live P) hk) asmLaws laws hsel.sel hwf)) rfl
      (fun _ _ _ e => by cases e) (by intro e; cases e) h hi ⟨_, _, _, _, rfl⟩ ⟨⟨blk, hb, hin⟩, hwr⟩ hs
  · -- an extern call with a buffer in a lent block: `write` or `read` of memory
    rw [hfn] at hf; cases hf; rw [hi] at hi'; cases hi'
    simp only [Lin.Instr.memOk] at hmo
    obtain ⟨b, hC⟩ := ctx_of asmLaws hsel.sel hwf hM hi
    obtain ⟨d, hsi, -⟩ := hC.instr
    rcases (casesOwnP (symTab := symTab) (lo := lo) (N := N) hk platOk_linux hsel hwf
      (by simpa using hB) ⟨rfl, rfl⟩).ext _ _ _ _ _ _ _ _ _ _ hsi with ⟨rfl, hsh⟩ | ⟨hc, -⟩
    case inr => cases hc
    rcases hsh with ⟨o, rfl, rfl, rfl⟩ | ⟨o, bs, rfl, rfl, rfl⟩ |
      ⟨o, p, l, rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ | ⟨o, p, l, rfl, rfl, rfl⟩
    · simp [Lin.extMemOk] at hno
    · simp [Lin.extMemOk] at hno
    · simp only [Lin.extMemOk, Bool.and_true] at hmo hno
      rcases holds_strip_or hmo with hh | hl
      · rw [hh] at hno; cases hno
      exact lentLocal (Ops.sim_writeMemLent (selOps_laws (lvo := lf.live P) hk)
        (selOps_extP hk platOk_linux) asmLaws laws hsel.sel hwf hsel.clobOk nofun
        (hown := fun _ => Nat.le_refl _)) rfl (fun _ _ _ e => by cases e) (by intro e; cases e)
        h hi ⟨_, _, _, _, rfl⟩ hl hs
    · simp [Lin.extMemOk] at hno
    · simp only [Lin.extMemOk, Bool.and_true] at hmo hno
      rcases holds_strip_or hmo with hh | ⟨blk, hb, hin⟩
      · rw [hh] at hno; cases hno
      have hwr := writable_of_writes h.lent (Nat.le_of_lt (UInt64.toNat_lt _))
        (hW fn _ hfn hi (p.eval s.frame, (l.eval s.frame).toNat) (List.mem_singleton_self _)) (h.lent.access htop hb hin).2.2
      exact lentLocal (Ops.sim_readMemLent (selOps_laws (lvo := lf.live P) hk)
        (selOps_extP hk platOk_linux) asmLaws laws hsel.sel hwf hsel.clobOk nofun
        (hown := fun _ => Nat.le_refl _)) rfl (fun _ _ _ e => by cases e) (by intro e; cases e)
        h hi ⟨_, _, _, _, rfl⟩ ⟨⟨blk, hb, hin⟩, hwr⟩ hs

/-- Every Lin step from a state related by `LentRel` that writes only in the stack region or the
writable lent ranges is matched as `LentStepOut` says. The step is simulated from the state
`LentAt` relates (`lentRel_exact`, `lentStepAt`), which writes the same ranges, and the result is
moved back by `LentStepOut.lift`. -/
theorem lentStep {wr : List (UInt64 × Nat)} {costModel : CostModel} {oracle : Oracle} {m₀ : State}
    {s s' : Lin.State} {m : State} {cy : Nat} (hk : KC k c) (hsel : SelectedWith k c mb lf P A)
    (hwf : P.Wf) (hsize : Sel.CodeSized P A) (hB : (conv k c mb {} bt lf).need P ≤ 8 * N)
    (hM : LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s (m, cy)) (hW : WritesIn P lo N wr s)
    (hs : Lin.step costModel P oracle s = some s') (hcc : Sel.CallsCode P s) :
    LentStepOut k c mb P A symTab lo N bt lf wr oracle m₀ s s' m cy := by
  obtain ⟨u, fn, f, a, j, hR, h⟩ := lentRel_exact hM
  obtain ⟨u', hu, hR'⟩ := ((conv k c mb {} bt lf).flex P).step hR hs
  obtain ⟨hfn, hpc, -⟩ := ((conv k c mb {} bt lf).flex P).same hR
  exact LentStepOut.lift hR hR' (lentStepAt hk hsel hwf hsize hB h (writesIn_flex hR hW) hu
    fun fn g args d hf hi => hcc fn g args d (hfn ▸ hf) (hpc ▸ hi))

end Adapt

end Millipede.X64
