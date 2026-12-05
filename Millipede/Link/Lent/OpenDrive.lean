module

public import Millipede.Link.Lent.OpenRun

@[expose] public section

/-!
# The open run of a module's selected code

A function of a module compiled on its own runs from its entry, and an outside caller may lend it
memory. This module runs the function's selected code along the open run, one open step at a time,
and so proves the two open claims of `Lent/OpenRun`; the entry module, which nothing calls, runs
the same driver with no lent blocks. A Lin state and a machine state are related by `ORc`: the
relation `LentRel` of the one-step simulation `lentStep`, the state's lent blocks, its potential and
a memory in the context. A step of the module's own code is matched by `lentStep`, which asks that
the step write only in the stack region or in a writable lent range; that holds because Lin's step
accesses only reachable blocks and the run writes no byte of a range lent read-only. A call of an
import is matched as `callSymAt_at` says, which keeps the machine's bytes outside the stack region,
so the lent blocks stay related.

The machine runs from the entry state with write permission kept only on the footprint `footL`,
as the contract's context gives it, so every byte outside the footprint keeps its entry value. The
open run from the real entry passes through the same states with the stack oracle replaced
(`ocall_narrowL`), because each call of an own function reads a fill that the narrowed machine run
counts with the same bytes.

Theorem map. `writesIn_of` gives `lentStep` its premise; `orc_imp` (from `callSymAt_at`) and
`lentStep` give `orc_step`, which `orc_upto` iterates. `run_keepsOut` shows that an entry sequence
keeps the bytes outside the stack region. `ocall_beginL` relates the entry, `orun_extL` runs to the
end, and `ocall_extL` joins them. `ocall_narrowL` moves the open run to the narrowed entry, and
`ocall_ext_footL` and `ocall_sepL` prove `OCallExtFootL.Statement` and `OCallSepL.Statement` from
it, with `orc_sep` and `orc_hook` (from `callSym_push`, `callSym_place` and `sep_of_win`) for the
blocks.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-! ## The writes of a step -/

/-- The ranges a contract reads off an instruction's writes are the ones the lent simulation does. -/
theorem writesOf_eq (fr : Flat.Frame) (i : Lin.Instr) :
    writesOf fr i = Millipede.X64.linWrites fr i := by
  cases i <;> try rfl

/-- Every output buffer of an extern call whose buffers lie in reachable blocks lies in one. -/
theorem holds_of_extMemOk {b : Blocks} {fr : Flat.Frame} : ∀ {args : List Flat.ExtArg},
    Lin.extMemOk b fr args = true → ∀ arg ∈ args, ∀ x, Millipede.X64.argWrites fr arg = some x →
      b.holds x.1 x.2 = true
  | [], _, _, h, _, _ => by cases h
  | arg :: as, hm, a, ha, x, hx => by
    rcases List.mem_cons.1 ha with rfl | ha
    · cases a <;> simp only [Lin.extMemOk, Millipede.X64.argWrites, Option.some.injEq,
        Bool.and_eq_true, reduceCtorEq] at hm hx <;> subst hx <;> exact hm.1
    · exact holds_of_extMemOk (by cases arg <;> simp_all [Lin.extMemOk]) a ha x hx

/-- Every range an instruction whose accesses lie in reachable blocks writes lies in one of them. -/
theorem holds_of_memOk {b : Blocks} {fr : Flat.Frame} {i : Lin.Instr} (hm : i.memOk b fr = true) :
    ∀ x ∈ Millipede.X64.linWrites fr i, b.holds x.1 x.2 = true := by
  cases i with
  | store w a off v =>
    intro x hx
    simp only [Millipede.X64.linWrites, List.mem_singleton] at hx
    subst hx; exact hm
  | ext sym nr y args cs =>
    intro x hx
    simp only [Millipede.X64.linWrites, List.mem_filterMap] at hx
    obtain ⟨a, ha, hx⟩ := hx
    exact holds_of_extMemOk hm a ha x hx
  | _ => simp [Millipede.X64.linWrites]

/-- Lin state `s` writes no byte of the ranges `sh`: neither its instruction nor, at a call of an
import of `I`, the ranges the import may write. -/
def WritesApartAt (P : Lin.Prog) (I : ImpMap) (sh : List (UInt64 × Nat)) (s : Lin.State) : Prop :=
  (∀ fn i, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
    ∀ w ∈ writesOf s.frame i, ∀ y ∈ sh, RangesApart w y) ∧
  (∀ im args d, impAt P I s = some (im, args, d) →
    ∀ w ∈ im.data (args.map (Flat.Operand.eval s.frame)), ∀ y ∈ sh, RangesApart w y)

/-- A state writes no byte of an empty list of ranges. -/
theorem WritesApartAt.nil {P : Lin.Prog} {I : ImpMap} {s : Lin.State} : WritesApartAt P I [] s :=
  ⟨fun _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ _ h => (nomatch h)⟩

/-- Blocks are apart when their live blocks are apart and lie in the stack region of `N` words
from `lo`, and their lent blocks are apart, below `2 ^ 47` and apart from the region. -/
theorem sep_of_win {b : Blocks} {lo N : Nat} (hN : lo + 8 * N < 2 ^ 64)
    (hlive : b.live.Pairwise Block.Apart)
    (hwin : ∀ blk ∈ b.live, lo ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
    (hap : ∀ blk ∈ b.lent, blk.base.toNat + blk.size ≤ lo ∨ lo + 8 * N ≤ blk.base.toNat)
    (hpw : b.lent.Pairwise Block.Apart)
    (hcan : ∀ blk ∈ b.lent, blk.base.toNat + blk.size ≤ 2 ^ 47) : b.Sep := by
  unfold Blocks.Sep Blocks.reach
  refine ⟨List.pairwise_append.2 ⟨hlive, hpw, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · have := hwin x hx; have := hap y hy; unfold Block.Apart; omega
  · rcases List.mem_append.1 hx with h | h
    · have := hwin x h; omega
    · have := hcan x h; omega

/-- Every byte of a writable lent range is in the footprint. -/
theorem footL_of_wr {lo N : Nat} {wr : List (UInt64 × Nat)} {r : UInt64 × Nat} (hr : r ∈ wr)
    {t : Nat} (ht : t < r.2) : Millipede.X64.footL lo N wr (r.1 + UInt64.ofNat t) = true := by
  simp only [Millipede.X64.footL, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine Or.inr ⟨r, hr, ?_⟩
  rw [show r.1 + UInt64.ofNat t - r.1 = UInt64.ofNat t by first | grind | simp, UInt64.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht

section Driver
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {g : Nat}
  {bt : Sel.Bottom} {avoid : UInt64 → Bool} {wr sh : List (UInt64 × Nat)} {lent : List Block}

open Millipede.X64

/-- The package of the one-step simulation with lent blocks, whose relation is `LentRel`. -/
noncomputable abbrev lentPkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn)
    (wr : List (UInt64 × Nat)) : Sel.SimPkg (A := arch) linux P :=
  { plainPkg k c mb P A symTab lo N bt lf with
    Match := fun oracle m₀ s t => LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s t }

/-- The relation of the open driver with lent blocks for the module's machine run from `m₀`, with
the writable lent ranges `wr` and the lent blocks `lent` (evidence): a running state related to the
machine's by `LentRel`, with the lent blocks `lent`, its potential and a memory in the context, or
halted states with one world and potential 0. -/
def ORc (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (Ct : Sel.Cert) (bt : Sel.Bottom) (wr : List (UInt64 × Nat)) (lent : List Block)
    (oracle : Oracle) (m₀ : State) (s : Lin.State) (t : M.State) (q : Int) : Prop :=
  (LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s t ∧ s.blocks.lent = lent ∧
      Sel.PotOk P Ct s ∧ q = Sel.pot P Ct s ∧ Ctx t.1.mem) ∨
    (s.world.halted = true ∧ t.1.world = s.world ∧ q = 0)

/-- A running state related by `ORc` sits in the machine run from `m₀`, because the state without
lent blocks that `LentRel` relates has the same oracle and count of calls. -/
theorem ORc.runAt {oracle : Oracle} {m₀ : State} {s : Lin.State} {t : M.State} {q : Int}
    (h : ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s t q)
    (hs : s.world.halted = false) :
    Sel.RunAt linux (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀) s t := by
  rcases h with ⟨⟨⟨-, u, hu, hRA, -⟩, -⟩, -⟩ | ⟨hh, -⟩
  · have hb : u.blocks = (Sel.strip s).blocks := ((oC k c mb lf bt).flex P).blocks hu
    have h1 := hRA.oracle; have h2 := hRA.calls
    rw [hb] at h1 h2
    exact ⟨hRA.state, h1, h2⟩
  · rw [hs] at hh; cases hh

/-- A step of the open run from a state related by `LentRel` writes only in the stack region or in
the writable lent ranges, when its lent blocks are each lent read-only or writable and it writes no
byte of a range lent read-only. Lin's step accesses only reachable blocks: a live one lies in the
region, and a lent one that the write touches is not read-only. -/
theorem writesIn_of {oracle : Oracle} {m₀ : State} {s s' : Lin.State} {t : M.State}
    (hR : LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s t) (hl : s.blocks.lent = lent)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {I : ImpMap} (hap : WritesApartAt P I sh s) (hs : Lin.step costModel P oracle s = some s') :
    WritesIn P lo N wr s := by
  obtain ⟨⟨-, u, hu, -, fn₀, f₀, a₀, j₀, hMu⟩, hLO, -⟩ := hR
  have hbu : u.blocks = (Sel.strip s).blocks := ((oC k c mb lf bt).flex P).blocks hu
  obtain ⟨-, -, hwu⟩ := ((oC k c mb lf bt).flex P).same hu
  have hrun : s.world.halted = false := by
    have h : (Sel.strip s).world.halted = false := by rw [← hwu]; exact hMu.run
    exact h
  have htop := hMu.region.top
  intro fn i hf hi x hx y hy
  obtain ⟨i', hi', hm, -⟩ := Sel.step_fetch_inv hrun hf hs
  rw [hi] at hi'; cases hi'
  rcases Sel.holds_strip_or (holds_of_memOk hm x hx) with h | ⟨blk, hblk, hd⟩
  · -- a live block lies in the stack region
    obtain ⟨blk, hblk, hd⟩ := List.any_eq_true.1 h
    exact .inl (inWin_of (by omega) (reach_win_of hMu blk (by rw [hbu]; exact hblk)) hd hy)
  · -- a lent block that the step writes is lent writable
    have hyb := inRange_of_inDataN hd hy
    rw [hl] at hblk
    rcases hcov blk hblk with hsh | hwr
    · exact absurd hyb (hap.1 fn i hf hi x (by rw [writesOf_eq]; exact hx) _ hsh y hy)
    · exact .inr ⟨_, hwr, hyb⟩

/-- A call of an import from a state related by `LentRel` is matched by the call block, the callee
and the result moves, to a state related by `ORc` to the open semantics' next state, and the
machine clock plus the potential grows by at most the advance of the Lin clock. The machine runs at
least one instruction. The proof is `callSymAt_at`'s on the state without lent blocks. Each byte lent
to the import lies in a live block, inside the stack region, or in a lent block outside it, where the
machine holds Lin's byte, and an owned byte of a lent block lies in a range lent writable, because the
call writes no byte of a range lent read-only. On return the machine holds the import's outcome at
the bytes it owns and keeps every other byte outside the region, as Lin does, so the lent blocks stay
related. -/
theorem orc_imp (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    {oracle : Oracle} {m₀ : State} {s s' : Lin.State} {m : State} (cy : Nat)
    (hM : LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s (m, cy)) (hl : s.blocks.lent = lent)
    (hp : Sel.PotOk P Ct s) (hc : Ctx m.mem) (hinv : OInv k c P es (botRoot P bt) oracle s)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    (hap : WritesApartAt P (es.map (Export.imp k)) sh s)
    {im : Imp} {args : List Flat.Operand} {d : Nat}
    (himp : impAt P (es.map (Export.imp k)) s = some (im, args, d))
    (hs : ostep costModel P (es.map (Export.imp k)) oracle s = some s') :
    ∃ n t' q', M.run oracle (m, cy) n = some t' ∧ 0 < n ∧
      ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ cy + Sel.pot P Ct s + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) (m, cy) n ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m, cy) n := by
  obtain ⟨⟨hd, u, hu, hRA, fn₀, f₀, a₀, j₀, hMu⟩, hLO, hMO⟩ := hM
  obtain ⟨hfu, hpcu, hwu⟩ := ((oC k c mb lf bt).flex P).same hu
  simp only [Sel.strip_fn, Sel.strip_pc, Sel.strip_world] at hfu hpcu hwu
  have hbu : u.blocks = (Sel.strip s).blocks := ((oC k c mb lf bt).flex P).blocks hu
  have hrun : s.world.halted = false := by rw [← hwu]; exact hMu.run
  have htop := hMu.region.top
  obtain ⟨fn, g', hf, hi, hI⟩ := impAt_eq_some.1 himp
  obtain ⟨e, he, rfl⟩ : ∃ e, es[g']? = some e ∧ e.imp k = im := by
    simpa [List.getElem?_map] using hI
  simp only [ostep, hrun, Bool.false_eq_true, ite_false, himp, Option.some.injEq] at hs
  subst hs
  have hfn0 : P.funs[u.fn]? = some fn := by rw [hfu]; exact hf
  rw [hMu.hfn] at hfn0; cases hfn0
  have hiu : fn₀.code[u.pc]? = some (.call g' args d) := by rw [hpcu]; exact hi
  have hok := H.imps g' e he
  have hrd : (e.imp k).ReadsLive (lf.live P) g' := Export.imp_readsLive hok.reads
  obtain ⟨gf, hgf, hgfr⟩ := hok.rets
  have hrl : RegAlloc.retLen P g' = e.sig.rets := by rw [retLen_of hgf, hgfr]
  have hck : ∀ lv, lf.live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true :=
    fun lv h => lf.ok P lv h
  have hu' : RegAlloc.Live.R P (lf.live P) (Sel.strip s) u := hu
  -- the owned bytes, the precondition and the stack depth at `u`
  have hagree := args_flex hck hu' hf hi
  simp only [Sel.strip_frame] at hagree
  have hvals := argWords_live (k := k) hok.reads hagree
  obtain ⟨humem, -⟩ := R_mem hu'
  simp only [Sel.strip_mem] at humem
  -- the bytes lent to the import: a byte of a live block lies in the region, and a byte of a lent
  -- block lies outside it, where the machine holds Lin's byte
  have hLin := hinv.2.1 hrun fn₀ g' args d e hf hi he
  have hliveIn : ∀ blk ∈ s.blocks.live, ∀ y, Memory.InRange blk.base blk.size y →
      Memory.InRange (UInt64.ofNat lo) (8 * N) y := fun blk hblk y hr =>
    inWin_of (by omega) (reach_win_of hMu blk (by rw [hbu]; exact Blocks.mem_reach_of_live hblk))
      (by simp [Lin.inDataN]) hr
  have hlentOut : ∀ y, e.sig.Lent (argWords k e.sig (args.map (Flat.Operand.eval s.frame))) y →
      ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
      ∃ blk ∈ s.blocks.lent, Memory.InRange blk.base blk.size y := fun y hy ho =>
    (hLin.inBlocks y hy).resolve_left fun ⟨blk, hb, hr⟩ => ho (hliveIn blk hb y hr)
  have hLent : ImpLent e.sig (argWords k e.sig (args.map (Flat.Operand.eval u.frame))) u.blocks.live
      lo N m.mem := by
    rw [← hvals, hbu]
    exact
      { place := fun y hy => (hLin.inBlocks y hy).imp id fun ⟨blk, hb, hr⟩ => (hLO.at htop hb hr).2.2.1
        outside := fun y hy ho =>
          let ⟨_, hb, hr⟩ := hlentOut y hy ho
          ⟨(hLO.at htop hb hr).1, (hLO.at htop hb hr).2.2.2⟩
        writable := fun y hy ho => by
          obtain ⟨blk, hb, hr⟩ := hlentOut y (.inl hy) ho
          rcases hcov blk (hl ▸ hb) with hsh | hwr
          · -- an owned byte lies in a range the import may write, apart from every shared range
            obtain ⟨x, hx, hxy⟩ := hy
            exact absurd hr (hap.2 _ args d himp x hx _ hsh y hxy)
          · exact hLO.writableAt hwr hr
        apart := hLin.apart }
  have hlinU : ∀ y, e.sig.Lent (argWords k e.sig (args.map (Flat.Operand.eval u.frame))) y →
      ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m.mem.bytes y = u.mem y := fun y _ ho => by
    rw [humem]; exact hMO y ho
  have hpre : (e.imp k).pre oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world := by
    have h := hinv.2.2 (e.imp k) args d hrun himp
    simp only [Export.imp] at h ⊢
    rw [← hvals, humem, hwu]; exact h
  have himpu : impAt P (es.map (Export.imp k)) u = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn₀, g', hMu.hfn, hiu, hI⟩
  have hdep : odepth (oC k c mb lf bt).frameModel P (es.map (Export.imp k)) u ≤
      (needsOpen (oC k c mb lf bt).frameModel (es.map (Export.imp k)) P).getD
        ((oC k c mb lf bt).root P) 0 := by
    have h := hinv.1
    simp only [odepth, himp, himpu] at h ⊢
    rw [depth_flex hu', root_oC]; exact h
  have hal := abi_align (bt := bt) H.top H.callees H.bot hMu (.inl ⟨_, g', args, d, hiu⟩)
  have hstepu : ostep costModel P (es.map (Export.imp k)) oracle u =
      some ((e.imp k).exec oracle args d u) := by
    simp only [ostep, hMu.run, Bool.false_eq_true, ite_false, himpu]
  obtain ⟨n, m', hrunm, hpos, hn, hout, hall, -, -, hobN⟩ :=
    (callSymAt_at (k := k) (c := c) (mb := mb) (P := P) (AP := A) (symTab := symTab) (lo := lo)
      (N := N) (Ctx := Ctx) (es := es) (bt := bt) (lf := lf) (avoid := avoid))
      H.kc H.stable H.sel H.wf (by rw [root_oC]; exact H.room) H.imps H.quiet H.size H.stubData
      oracle costModel m₀ u _ m cy fn₀ f₀ a₀ j₀ g' args d e hc hMu hRA hal hiu he hLent hlinU hpre hdep hstepu
  have hmc := hrd oracle _ _ hagree s.mem s.world
  have hcost : (e.imp k).cost oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world =
      (e.imp k).cost oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world := by
    rw [humem, hwu, hmc.2.1]
  have hworld : ((e.imp k).exec oracle args d u).world =
      ((e.imp k).exec oracle args d s).world := by
    simp only [Imp.exec, humem, hwu, hmc.1]
  -- the budget check at the call
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp.1
  have hb := Sel.funsOk_local H.budget s.fn fn₀ hf s.pc _ hi v hv
  simp only [Sel.instrOk] at hb
  split at hb
  rotate_left
  · cases hb
  rename_i ee w hee hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hcert := H.cert g' e ee he hee
  have hfits := hok.fits.2
  have hsp0 := Sel.stackPot_nonneg s.fn s.stack hp.2
  have hpot : Sel.pot P Ct s = v + Sel.stackPot P Ct s.fn s.stack := by simp [Sel.pot, hv]
  rw [hfu, hpcu] at hn
  rw [hrl] at hb
  generalize hmk : min k (Sel.calleeFrame P g') = mk at hn hcert
  have hclk : ((e.imp k).exec oracle args d s).clock =
      s.clock + (e.imp k).cost oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world := rfl
  have hFr := run_frame n _ _ hrunm
  rcases hout with ⟨⟨s'', hR'', hRA'', fn', f', a', j', hM''⟩, hlen, hkeepN, hkeepO⟩ | ⟨hh, hwm, hnh⟩
  · -- the import returned: the next state is related, and outside the region the machine holds the
    -- outcome's byte where the import owns the byte and keeps it elsewhere, as Lin does
    have hR1 : RegAlloc.Live.R P (lf.live P)
        (Sel.strip ((e.imp k).exec oracle args d s)) ((e.imp k).exec oracle args d u) :=
      imp_flex hck hu' hf hi hrd oracle (by rw [hlen, hrl])
    have hMem : Sel.MemOut lo N ((e.imp k).exec oracle args d s) m'.mem := fun y hy => by
      simp only [Imp.exec, Export.imp]
      by_cases ho : e.sig.Owned (argWords k e.sig (args.map (Flat.Operand.eval s.frame))) y
      · rw [hkeepO y hy (hvals ▸ ho)]
        simp only [Export.imp]; rw [← hvals, humem, hwu]
      · rw [hkeepN y hy (hvals ▸ ho), hok.keeps _ _ _ _ _ ho]; exact hMO y hy
    have hn' : (n : Int) + mk ≤ ((counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) : Int) +
        (Sel.CallOps.resFuel e.sig.rets : Int) + ((e.imp k).cost oracle
          (args.map (Flat.Operand.eval s.frame)) s.mem s.world : Int) + e.over - (fpEntry.length + 1) := by
      rw [← hcost]; omega
    refine ⟨n, (m', cy + n), w + Sel.stackPot P Ct s.fn s.stack, hrunm, hpos,
      Or.inl ⟨⟨⟨hd, s'', ((oC k c mb lf bt).flex P).trans hR1 hR'', hRA'', fn', f', a', j', hM''⟩,
          Sel.LentOk.ofMemOut htop hLO rfl hFr hMem, hMem⟩, hl,
        ⟨by simp [Imp.exec, hw], hp.2⟩, by simp [Sel.pot, Imp.exec, hw], H.stable _ _ hFr hc⟩,
      ?_, (hall.mono fun x hx => by rw [root_oC] at hx; exact hx), hobN⟩
    rw [hpot, hclk]; push_cast; omega
  · -- the import halted
    refine ⟨n, (m', cy + n), 0, hrunm, hpos,
      Or.inr ⟨by rw [← hworld]; exact hh, by rw [hwm, hworld], rfl⟩, ?_,
      (hall.mono fun x hx => by rw [root_oC] at hx; exact hx), hobN⟩
    rw [hfu, hpcu] at hnh
    have hnh' : (n : Int) + mk ≤ ((counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) : Int) +
        ((e.imp k).cost oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world : Int) +
          e.over - (fpEntry.length + 1) := by
      have hn2 : n + (fpEntry.length + 1 + mk) ≤ (counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) +
          (e.imp k).cost oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world + e.over := by
        rw [← hmk]; exact hnh
      rw [← hcost]; omega
    have hrf : (e.sig.rets : Int) ≤ Sel.CallOps.resFuel e.sig.rets := by
      simp only [Sel.CallOps.resFuel]; omega
    rw [hpot, hclk]; push_cast; omega

/-- One step of the open run from states related by `ORc`, where the Lin state satisfies `OInv`,
writes no byte of a range lent read-only and has its lent blocks each lent read-only or writable,
and the machine's stack pointer is within the open bound, is matched by machine steps to states
related by `ORc`. The machine clock plus the potential grows by at most the advance of the Lin
clock, every machine state of the steps is within the open bound, and every one before the end runs
own code or lies outside `avoid`. From a running state, a step that the machine matches with no
instruction lowers the count of silent instructions ahead. A call of an import is `orc_imp`, which
runs at least the call instruction, and any other step `lentStep`. -/
theorem orc_step (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {oracle : Oracle} {m₀ : State} {s s' : Lin.State} {t : M.State} {q : Int}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s t q)
    (hsp : OSp k c P es (botRoot P bt) lo N t.1) (hinv : OInv k c P es (botRoot P bt) oracle s)
    (hap : s.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh s)
    (hs : ostep costModel P (es.map (Export.imp k)) oracle s = some s') :
    ∃ n t' q', M.run oracle t n = some t' ∧
      ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t n ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) t n ∧
      (s.world.halted = false → n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) := by
  obtain ⟨m, cy⟩ := t
  rcases hR with ⟨hM, hl, hp, rfl, hc⟩ | ⟨hh, hw, hq⟩
  · have hrun : s.world.halted = false := (Sel.pkg_run _ _ _ _ hM.1).1
    cases himp : impAt P (es.map (Export.imp k)) s with
    | some x =>
      obtain ⟨im, args, d⟩ := x
      -- a call of an import runs at least the call instruction
      obtain ⟨n, t', q', h1, hn, h2, h3, h4, h5⟩ := orc_imp H cy hM hl hp hc hinv hcov (hap hrun) himp hs
      exact ⟨n, t', q', h1, h2, h3, h4, h5, fun _ h => absurd h (by omega)⟩
    | none =>
      -- a step of the module's own code, by the one-step simulation with lent blocks
      simp only [ostep, hrun, Bool.false_eq_true, ite_false, himp] at hs
      have hB : (conv k c mb {} bt lf).need P ≤ 8 * N := by
        show (Lin.needs (frameModel.words k c) P.funs).getD (botRoot P bt) 0 ≤ 8 * N
        have := H.need; have := H.room; omega
      obtain ⟨n, t', q', hrun', hR', hle, hall, hprog, hown⟩ :=
        rc_match_with (S := lentPkg k c mb P A symTab lo N bt lf wr)
          (Sel.OwnBefore (A := arch) Millipede.X64.linux P A symTab oracle m cy)
          (fun o m₀ s t h => Sel.pkg_run o m₀ (Sel.strip s) t h.1) H.budget hM hp hs (by
            obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ := lentStep H.kc H.sel H.wf H.size hB hM
              (writesIn_of hM hl hcov (hap hrun) hs) hs (H.callsCode himp)
            exact ⟨n, m', h1, h2, h3, h4, h5, h6⟩)
      refine ⟨n, t', q', hrun', ?_, hle, hall.mono fun x hx => H.osp x hx, hown.mono fun _ h => .inl h,
        fun _ => hprog⟩
      rcases hR' with ⟨hM', hp', hq'⟩ | ⟨hh', hw', hq'⟩
      · exact Or.inl ⟨hM', (Lin.step_lent hs).trans hl, hp', hq',
          H.stable _ _ (run_frame n _ _ hrun') hc⟩
      · exact Or.inr ⟨hh', hw', hq'⟩
  · have hs' : s' = s := by
      simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
    subst hs'
    exact ⟨0, (m, cy), q, rfl, Or.inr ⟨hh, hw, hq⟩, by simp, Sel.RunAll.zero hsp,
      fun _ hk => absurd hk (Nat.not_lt_zero _), fun h => by rw [hh] at h; cases h⟩

/-- `d` steps of the open run from states related by `ORc`, where every running state of the open
run before step `d` satisfies `OInv` and writes no byte of a range lent read-only, are matched by
machine steps to states related by `ORc`, as `orc_step` matches one. -/
theorem orc_upto (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {oracle : Oracle} {m₀ : State} :
    ∀ (d : Nat) {s s' : Lin.State} {t : M.State} {q : Int},
      ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s t q →
      OSp k c P es (botRoot P bt) lo N t.1 →
      (∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle s n = some x →
        OInv k c P es (botRoot P bt) oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x)) →
      (osem costModel P (es.map (Export.imp k))).run oracle s d = some s' →
      ∃ e t' q', M.run oracle t e = some t' ∧
        ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s' t' q' ∧
        (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
        Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t e ∧
        Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) t e
  | 0, s, s', t, q, hR, hsp, _, h => by
    cases h
    exact ⟨0, t, q, rfl, hR, by omega, Sel.RunAll.zero hsp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | d + 1, s, s', t, q, hR, hsp, hinv, h => by
    obtain ⟨s₁, hs, hd⟩ := Sem.run_succ_some h
    have h0 := hinv 0 s (by omega) rfl
    obtain ⟨n, t₁, q₁, hrun₁, hR₁, hle₁, hall₁, hob₁, -⟩ := orc_step H hcov hR hsp h0.1 h0.2 hs
    obtain ⟨e, t', q', hrun', hR', hle', hall', hob'⟩ := orc_upto H hcov d hR₁
      (hall₁ n (Nat.le_refl _) t₁ hrun₁)
      (fun n' x hn hx => hinv (n' + 1) x (by omega)
        (by rw [Sem.run_succ]; simp only [osem] at hs ⊢; rw [hs]; exact hx))
      hd
    exact ⟨n + e, t', q', by rw [Sem.run_add_of hrun₁]; exact hrun', hR', by omega,
      hall₁.add hrun₁ hall', hob₁.add hrun₁ hob'⟩

/-- A running state related by `LentRel` with the lent blocks `lent`, which are pairwise apart,
keeps its blocks apart: its live blocks are nested in the stack region and its lent blocks lie
apart from it. -/
theorem lentRel_sep {oracle : Oracle} {m₀ : State} {s : Lin.State} {t : M.State}
    (hM : LentRel k c mb P A symTab lo N bt lf wr oracle m₀ s t) (hl : s.blocks.lent = lent)
    (hpw : lent.Pairwise Block.Apart) : s.blocks.Sep := by
  obtain ⟨⟨-, u, hu, -, _, _, _, _, hMa⟩, hLO, -⟩ := hM
  have hb : u.blocks = (Sel.strip s).blocks := ((oC k c mb lf bt).flex P).blocks hu
  obtain ⟨-, hn⟩ := hMa.nested
  have htop := hMa.region.top
  refine sep_of_win (lo := lo) (N := N) (by omega) ?_
    (fun blk hblk => reach_win_of hMa blk (by rw [hb]; exact Blocks.mem_reach_of_live (b := (Sel.strip s).blocks) hblk))
    hLO.apart (hl ▸ hpw) hLO.canon
  have h := NestedList.pairwise hn
  rw [hb] at h; exact h

/-- Every state of the open run from a running state related by `ORc` keeps its blocks apart when
every state before it satisfies `OInv` and writes no byte of a range lent read-only. A running state
is related by `ORc` (`orc_upto`, `lentRel_sep`), and a halted one has the blocks of the state
before it. -/
theorem orc_sep (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    (hpw : lent.Pairwise Block.Apart) {oracle : Oracle} {m₀ : State} {s₀ : Lin.State}
    {t₀ : M.State} {q₀ : Int}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s₀ t₀ q₀)
    (hsp : OSp k c P es (botRoot P bt) lo N t₀.1) (h0 : s₀.world.halted = false) :
    ∀ n s, (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some s →
      (∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n' = some x →
        OInv k c P es (botRoot P bt) oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x)) →
      s.blocks.Sep := by
  intro n
  induction n with
  | zero =>
    intro s h _; cases h
    rcases hR with ⟨hM, hl, -⟩ | ⟨hh, -⟩
    · exact lentRel_sep hM hl hpw
    · rw [h0] at hh; cases hh
  | succ n ih =>
    intro s h hinv
    obtain ⟨-, t, q, -, hRs, -, -⟩ := orc_upto H hcov (n + 1) hR hsp hinv h
    rcases hRs with ⟨hMs, hls, -⟩ | ⟨hh, -⟩
    · exact lentRel_sep hMs hls hpw
    -- the halted state has the blocks of the state before it
    rw [Sem.run_add] at h
    obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s₂, hs, h0'⟩ := Sem.run_succ_some h₂
    cases h0'
    have ih₁ := ih s₁ h₁ (fun n' x hn hx => hinv n' x (by omega) hx)
    change ostep costModel P _ oracle s₁ = some _ at hs
    unfold ostep at hs
    cases hh₁ : s₁.world.halted
    · simp only [hh₁, Bool.false_eq_true, ite_false] at hs
      cases hi : impAt P (es.map (Export.imp k)) s₁ with
      | some x =>
        obtain ⟨im, args, d⟩ := x
        simp only [hi, Option.some.injEq] at hs; subst hs; exact ih₁
      | none => simp only [hi] at hs; rw [Lin.step_halt_blocks hs hh₁ hh]; exact ih₁
    · simp only [hh₁, ite_true, Option.some.injEq] at hs; subst hs; exact ih₁

/-- A running state of the open run from a running state related by `ORc` that calls an import
keeps its blocks apart after the push of any block no larger than the import's stack, and the
module's machine run passes the call's counted entry, when every state before it satisfies `OInv`
and writes no byte of a range lent read-only and its own stack with the import's is within the
open bound. `callSym_push` gives the live blocks after the push apart and `callSym_place` the
pushed block inside the stack region, which the lent blocks lie apart from. -/
theorem orc_hook (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    (hpw : lent.Pairwise Block.Apart) {oracle : Oracle} {m₀ : State} {s₀ s : Lin.State}
    {t₀ : M.State} {q₀ : Int} {n : Nat}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s₀ t₀ q₀)
    (hsp : OSp k c P es (botRoot P bt) lo N t₀.1)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some s)
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n' = some x →
      OInv k c P es (botRoot P bt) oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x))
    (hdep : odepth (frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es (botRoot P bt))
    (hs : s.world.halted = false) {im : Imp} {args : List Flat.Operand} {d : Nat}
    (himp : impAt P (es.map (Export.imp k)) s = some (im, args, d)) :
    (∀ dr, dr ≤ im.stack → (s.blocks.push dr).Sep) ∧ ∃ e x,
      (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).state e = some x ∧
      s.blocks.calls < (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).entryCount e := by
  obtain ⟨-, ⟨m, cy⟩, q, -, hRs, -, -⟩ := orc_upto H hcov n hR hsp hinv hrun
  rcases hRs with ⟨⟨⟨-, u, hu, hRA, fn₀, f₀, a₀, j₀, hMu⟩, hLO, -⟩, hl, -⟩ | ⟨hh, -⟩
  · -- the related state `u` has the blocks of `s` without lent ones and calls the same import
    obtain ⟨hfu, hpcu, -⟩ := ((oC k c mb lf bt).flex P).same hu
    simp only [Sel.strip_fn, Sel.strip_pc] at hfu hpcu
    have hbu : u.blocks = (Sel.strip s).blocks := ((oC k c mb lf bt).flex P).blocks hu
    have hu' : RegAlloc.Live.R P (lf.live P) (Sel.strip s) u := hu
    obtain ⟨fn, g', hf, hi, hI⟩ := impAt_eq_some.1 himp
    obtain ⟨e, he, rfl⟩ : ∃ e, es[g']? = some e ∧ e.imp k = im := by
      simpa [List.getElem?_map] using hI
    have hfn0 : P.funs[u.fn]? = some fn := by rw [hfu]; exact hf
    rw [hMu.hfn] at hfn0; cases hfn0
    have hiu : fn₀.code[u.pc]? = some (.call g' args d) := by rw [hpcu]; exact hi
    have himpu : impAt P (es.map (Export.imp k)) u = some (e.imp k, args, d) :=
      impAt_eq_some.2 ⟨fn₀, g', hMu.hfn, hiu, hI⟩
    have hdepu : odepth (oC k c mb lf bt).frameModel P (es.map (Export.imp k)) u ≤
        (needsOpen (oC k c mb lf bt).frameModel (es.map (Export.imp k)) P).getD
          ((oC k c mb lf bt).root P) 0 := by
      simp only [odepth, himp, himpu] at hdep ⊢
      rw [depth_flex hu', root_oC]; exact hdep
    obtain ⟨hpush, e', x, hx, hlt⟩ := callSym_push H.kc H.sel H.wf (by rw [root_oC]; exact H.room)
      (H.impSite m) H.size H.stubData hMu hRA hiu he hdepu
    have hplace := callSym_place H.kc H.sel H.wf (by rw [root_oC]; exact H.room)
      (H.impSite m) H.size H.stubData hMu hRA hiu he hdepu
    rw [hbu] at hpush hlt hplace
    refine ⟨fun dr hdr => ?_, cy + e', x, hx, hlt⟩
    have htop := hMu.region.top
    -- the live blocks after the push lie in the region, the pushed one by `callSym_place`
    refine sep_of_win (lo := lo) (N := N) (by omega) (List.pairwise_append.1 (hpush dr hdr).1).1
      (fun blk hblk => ?_) hLO.apart (hl ▸ hpw) hLO.canon
    simp only [Blocks.push, Blocks.live, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · exact hplace dr hdr
    · exact reach_win_of hMu blk (by
        rw [hbu]; exact Blocks.mem_reach_of_live (b := (Sel.strip s).blocks) (List.mem_cons.2 hblk))
  · rw [hs] at hh; cases hh

/-- Along the open run from a related state, every running state sits in the module's machine run
from `m₀`, with a machine state related to it by `ORc` (`orc_upto`, `ORc.runAt`). -/
theorem openRunAt (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {oracle : Oracle} {m₀ : State} {s₀ s : Lin.State} {t₀ : M.State} {q₀ : Int} {n : Nat}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s₀ t₀ q₀)
    (hsp : OSp k c P es (botRoot P bt) lo N t₀.1)
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n' = some x →
      OInv k c P es (botRoot P bt) oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x))
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some s) :
    ∃ t q, ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s t q ∧
      (s.world.halted = false →
        Sel.RunAt linux (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀) s t) := by
  obtain ⟨-, t, q, -, hR', -, -⟩ := orc_upto H hcov n hR hsp hinv hrun
  exact ⟨t, q, hR', hR'.runAt⟩

open Sel in
/-- The selected code entered by an outside caller that left return address `ra` and preserved
registers `regs` runs along the open run from a state related by `LentRel`, with the lent blocks
`lent`, a certified potential and a memory in the context, to the end of the open run, when every
state before the end satisfies `OInv` and writes no byte of a range lent read-only. The run ends
at the caller's return address once the open run reaches `ret` with no activation suspended, or in
a halted world. Every state of the run is within the open bound, the machine executes at most the
open clock's advance plus the starting potential and eight, a running end holds Lin's bytes outside
the stack region, and every state before the end runs own code or lies outside `avoid`. The proof
follows the run with `orc_upto`. -/
theorem orun_extL {ra : UInt64} {regs : Nat → UInt64}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g ra regs) avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {oracle : Oracle} {m₀ m : State} {s₀ s : Lin.State} {d cy : Nat}
    (hM : LentRel k c mb P A symTab lo N (.ext g ra regs) lf wr oracle m₀ s₀ (m, cy))
    (hl : s₀.blocks.lent = lent) (hp : PotOk P Ct s₀) (hc : Ctx m.mem) (hsp : OSp k c P es g lo N m)
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some x →
      OInv k c P es g oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x))
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s₀ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m, cy) e = some t ∧
      (t.2 : Int) + s₀.clock ≤ cy + pot P Ct s₀ + s.clock + 8 ∧
      RunAll oracle (OSp k c P es g lo N) (m, cy) e ∧
      ExtEndRegs k c mb P lo N g ra regs s t.1 ∧ (s.world.halted = false → MemOut lo N s t.1.mem) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m, cy) e := by
  obtain ⟨e, ⟨m₁, c₁⟩, q₁, hrun₁, hR₁, hle₁, hall₁, hob₁⟩ :=
    orc_upto H hcov d (Or.inl ⟨hM, hl, hp, rfl, hc⟩) hsp hinv hrun
  rcases hR₁ with ⟨⟨⟨-, u, hu, -, fn, f, a, j, hMu⟩, -, hMO⟩, -, hpu, rfl, -⟩ | ⟨hh, hw, rfl⟩
  · -- the open run returns from the function the caller entered
    have hrunning : s.world.halted = false := by
      obtain ⟨-, -, hw⟩ := ((oC k c mb lf (.ext g ra regs)).flex P).same hu
      simp only [Sel.strip_world] at hw
      rw [← hw]; exact hMu.run
    obtain ⟨fn', hst, hfn', hi⟩ := hend.resolve_left (by rw [hrunning]; decide)
    obtain ⟨hfu, hpcu, hstu, hmemu, hwu, -, hretu⟩ := flex_ret hu hfn' hi hst
    simp only [Sel.strip_fn, Sel.strip_pc, Sel.strip_world, Sel.strip_frame] at hfu hpcu hwu hretu
    have hfnu : P.funs[u.fn]? = some fn' := by rw [hfu]; exact hfn'
    rw [hMu.hfn] at hfnu; cases hfnu
    have hiu : fn.code[u.pc]? = some .ret := by rw [hpcu]; exact hi
    obtain ⟨n, t, L, -, hn, hpc, hsp', hmem, hwt, hres, hregs, hto, hbk, hro, hown⟩ :=
      (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main)).run_botRet_own
        (selOps_laws (lvo := lf.live P) (lf := lf) H.kc) (selOps_extP H.kc platOk_linux)
        abiOps_ownLaws asmLaws laws H.sel.sel H.wf rfl hMu hstu hiu (fun _ _ => trivial) c₁
    -- the return block's count is within the certified potential and the returned words
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpu.1
    have hok := Sel.funsOk_local H.budget u.fn fn hMu.hfn u.pc .ret hiu v
      (by rw [hfu, hpcu]; exact hv)
    simp only [Sel.instrOk, decide_eq_true_eq] at hok
    have hpot : Sel.pot P Ct s = v := by simp [Sel.pot, hv, hst, Sel.stackPot]
    have hret8 : fn.ret.length ≤ 8 := by
      have := (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main) (bt := .ext g ra regs)
        (lf := lf)).fnOk_ret fn (ctx_of asmLaws H.sel.sel H.wf hMu hiu).choose_spec.sel.ok
      simpa [abiOps, AbiOps.res] using this
    have hosp := H.osp
    refine ⟨e + n, (t, c₁ + n), by rw [Sem.run_add_of hrun₁]; exact L.run, ?_,
      hall₁.add hrun₁ (L.all.mono fun x ⟨i, h1, h2, h3⟩ => hosp x (spBound_of_match hMu h1 h2 h3)),
      ?_, fun _ => by rw [show t.mem = m₁.mem from hmem]; exact hMO,
      hob₁.add hrun₁ (hown.mono fun _ h => .inl h)⟩
    · have hn' : (n : Int) ≤ v + fn.ret.length := by
        have : (n : Int) ≤ ((counts k c mb (lf.live P)).ins P u.fn u.pc fn .ret : Int) := by
          exact_mod_cast hn
        omega
      push_cast
      omega
    · simp only [ExtEndRegs, hrunning, Bool.false_eq_true, ite_false]
      refine ⟨fn, by have h := hMu.chain; rw [hstu] at h; exact hfu.symm.trans h,
        by rw [← hfu]; exact hMu.hfn, hpc, hsp', by rw [hwt, hMu.world, hwu], fun i hi => ?_,
        fun y hy => ?_, ?_⟩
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
  · -- the open run halts
    refine ⟨e, (m₁, c₁), hrun₁, by have := hh; omega, hall₁, ?_,
      (fun h => by rw [hh] at h; cases h), hob₁⟩
    simp only [ExtEndRegs, hh, ite_true]
    exact hw

/-- The entry state with write permission kept only on the footprint `footL` is an entry state too,
because the program's code and constants are not writable anyway and the window keeps its
permissions. -/
theorem extEntry_restrictL {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) :
    ExtEntry k c mb P A symTab lo N g { m₀ with mem := m₀.mem.restrict (footL lo N wr) } := by
  have hn := Memory.restrict_narrow m₀.mem (footL lo N wr)
  have htop := hE.region.top
  refine ⟨⟨fun f hf => ?_, fun d hd => ?_⟩, Memory.restrict_wx hE.wx _, hE.pc, hE.sp,
    ⟨fun i hi => ?_, htop⟩, hE.distinct, hE.sized, hE.running⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hE.loaded.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hE.loaded.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]
  · refine ⟨by rw [hn.readable]; exact (hE.region.rw i hi).1, ?_⟩
    simp only [Memory.restrict_writable, (hE.region.rw i hi).2, Bool.true_and, footL, footW,
      Bool.or_eq_true, decide_eq_true_eq, UInt64.toNat_ofNat']
    left
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- What the caller's contract gives of the lent blocks holds of the memory with write permission
kept only on the footprint, which keeps every byte, every read permission and the write permission
of every writable lent range. -/
theorem lentEntry_restrict {m : Memory} (h : LentEntry lo N sh wr m lent) :
    LentEntry lo N sh wr (m.restrict (footL lo N wr)) lent where
  readable blk hb t ht := by
    rw [(Memory.restrict_narrow m _).readable]; exact h.readable blk hb t ht
  apart := h.apart
  canon := h.canon
  sep := h.sep
  cover := h.cover
  writable r hr t ht := by
    rw [Memory.restrict_writable, h.writable r hr t ht, footL_of_wr hr ht]; rfl

/-- A machine run from `m₀` keeps every byte outside the stack region of `N` words from `lo` when
the same number of steps also runs from `m₀` with write permission kept only on that region. The
narrowed run stores the same bytes (`run_narrow`), and it cannot write outside the region. -/
theorem run_keepsOut {oracle : Oracle} {m₀ m₁ m₁W : State} {n c c' : Nat} (hN : lo + 8 * N < 2 ^ 64)
    (hL : M.run oracle (m₀, 0) n = some (m₁, c))
    (hLW : M.run oracle ({ m₀ with mem := m₀.mem.restrict (footW lo N) }, 0) n = some (m₁W, c')) :
    ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m₁.mem.bytes y = m₀.mem.bytes y := by
  have hnW := Memory.restrict_narrow m₀.mem (footW lo N)
  obtain ⟨m', hr', hn'⟩ := run_narrow _ hnW hLW
  have heq := hL.symm.trans hr'
  have h1 : m₁.mem = m' := by injection heq with h; injection h with h1; rw [h1]
  intro y hy
  rw [h1, ← congrFun hn'.bytes y, (run_frame _ _ _ hLW).2.2 y (by
    simp only [Memory.restrict_writable, footW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine Or.inr fun ⟨h1, h2⟩ => hy ?_
    simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
    have := y.toNat_lt
    rw [Nat.mod_eq_of_lt (a := lo) (by omega)]
    omega)]
  rfl

open Sel in
/-- An outside caller's call of function `g` from an `ExtEntry` state `m₀` that lends the blocks
`lent`, whose memory is in the context, runs `g`'s entry sequence to a state related by `ORc` to
Lin's entry `extLinL`, with the certified potential of `g`'s entry, within the open bound at every
state. The entry sequence relates the state without lent blocks (`ext_begin`) and keeps every byte
outside the stack region, which the same sequence run from the memory with write permission kept
only on the region shows; so the lent blocks are related as at entry. -/
theorem ocall_beginL {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (keptReg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem)
    (hLE : LentEntry lo N sh wr m₀.mem lent) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) :
    ∃ m₁, M.run oracle (m₀, 0) ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) =
        some (m₁, (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, 0) ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) ∧
      ORc k c mb P A symTab lo N lf Ctx Ct (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x)))
        wr lent oracle m₀ (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent)
        (m₁, (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) v ∧
      OSp k c P es g lo N m₁ ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m₀, 0)
        ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) := by
  have hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N := by
    have := H.need; have := H.room; simp only [botRoot] at *; omega
  have htop := hE.region.top
  obtain ⟨m₁, hL, hall₀, hM⟩ := ext_begin H.sel (H.code g H.own) hg hB hE hfr (oracle := oracle)
  obtain ⟨-, _u, -, -, fn₀, f₀, a₀, j₀, hM₀⟩ := id hM.1
  -- the entry sequence keeps every byte outside the stack region
  obtain ⟨m₁W, hLW, -⟩ := ext_begin H.sel (H.code g H.own) hg hB (extEntry_restrict hE) hfr
    (oracle := oracle)
  have hout := run_keepsOut (by omega) hL hLW
  have hL0 : LentOk lo N wr (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) m₀.mem :=
    ⟨fun blk hb t ht => ⟨hLE.readable blk hb t ht, rfl⟩, hLE.apart, hLE.canon, hLE.writable⟩
  have hpot : pot P Ct (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) = v := by
    simp [pot, hv, stackPot]
  exact ⟨m₁, hL, hall₀.mono fun x hx => H.osp x hx,
    Or.inl ⟨⟨hM.1, Sel.lentOk_keep htop hL0 rfl (run_frame _ _ _ hL) fun y hy => ⟨hout y hy, rfl⟩,
        fun y hy => hout y hy⟩, rfl, ⟨by simp [hv], trivial⟩, hpot.symm,
      H.stable _ _ (run_frame _ _ _ hL) hc⟩,
    H.osp _ (spBound_of_match hM₀ (Nat.le_refl _) (matchAt_room hM₀).1 hM₀.sp),
    (ext_begin_own H.sel hg (H.code g H.own fn hg) hB hE).mono fun _ h => .inl h⟩

open Sel in
/-- An outside caller's call of function `g` from an `ExtEntry` state `m₀` that lends the blocks
`lent`, whose memory is in the context, runs along the open run of `g` from `extLinL` to its end,
when every state of that run before the end satisfies `OInv` and writes no byte of a range lent
read-only. The machine runs to the end that `ExtEndRegs` describes, within `g`'s entry sequence,
its certified entry potential, the open clock and eight more instructions, and a running end holds
Lin's bytes outside the stack region. `ocall_beginL` relates the entry and `orun_extL` runs on. -/
theorem ocall_extL {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (keptReg x))) avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem)
    (hLE : LentEntry lo N sh wr m₀.mem lent) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some x →
      OInv k c P es g oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x))
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m₀, 0) e = some t ∧
      (t.2 : Int) ≤ ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) + v + s.clock + 8 ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, 0) e ∧
      ExtEndRegs k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x)) s t.1 ∧
      (s.world.halted = false → MemOut lo N s t.1.mem) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m₀, 0) e := by
  obtain ⟨m₁, hL, hall₀, hR, hsp1, hob₀⟩ := ocall_beginL H hg hv hE hc hLE hfr (oracle := oracle)
  rcases hR with ⟨hM, hl, hp, hq, hc₁⟩ | ⟨hh, -⟩
  · obtain ⟨e, t, hr, hle, hall, hend', hmo, hob⟩ := orun_extL H hcov hM hl hp hc₁ hsp1 hinv hrun hend
    refine ⟨_ + e, t, by rw [Sem.run_add_of hL]; exact hr, ?_, RunAll.add hall₀ hL hall, hend', hmo,
      hob₀.add hL hob⟩
    rw [← hq] at hle; push_cast at hle ⊢; omega
  · exact absurd hh (by rw [hE.running]; decide)

open Sel in
/-- Every running state of the open run of an outside caller's call with lent memory sits in the
module's machine run from the entry state: the run reaches a state whose count of entries is the
state's count of calls (`ocall_beginL`, `openRunAt`). -/
theorem ocall_runAtL {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (keptReg x))) avoid)
    (hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem)
    (hLE : LentEntry lo N sh wr m₀.mem lent) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {n : Nat} {s : Lin.State}
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n' = some x →
      OInv k c P es g oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x))
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some s)
    (hs : s.world.halted = false) :
    ∃ e t, (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).state e = some t ∧
      (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).entryCount e = s.blocks.calls := by
  obtain ⟨m₁, -, -, hR, hsp1, -⟩ := ocall_beginL H hg hv hE hc hLE hfr (oracle := oracle)
  obtain ⟨t, q, -, hRA⟩ := openRunAt H hcov hR hsp1 hinv hrun
  exact ⟨t.2, t, (hRA hs).state, (hRA hs).calls.symm⟩

/-- The hypotheses of the open driver along the open run, before step `d`, carried to the run from
the entry with the stack oracle replaced, whose states before step `d` are the original ones with
that oracle (evidence). -/
theorem hyps_withOracle {oracle : Oracle} {s₀ s₀' : Lin.State} {O : StackOracle} {d : Nat}
    {Q : Lin.State → Prop} (hQ : ∀ x, Q x → Q (withOracle O x))
    (hrel : ∀ n x, n ≤ d → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some x →
      (osem costModel P (es.map (Export.imp k))).run oracle s₀' n = some (withOracle O x))
    (hrun : ((osem costModel P (es.map (Export.imp k))).run oracle s₀ d).isSome)
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some x → Q x) :
    ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle s₀' n = some x → Q x := by
  intro n x hn hx
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le
    (S := osem costModel P (es.map (Export.imp k))) (oracle := oracle) (Nat.le_of_lt hn) hrun)
  rw [hrel n x' (by omega) hx'] at hx; cases hx
  exact hQ _ (hinv n x' hn hx')

open Sel in
/-- The open run of an outside caller's call with lent memory passes, up to step `d` and with the
stack oracle replaced, through the states of the open run from the entry with write permission
kept only on the footprint, when the context holds that narrowed memory and every state of the run
before step `d` satisfies `OInv` and writes no byte of a range lent read-only. By induction along
the run: a step that calls an own function into a running world runs under either oracle
(`ostep_withOracle`), and `ocall_runAtL` finds the call among the narrowed machine run's counted
entries (`ownRun_narrow`). -/
theorem ocall_narrowL {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (keptReg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx (m₀.mem.restrict (footL lo N wr)))
    (hLE : LentEntry lo N sh wr m₀.mem lent) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat}
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some x →
      OInv k c P es g oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x)) :
    ∀ n x, n ≤ d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some x →
      (osem costModel P (es.map (Export.imp k))).run oracle
        (extLinL k c mb lf P A symTab lo N g oracle { m₀ with mem := m₀.mem.restrict (footL lo N wr) } fr lent) n =
        some (withOracle (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle
          { m₀ with mem := m₀.mem.restrict (footL lo N wr) }).oracle x) ∧
      x.blocks.oracle = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle := by
  have hE' := extEntry_restrictL (wr := wr) hE
  have hLE' : LentEntry lo N sh wr ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State).mem lent :=
    lentEntry_restrict hLE
  have hcov : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr := hLE.cover
  replace hc : Ctx ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State).mem := hc
  -- the narrowed run and its stack oracle
  generalize hmN : ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State) = mN at hE' hc hLE' ⊢
  generalize hO : (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle mN).oracle = O
  have hstart : extLinL k c mb lf P A symTab lo N g oracle mN fr lent =
      withOracle O (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) := by
    subst hmN hO; rfl
  -- each state of the open run up to `d` is, with the oracle replaced, a state of the narrowed
  -- open run, and the oracles agree below the call count of each running one
  have key : ∀ j, j ≤ d → ∀ n x, n ≤ j → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some x →
      (osem costModel P (es.map (Export.imp k))).run oracle
        (extLinL k c mb lf P A symTab lo N g oracle mN fr lent) n = some (withOracle O x) ∧
      x.blocks.oracle = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle ∧
      (x.world.halted = false → ∀ i, i < x.blocks.calls →
        O i = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle i) := by
    intro j
    induction j with
    | zero =>
      intro _ n x hn hx
      obtain rfl : n = 0 := by omega
      cases hx
      exact ⟨by rw [hstart]; rfl, rfl, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hjd n x hn hx
      by_cases hnj : n ≤ j
      · exact ih (by omega) n x hnj hx
      obtain rfl : n = j + 1 := by omega
      rw [Sem.run_add] at hx
      obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨s₂, hs, h0⟩ := Sem.run_succ_some h₂
      have h0' : s₂ = x := Option.some.inj h0
      subst s₂
      obtain ⟨hn₁, ho₁, ha₁⟩ := ih (by omega) j s₁ (Nat.le_refl _) h₁
      obtain ⟨s'', hs'', hU⟩ := ostep_withOracle hs O
      have hrun'' : (osem costModel P (es.map (Export.imp k))).run oracle
          (extLinL k c mb lf P A symTab lo N g oracle mN fr lent) (j + 1) = some s'' :=
        (Sem.run_add_of hn₁ 1).trans (Sem.run_one (S := osem costModel P (es.map (Export.imp k))) hs'')
      -- the oracles agree below the count of `x` when `x` is running
      have hag : x.world.halted = false → ∀ i, i < x.blocks.calls →
          O i = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle i := by
        intro hx' i hi
        have hr₁ : s₁.world.halted = false := by
          cases hh : s₁.world.halted
          · rfl
          · rw [hU.halted hh, hh] at hx'; cases hx'
        by_cases hlt : i < s₁.blocks.calls
        · exact ha₁ hr₁ i hlt
        -- the step from `s₁` makes call `i`, which the narrowed machine run counts
        obtain ⟨e, t, he, hc'⟩ := ocall_runAtL (m₀ := mN) (by subst hmN; exact H) hcov hg hv hE' hc
          hLE' (by subst hmN; exact hfr)
          (fun n' y hn' hy => by
            obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le
              (S := osem costModel P (es.map (Export.imp k))) (oracle := oracle) (by omega : n' ≤ j)
              (by rw [h₁]; rfl))
            obtain ⟨h1, -, -⟩ := ih (by omega) n' y' (by omega) hy'
            rw [h1] at hy; cases hy
            exact hinv n' y' (by omega) hy')
          hrun'' (by rw [hU.world_under]; exact hx')
        subst hmN hO
        exact ownRun_narrow _ he (Nat.lt_of_lt_of_eq
          (by have := hU.calls_under; have := hU.calls_succ; omega) hc'.symm)
      refine ⟨?_, hU.oracle.trans ho₁, hag⟩
      rw [hrun'', hU.agree fun hlt hx' => by
        rw [ho₁]; exact hag hx' _ (by have := hU.calls_succ; omega)]
  intro n x hn hx
  have h := key d (Nat.le_refl _) n x hn hx
  subst hO hmN
  exact ⟨h.1, h.2.1⟩

/-- `OCallExtFootL.Statement` holds: an outside caller's call with lent memory runs along the open
run to the end that `ExtEnd` describes and keeps every byte outside the footprint. The proof runs
`ocall_extL` from the entry with write permission kept only on the footprint, along the same open
run with the oracle replaced (`ocall_narrowL`), and moves the machine run to the real entry by
`run_narrow`; the narrowed run stores nowhere outside the footprint (`keep_of_footL`). -/
theorem ocall_ext_footL : OCallExtFootL.Statement := by
  intro k c mb P A symTab lo N lf Ctx es costModel Ct avoid g m₀ sh wr lent H fn hg v hv oracle hE hc
    hLE fr hfr d s hinv hap hrun hend
  have hinv' : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some x →
      OInv k c P es g oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x) :=
    fun n x hn hx => ⟨hinv n x hn hx, fun hw => hap n x hn hx hw⟩
  have hnar := ocall_narrowL H hg hv hE hc hLE hfr hinv'
  have hE' := extEntry_restrictL (wr := wr) hE
  have hLE' : LentEntry lo N sh wr ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State).mem lent :=
    lentEntry_restrict hLE
  replace hc : Ctx ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State).mem := hc
  generalize hmN : ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State) = mN at hE' hc hnar hLE'
  have hrunN := (hnar d s (Nat.le_refl _) hrun).1
  -- the narrowed entry runs to its end
  obtain ⟨e, t, hr, hle, hall, hendR, hmo, hob⟩ := ocall_extL (m₀ := mN) (by subst hmN; exact H)
    hLE.cover hg hv hE' hc hLE' (by subst hmN; exact hfr)
    (hyps_withOracle (Q := fun x => OInv k c P es g oracle x ∧
        (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x)) (fun _ h => h)
      (fun n x hn hx => (hnar n x hn hx).1) (by rw [hrun]; rfl) hinv')
    hrunN hend
  subst hmN
  -- the run from the real entry stores the same bytes
  have hn := Memory.restrict_narrow m₀.mem (footL lo N wr)
  obtain ⟨m', hr', hn'⟩ := run_narrow e (p := ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) }, 0)) hn hr
  refine ⟨e, ({ t.1 with mem := m' }, t.2), hr', hle,
    runAll_narrow (fun x y h hx => by unfold OSp at hx ⊢; rw [← h]; exact hx) hn hall (by rw [hr]; rfl),
    extEnd_of_regs (extEndRegs_narrow hn' hendR) (fun hh a ha => by
      show m'.bytes a = _; rw [← congrFun hn'.bytes a]; exact hmo hh a ha),
    fun a ha => by show m'.bytes a = _; rw [← congrFun hn'.bytes a]; exact keep_of_footL hr ha,
    runBefore_narrow (fun x y h hx => by unfold OwnOr at hx ⊢; rw [← h]; exact hx) hn hob
      (by rw [hr]; rfl)⟩

open Sel in
/-- `OCallSepL.Statement` holds: every state of the open run of an outside caller's call with lent
memory keeps its blocks apart, and at a call of an import in a running world after the push of any
block within the import's stack. With the stack oracle replaced, the state is one of the open run
from the narrowed entry (`ocall_narrowL`), which `ORc` relates to the narrowed machine run
(`ocall_beginL`), so `orc_sep` and `orc_hook` apply there; the push reads the oracle only at the
call's count, where the narrowed and the real oracle agree (`ownRun_narrow`). -/
theorem ocall_sepL : OCallSepL.Statement := by
  intro k c mb P A symTab lo N lf Ctx es costModel Ct avoid g m₀ sh wr lent H fn hg v hv oracle hE hc
    hLE fr hfr n s hinv hap hrun
  have hinv' : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n' = some x →
      OInv k c P es g oracle x ∧ (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x) :=
    fun n' x hn hx => ⟨hinv n' x hn hx, fun hw => hap n' x hn hx hw⟩
  have hnar := ocall_narrowL H hg hv hE hc hLE hfr hinv'
  have hE' := extEntry_restrictL (wr := wr) hE
  have hLE' : LentEntry lo N sh wr ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State).mem lent :=
    lentEntry_restrict hLE
  replace hc : Ctx ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State).mem := hc
  generalize hmN : ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) } : State) = mN at hE' hc hnar hLE'
  have H' : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word mN.mem lo (N - 1))
      (fun x => mN.regs.gpr (keptReg x))) avoid := by subst hmN; exact H
  obtain ⟨m₁, -, -, hR, hsp1, -⟩ := ocall_beginL H' hg hv hE' hc hLE' (by subst hmN; exact hfr)
    (oracle := oracle)
  have hinvN := hyps_withOracle (Q := fun x => OInv k c P es g oracle x ∧
      (x.world.halted = false → WritesApartAt P (es.map (Export.imp k)) sh x)) (fun _ h => h)
    (fun n' x hn hx => (hnar n' x hn hx).1) (by rw [hrun]; rfl) hinv'
  have hrunN := (hnar n s (Nat.le_refl _) hrun).1
  have hsep := orc_sep H' hLE.cover hLE.sep hR hsp1 hE'.running n _ hrunN hinvN
  refine ⟨hsep, fun hdep hw im args d himp dr hdr => ?_⟩
  -- the narrowed state calls the import at the count where the narrowed and real oracles agree
  obtain ⟨hpush, e, x, he, hlt⟩ := orc_hook H' hLE.cover hLE.sep hR hsp1 hrunN hinvN hdep hw himp
  have hag : (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle
      { regs := m₀.regs, mem := m₀.mem.restrict (footL lo N wr), world := m₀.world }).oracle s.blocks.calls =
      s.blocks.oracle s.blocks.calls := by
    rw [(hnar n s (Nat.le_refl _) hrun).2]
    subst hmN
    exact ownRun_narrow _ he hlt
  exact push_sep_withOracle hag (hpush dr hdr)

end Driver

end Millipede.Comp.X64
