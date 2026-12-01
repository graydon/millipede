module

public import Millipede.Link.CStepOther
public import Millipede.Target.X64.AbiAlign

@[expose] public section

/-!
# The driver's laws for a program with C calls

This module proves `CDriveLaws.Statement`: the selected code of a program with C calls on x64
Linux follows a run of `CStep` under the C-ABI conformance `CAbi`. The relation is `CDrv`, which
is `CRun` or, at the start, `CRel` with its potential raised to `0`, which the budget check allows.

## Theorem map

- `cStep_clock` shifts a `CStep` to a state with another clock, and `cStep_flex` carries a `CStep`
  of a state to a state that differs from it only in dead locations. Both use `step_clock`,
  `Flex.step` and, at a C call, `costOf_eq_of_event`.
- `cRel_match` runs the entry sequence from the start, so a running related state is matched by
  `MatchAt` with its potential certified.
- `depth_cCall_le` bounds the stack at a C call by the program's need.
- `cCall_drive` is the driver's step at a C call: `cCall_step` from the matched state, carried
  back to the run's state by `cStep_flex` and `cStep_clock`.
- `cDriveLaws` assembles the laws from `cCall_drive`, `cOther_step` and `cRun_boundary`, and
  `ccallSound` closes `CCallSound.Statement` by `ccallSound_of_laws`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-! ## Small facts -/

/-- `budgetAt` is the budget check of the certificate it computes. -/
theorem budgetAt_eq (k c : Nat) (costModel : CostModel) (P : Lin.Prog) (mb : Sel.Flags)
    (pl : Millipede.X64.Plat) :
    Millipede.X64.budgetAt (k, c) costModel P mb pl =
      Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P) pl) costModel P
        (Sel.potential (Millipede.X64.counts k c mb (RegAlloc.Live.of P) pl) costModel P).get := by
  have h := Millipede.X64.instrsArr_agreeP k c mb (RegAlloc.Live.of P) P pl
  simp only [Millipede.X64.budgetAt, Sel.budgetOk, Sel.potential, Millipede.X64.counts,
    RegAlloc.natAt_retLens_eq, Sel.potentialOf_congr h, Sel.funsOk_congr h]
  rfl

theorem fitOut_length : ∀ (caps : List Nat) (bss : List (List UInt8)),
    (fitOut caps bss).length = caps.length
  | [], _ => rfl
  | _ :: caps, [] => by simp [fitOut, fitOut_length caps []]
  | _ :: caps, _ :: bss => by simp [fitOut, fitOut_length caps bss]

theorem fitOut_nil : ∀ caps : List Nat, fitOut caps [] = List.replicate caps.length []
  | [] => rfl
  | _ :: caps => by simp [fitOut, fitOut_nil caps, List.replicate_succ]

/-- The declared cost of a C call depends only on its event: two calls with the same event under
some replies have the same cost. -/
theorem costOf_eq_of_event {x : CFn} {vs vs' : List UInt64} {h h' : Flat.Heap} {r r' : Reply}
    (he : (x.call vs h).event r = (x.call vs' h').event r') : x.costOf vs h = x.costOf vs' h' := by
  unfold CFn.costOf
  simp only [Call.event, Event.mk.injEq] at he ⊢
  obtain ⟨h1, h2, h3, -, h5⟩ := he
  have hl := congrArg List.length h5
  rw [fitOut_length, fitOut_length] at hl
  rw [h1, h2, h3, fitOut_nil, fitOut_nil, hl]

/-! ## States that differ only in dead locations -/

/-- The share of the potential, the certification and the frames of suspended activations that
the lock-step relation keeps, because it keeps their functions and positions. -/
theorem stackRel_same {P : Lin.Prog} {maps : Array (Array RegAlloc.LocMap)} {N : Sel.Cert}
    {frameModel : FrameModel} : ∀ (g : Nat) (st st' : List Lin.Act),
    RegAlloc.StackRel P maps g st st' →
      Sel.stackPot P N g st' = Sel.stackPot P N g st ∧ (Sel.StackOk P N g st ↔ Sel.StackOk P N g st') ∧
      (st'.map fun a => P.frameBytes frameModel a.fn).sum = (st.map fun a => P.frameBytes frameModel a.fn).sum
  | _, [], [], _ => by simp [Sel.stackPot, Sel.StackOk]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | g, a :: st, b :: st', hs => by
    obtain ⟨hf, hp, -, h⟩ := hs
    obtain ⟨i1, i2, i3⟩ := stackRel_same a.fn st st' h
    simp only [Sel.stackPot, Sel.StackOk, List.map_cons, List.sum_cons, hf, hp]
    exact ⟨by rw [i1], ⟨fun ⟨h1, h2⟩ => ⟨h1, i2.1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, i2.2 h2⟩⟩, by rw [i3]⟩

/-- States related up to dead locations have the same clock, potential, certification and
stack depth. -/
theorem flex_same {P : Lin.Prog} {N : Sel.Cert} {frameModel : FrameModel} {a b : Lin.State}
    (h : (RegAlloc.Live.flex P).R a b) :
    b.clock = a.clock ∧ Sel.pot P N b = Sel.pot P N a ∧ (Sel.PotOk P N a ↔ Sel.PotOk P N b) ∧
      b.depth frameModel P = a.depth frameModel P := by
  change RegAlloc.Live.R P (RegAlloc.Live.of P) a b at h
  cases hl : RegAlloc.Live.of P with
  | none => rw [hl] at h; cases h; exact ⟨rfl, rfl, Iff.rfl, rfl⟩
  | some lv =>
    rw [hl] at h
    obtain ⟨i1, i2, i3⟩ := stackRel_same (N := N) (frameModel := frameModel) _ _ _ h.stack
    refine ⟨h.clock, ?_, ?_, ?_⟩
    · simp only [Sel.pot, h.fn, h.pc, i1]
    · simp only [Sel.PotOk, h.fn, h.pc, i2]
    · simp only [Lin.State.depth, h.fn, i3]

/-- Setting the same world and clock in two states related up to dead locations keeps them
related. -/
theorem flex_set {P : Lin.Prog} {a b : Lin.State} (h : (RegAlloc.Live.flex P).R a b) (w : World)
    (cl : Nat) : (RegAlloc.Live.flex P).R { a with world := w, clock := cl } { b with world := w, clock := cl } := by
  change RegAlloc.Live.R P (RegAlloc.Live.of P) a b at h
  change RegAlloc.Live.R P (RegAlloc.Live.of P) _ _
  cases hl : RegAlloc.Live.of P with
  | none => rw [hl] at h; cases h; rfl
  | some lv => rw [hl] at h; exact ⟨h.fn, h.pc, h.mem, rfl, rfl, h.frame, h.stack⟩

/-- Setting the same clock in two states related up to dead locations keeps them related. -/
theorem flex_clock {P : Lin.Prog} {a b : Lin.State} (h : (RegAlloc.Live.flex P).R a b) (cl : Nat) :
    (RegAlloc.Live.flex P).R { a with clock := cl } { b with clock := cl } := by
  change RegAlloc.Live.R P (RegAlloc.Live.of P) a b at h
  change RegAlloc.Live.R P (RegAlloc.Live.of P) _ _
  cases hl : RegAlloc.Live.of P with
  | none => rw [hl] at h; cases h; rfl
  | some lv => rw [hl] at h; exact ⟨h.fn, h.pc, h.mem, h.world, rfl, h.frame, h.stack⟩

/-! ## Moving a `CStep` -/

/-- A `CStep` does not move the clock back. -/
theorem CStep.clock_le {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (h : CStep costModel D P fns oracle s s') : s.clock ≤ s'.clock := by
  cases h with
  | lin _ hs => exact (Lin.step_mono _ _ _ _ _ _ hs).2
  | cCall _ _ _ _ _ hs => have := (Lin.step_mono _ _ _ _ _ _ hs).2; simp only; omega

/-- A `CStep` from a state with any other clock reaches the same successor, with the clock
shifted by the same amount. -/
theorem cStep_clock {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (cl : Nat) (h : CStep costModel D P fns oracle s s') :
    CStep costModel D P fns oracle { s with clock := cl } { s' with clock := cl + (s'.clock - s.clock) } := by
  cases h with
  | lin hnc hs => exact .lin hnc (step_clock cl hs)
  | cCall r es hx hat hk hs =>
    rename_i s₁ x d args n
    have hle := (Lin.step_mono _ _ _ _ _ _ hs).2
    have h := CStep.cCall (s := { s with clock := cl }) (oracle := oracle) r es hx hat hk (step_clock cl hs)
    have e : cl + (s₁.clock + x.costOf ((cOps args).map (Flat.Operand.eval s.frame)) s.mem - s.clock) =
        cl + (s₁.clock - s.clock) + x.costOf ((cOps args).map (Flat.Operand.eval s.frame)) s.mem := by
      omega
    simp only [e]
    exact h

/-- A `CStep` of a state `b` is matched by a `CStep` of a state `a` that differs from `b` only in
dead locations, when `a` takes a Lin step under every oracle, and the successors differ only in
dead locations. -/
theorem cStep_flex {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {a b b' : Lin.State} (hR : (RegAlloc.Live.flex P).R a b)
    (hprog : ∀ o, ∃ a₁, Lin.step costModel D P o a = some a₁) (h : CStep costModel D P fns oracle b b') :
    ∃ a', CStep costModel D P fns oracle a a' ∧ (RegAlloc.Live.flex P).R a' b' := by
  obtain ⟨hfn, hpc, hw⟩ := (RegAlloc.Live.flex P).same hR
  cases h with
  | lin hnc hs =>
    obtain ⟨a₁, ha⟩ := hprog oracle
    obtain ⟨b₁, hb, hR₁⟩ := (RegAlloc.Live.flex P).step hR ha
    rw [hs] at hb; cases hb
    refine ⟨a₁, .lin (fun hh fn hf sym nr d args n hi => ?_) ha, hR₁⟩
    exact hnc (by rw [hw]; exact hh) fn (by rw [hfn]; exact hf) sym nr d args n (by rw [hpc]; exact hi)
  | cCall r es hx hat hk hs =>
    rename_i s₁ x d args n
    obtain ⟨a₁, ha⟩ := hprog (Oracle.const r)
    obtain ⟨b₁, hb, hR₁⟩ := (RegAlloc.Live.flex P).step hR ha
    rw [hs] at hb; cases hb
    have hatA : CCallAt P a x d args n := by
      obtain ⟨hh, fn, hf, hi⟩ := hat
      exact ⟨by rw [← hw]; exact hh, fn, by rw [← hfn]; exact hf, by rw [← hpc]; exact hi⟩
    -- the two calls have the same event, so the same declared cost
    obtain ⟨ra, hwa⟩ := step_cCall_world hatA hk ha
    obtain ⟨rb, hwb⟩ := step_cCall_world hat hk hs
    have hw₁ := ((RegAlloc.Live.flex P).same hR₁).2.2
    rw [hwa, hwb, hw] at hw₁
    have hev := (List.append_cancel_left (World.mk.inj hw₁).1)
    simp only [List.cons.injEq, and_true] at hev
    have hcost := costOf_eq_of_event hev
    have hcl := (flex_same (N := fun _ _ => none) (frameModel := Millipede.X64.frameModel) hR₁).1
    refine ⟨_, .cCall r es hx hatA hk ha, ?_⟩
    have := flex_set hR₁ ⟨a.world.events ++ es, x.noreturn⟩ (a₁.clock + x.costOf ((cOps args).map (Flat.Operand.eval a.frame)) a.mem)
    rw [hw, hcl, hcost]
    exact this

/-! ## The relation at a running state -/

section Drive
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {Nc : Sel.Cert}

/-- A running state related by `CRel` is matched, after the entry sequence when it is the start,
by a machine state related by the backend's `Match` with the state's potential certified, which
with the instructions run is paid by the related potential. -/
theorem cRel_match (hsel : Millipede.X64.select k c P mb Compile.cPlat = .ok A) (hCtx : Stable Ctx)
    {oracle : Oracle} {s : Lin.State} {t : MX.State} {q : Int}
    (hR : CRel k c mb P A symTab lo N Ctx Nc s t q) (hh : s.world.halted = false) :
    ∃ e m₁ cl, MX.run oracle t e = some (m₁, t.2 + e) ∧
      (cPkg k c mb P A symTab lo N).Match { s with clock := cl } m₁ ∧ Sel.PotOk P Nc { s with clock := cl } ∧
      (e : Int) + Sel.pot P Nc { s with clock := cl } ≤ q ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) t e ∧ Ctx m₁.mem := by
  obtain ⟨hc, hsp, cl, hRc⟩ := hR
  obtain ⟨m, cy⟩ := t
  rcases hRc with (⟨hM, hp, rfl⟩ | ⟨hh', -, -⟩) | ⟨hinit, hI, hp, rfl⟩
  · exact ⟨0, m, cl, rfl, hM, hp, by simp, Sel.RunAll.zero hsp, hc⟩
  · exact absurd hh' (by simp [hh])
  · -- the start: the entry sequence
    obtain ⟨m₁, fn, f, a, j, hst, hM₁, hall₁⟩ := Millipede.X64.sim_entryP (oracle := oracle) hsel hI cy
    have hallE : Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) (m, cy)
        ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).entry P) :=
      hall₁.mono fun x hx => hx.elim (fun h => by
          show (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ _; rw [h, hI.1.sp]; simp)
        (fun h => Sel.spBound_of_match hM₁ (Nat.le_refl _) (Sel.matchAt_room hM₁).1 (h.trans hM₁.sp))
    rw [← hinit] at hM₁
    exact ⟨_, m₁, cl, hst, ⟨_, RegAlloc.Flex.refl _ _, fn, f, a, j, hM₁⟩, hp, Int.le_refl _, hallE,
      hCtx _ _ (Millipede.X64.run_frame _ _ _ hst) hc⟩

/-- At a C call the stack of the related activations and the call's declared stack fit in the
program's stack bound. -/
theorem depth_cCall_le {s : Lin.State} {m : MState Regs} {fn : Lin.Fn} {f : Asm.Fn Millipede.X64.arch}
    {a : UInt64} {j : Nat}
    (hM : Sel.MatchAt (Millipede.X64.conv k c mb Compile.cPlat) P A symTab lo N s m fn f a j)
    {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    s.depth (Millipede.X64.frameModel.words k c) P + cCallStack (some n) ≤
      P.stackBytes (Millipede.X64.frameModel.words k c) := by
  have h1 := Sel.bchain_le (Millipede.X64.frameModel.words k c) P _ s.stack s.fn hM.chain
  have h2 := Lin.needs_get (Millipede.X64.frameModel.words k c) P.funs s.fn fn hM.hfn
  have h3 := Lin.cStack_le_callMax ((Lin.needs (Millipede.X64.frameModel.words k c) P.funs).take s.fn)
    fn.code _ (List.mem_of_getElem? hi)
  have h4 : P.frameBytes (Millipede.X64.frameModel.words k c) s.fn =
      (Millipede.X64.frameModel.words k c).frame fn.frame := by simp [Lin.Prog.frameBytes, hM.hfn]
  have h5 : (Millipede.X64.conv k c mb Compile.cPlat).root P = P.main := rfl
  have h6 : (Lin.Instr.ext sym nr d args (some n)).cStack = cCallStack (some n) := rfl
  simp only [List.getD_eq_getElem?_getD, h2, Option.getD_some, Lin.fnNeed, h5] at h1
  simp only [Lin.State.depth, h4, Lin.Prog.stackBytes, List.getD_eq_getElem?_getD]
  omega

/-- At a reactor-step boundary the potential of a state related by `CRun` is `0`: a running state
there is at the reactor loop's test `jz 1` with no activation suspended, whose certified potential
the budget check sets to `0`, and a halted state has potential `0`. -/
theorem cRun_boundary {costModel : CostModel}
    (hb : Sel.funsOk ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).ins P)
      (RegAlloc.retLen P) costModel Nc 0 P.funs = true)
    {s : Lin.State} {t : MX.State} {q : Int} (hR : CRun k c mb P A symTab lo N Ctx Nc s t q)
    (hbd : AtBoundary P s) : q = 0 := by
  obtain ⟨-, -, cl, hRc⟩ := hR
  rcases hRc with ⟨hM, hp, rfl⟩ | ⟨-, -, rfl⟩
  · obtain ⟨hst, fn, l, hf, hi⟩ := hbd (Sel.pkg_run _ _ hM).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
    have hok := Sel.funsOk_local hb s.fn fn hf s.pc _ hi v hv
    have h1 : ((1 : UInt64) = 0) = False := by decide
    simp only [Sel.instrOk, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [Sel.pot_eq hv]
    show v + Sel.stackPot P Nc s.fn s.stack = 0
    rw [hst, hok.2]; rfl
  · rfl

/-- The driver's step at a call of a C function. Take a program selected on `cPlat` with its C
functions `fns`, whose code conforms to `CAbi`, a stack region whose top is a multiple of 16 and
holds the stack bound, and a running state `s` at a C call, related by `CRel` to machine state `t`
at potential `q`, that takes a Lin step under every oracle. Then the machine runs at least one
instruction to a state related by `CRun` to a `CStep` successor of `s`, paid by `q` and the
clock's advance, keeping the stack within `Sel.SpBound`. The proof matches `s` after the entry
sequence (`cRel_match`), runs the call by `cCall_step` from the matched state, and carries its
`CStep` back to `s` by `cStep_flex` and `cStep_clock`. -/
theorem cCall_drive {exts : List (String × CExt)} {fns : List CFn} {D : UInt64} (hk : Millipede.X64.KC k c)
    (hsel : Millipede.X64.select k c P mb Compile.cPlat = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ 8 * N) (hCtx : Stable Ctx)
    (hD : D = (Millipede.X64.conv k c mb Compile.cPlat).base symTab) (hDM : D.toNat + P.mem ≤ 2 ^ 64)
    (htop : (lo + 8 * N) % 16 = 0)
    (hb : Sel.funsOk ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).ins P)
      (RegAlloc.retLen P) Millipede.X64.costModel Nc 0 P.funs = true)
    (hC : CFnsOf exts P fns) (habi : CAbi symTab Ctx D P.mem fns)
    {oracle : Oracle} {s : Lin.State} {t : MX.State} {q : Int}
    (hprog : ∀ o, ∃ s₁, Lin.step Millipede.X64.costModel D P o s = some s₁)
    (hR : CRel k c mb P A symTab lo N Ctx Nc s t q) (hh : s.world.halted = false) {fn : Lin.Fn}
    (hf : P.funs[s.fn]? = some fn) {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    ∃ s' e t' q', CStep Millipede.X64.costModel D P fns oracle s s' ∧ MX.run oracle t e = some t' ∧
      CRun k c mb P A symTab lo N Ctx Nc s' t' q' ∧ (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) t e ∧ 0 < e := by
  -- the C function of the call, its kinds, address and conformance
  have hmf := List.mem_of_getElem? hf
  have hmi := List.mem_of_getElem? hi
  obtain ⟨x, hx, hsym, hnr, hsig⟩ := hC.calls fn hmf sym nr d args n hmi
  have hstk := hC.stack fn hmf sym nr d args n hmi x hx hsym
  have hkind : cKinds args = some x.kinds := (cKinds_iff args x.kinds).2 ⟨hsig, hC.noConst fn hmf sym nr d args n hmi⟩
  obtain ⟨ag, hag⟩ := Option.isSome_iff_exists.mp (habi.placed x hx)
  have hxabi := habi.abi x hx ag hag
  subst hsym hnr hstk
  -- the matched state after the entry sequence
  obtain ⟨e₀, m₁, cl, hrun₀, ⟨u, hRu, fnu, f, a, j, hMu⟩, hp, hacc₀, hall₀, hc₁⟩ := cRel_match (oracle := oracle) hsel hCtx hR hh
  obtain ⟨hfnu, hpcu, hwu⟩ := (RegAlloc.Live.flex P).same hRu
  obtain ⟨hclu, hpotu, hpoku, hdepu⟩ :=
    flex_same (N := Nc) (frameModel := Millipede.X64.frameModel.words k c) hRu
  have hfu : P.funs[u.fn]? = some fn := by rw [hfnu]; exact hf
  have hiu : fn.code[u.pc]? = some (.ext x.sym x.noreturn d args (some x.stack)) := by rw [hpcu]; exact hi
  obtain rfl : fnu = fn := by have h := hMu.hfn; rw [hfu] at h; exact (Option.some.inj h).symm
  have hat : CCallAt P u x d args x.stack := ⟨by rw [hwu]; exact hh, fnu, hfu, hiu⟩
  -- the standard convention, and `rsp` aligned at the call
  obtain ⟨b, hCx⟩ := Sel.ctx_of Millipede.X64.asmLaws (Millipede.X64.select_okP hsel) hwf hMu hiu
  obtain ⟨dd, hsi, -⟩ := hCx.instr
  have hsi' : Millipede.X64.selInstr k c mb (RegAlloc.Live.of P) P u.fn u.pc fnu
      (.ext x.sym x.noreturn d args (some x.stack)) Compile.cPlat = .ok (b, dd) := hsi
  have ha := (Millipede.X64.selInstr_cCall hsi').2.1
  have hal := Millipede.X64.abi_align_cCall ha htop (.of_select hsel) hwf hMu hiu
  -- the call's stack fits the bound
  have hdep : u.depth (Millipede.X64.conv k c mb Compile.cPlat).frameModel P + 8 * ((x.stack - 1) / 8 + 1) ≤
      (Millipede.X64.conv k c mb Compile.cPlat).need P + (Millipede.X64.conv k c mb Compile.cPlat).win := by
    have := depth_cCall_le hMu hiu
    have hn : (Millipede.X64.conv k c mb Compile.cPlat).need P = P.stackBytes (Millipede.X64.frameModel.words k c) :=
      Sel.Conv.need_main rfl P
    rw [hn]; exact Nat.le_trans this (Nat.le_add_right _ _)
  have hbN : (Millipede.X64.conv k c mb Compile.cPlat).need P + (Millipede.X64.conv k c mb Compile.cPlat).win ≤ 8 * N := by
    rw [Sel.Conv.need_main rfl P]; exact hB
  -- Lin steps from the matched state under every oracle
  have hprogu : ∀ o, ∃ u₁, Lin.step Millipede.X64.costModel D P o u = some u₁ := fun o => by
    obtain ⟨s₁, h₁⟩ := hprog o
    obtain ⟨u₁, hu₁, -⟩ := (RegAlloc.Live.flex P).step hRu (step_clock cl h₁)
    exact ⟨u₁, hu₁⟩
  -- the call
  obtain ⟨s', n', m', hst, hrun, hpos, hctx', hall, hres⟩ :=
    cCall_step (bt := .main) (lf := .of) (bound := _) (Nc := Nc) (oracle := oracle) (t := t.2 + e₀)
      ha hk hCtx (.of_select hsel) hwf hbN hD hDM hb hx hat hfu hiu hkind hag hxabi hc₁ hMu hal
      ((hpoku).1 hp) hdep (fun r => hprogu (Oracle.const r))
  -- the step carried back to the run's state
  obtain ⟨a', hstA, hRA⟩ := cStep_flex hRu (fun o => let ⟨_, h₁⟩ := hprog o; ⟨_, step_clock cl h₁⟩) hst
  have hstS := cStep_clock s.clock hstA
  have hle := hstA.clock_le
  obtain ⟨hcla, hpota, hpoka, -⟩ :=
    flex_same (N := Nc) (frameModel := Millipede.X64.frameModel.words k c) hRA
  obtain ⟨-, -, hwa⟩ := (RegAlloc.Live.flex P).same hRA
  have hallS : Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
      (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) (m₁, t.2 + e₀) n' := hall
  obtain ⟨m, τ⟩ := t
  have hrunT : MX.run oracle (m, τ) (e₀ + n') = some (m', τ + e₀ + n') := by
    rw [Sem.run_add_of hrun₀]; exact hrun
  have hallT := hall₀.add hrun₀ hallS
  have hsp' := hallS n' (Nat.le_refl _) _ hrun
  have hclu' : u.clock = cl := hclu
  have hle' : cl ≤ a'.clock := hle
  have hpotu' : Sel.pot P Nc u = Sel.pot P Nc { s with clock := cl } := hpotu
  rcases hres with ⟨hnr, hpok', hacc, s'', hRs'', fn', f', a'', j', hM'⟩ | ⟨hnr, hw', hacc⟩
  · -- the call returns: the successor is matched up to dead locations
    refine ⟨_, e₀ + n', (m', τ + e₀ + n'), Sel.pot P Nc s', hstS, hrunT,
      ⟨hctx', hsp', cl, .inl ⟨⟨s'', ?_, fn', f', a'', j', hM'⟩, ?_, ?_⟩⟩, ?_, hallT, by omega⟩
    · rw [hclu'] at hRs''
      exact (RegAlloc.Live.flex P).trans (flex_clock hRA cl) hRs''
    · exact hpoka.2 hpok'
    · exact hpota
    · have := hcla; push_cast; omega
  · -- the call does not return: both have halted with the same world
    refine ⟨_, e₀ + n', (m', τ + e₀ + n'), 0, hstS, hrunT,
      ⟨hctx', hsp', cl, .inr ⟨?_, ?_, rfl⟩⟩, ?_, hallT, by omega⟩
    · show a'.world.halted = true; rw [← hwa]; exact hnr
    · show m'.world = a'.world; rw [← hwa]; exact hw'
    · have := hcla; push_cast; omega

/-- The driver's relation for a program with C calls, which is proof-only: `CRun`, or at the start
`CRel` at a potential of at most `0` with the potential taken as `0`, which the budget check
allows. -/
def CDrv (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (Nc : Sel.Cert)
    (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  CRun k c mb P A symTab lo N Ctx Nc s t q ∨ (q = 0 ∧ ∃ q₁ ≤ 0, CRel k c mb P A symTab lo N Ctx Nc s t q₁)

/-- A machine state related by `CRel` has the Lin state's world. -/
theorem cRel_world {s : Lin.State} {t : MX.State} {q : Int}
    (h : CRel k c mb P A symTab lo N Ctx Nc s t q) : t.1.world = s.world := by
  obtain ⟨-, -, cl, hRc⟩ := h
  rcases hRc with (⟨hM, -, -⟩ | ⟨-, hw, -⟩) | ⟨hinit, hI, -, -⟩
  · exact (Sel.pkg_run _ _ hM).2
  · exact hw
  · rw [hI.1.world]; exact (congrArg Lin.State.world hinit).symm

end Drive

/-- The laws of the driver for the selected code of a program with C calls hold, as
`CDriveLaws.Statement` states. The relation is `CDrv`, the measure the ticks ahead and the stack
condition `Sel.SpBound`. A step at a C call is `cCall_drive` and every other step is
`cOther_step`; the reached states take a Lin step by `cReach_progress_of`, the data region lies
where `symTab` puts its symbol, and the budget check certifies the potentials. -/
theorem cDriveLaws : CDriveLaws.Statement := by
  intro p fp k c P' mb A fns exts hm hl hs hk L hsel hb hC symTab Ctx D lo N m₀ hDs hstab hld habi hc
    hI htop oracle
  have hwf : P'.Wf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hmem : P'.mem = p.memBytes := L.mem
  have hB := hI.bound
  -- the data region is at `D`, inside the address space
  have hbase : (Millipede.X64.conv k c mb Compile.cPlat).base symTab = D := by
    obtain ⟨a, ha, -⟩ := hI.bss _ (by
      rw [Sel.select_bss (Millipede.X64.select_okP hsel)]; exact List.mem_cons_self)
    rw [Sel.Conv.base]; simp only [Millipede.X64.conv_absData, ite_true]
    rw [ha, hDs a ha]; rfl
  have hfit : D.toNat + p.memBytes < UInt64.size := by
    have := Millipede.X64.pkgP_fits (pl := Compile.cPlat) (mb := mb) hsel hI hl
    have e : (Millipede.X64.pkgP Compile.cPlat k c mb P' A symTab lo N).D = D := hbase
    rwa [e] at this
  have hDM : D.toNat + P'.mem ≤ 2 ^ 64 := by
    rw [hmem]; have : UInt64.size = 2 ^ 64 := rfl; omega
  have habi' : CAbi symTab Ctx D P'.mem fns := hmem ▸ habi
  -- the budget's certificate
  rw [budgetAt_eq] at hb
  obtain ⟨⟨v, hv, hev⟩, -⟩ := Sel.budgetOk_spec hb
  have hfuns := hb
  simp only [Sel.budgetOk, Bool.and_eq_true] at hfuns
  replace hfuns := hfuns.2
  generalize (Sel.potential (Millipede.X64.counts k c mb (RegAlloc.Live.of P') Compile.cPlat)
    Millipede.X64.costModel P').get = Nc at hv hfuns
  have hsp₀ : Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P' lo N m₀ := by
    show (Sel.wa lo N - m₀.regs.gpr .rsp).toNat ≤ _; rw [hI.sp]; simp
  refine ⟨CDrv k c mb P' A symTab lo N Ctx Nc, fun s => Sel.ticksAt P' s,
    Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P' lo N, 0, hfit, ⟨?_, ?_⟩, ?_, Int.le_refl _,
    hsp₀, ?_, ?_⟩
  · -- related states have the same events
    intro s t q hR
    rcases hR with h | ⟨-, _, -, h⟩
    · rw [cRel_world h.rel]
    · rw [cRel_world h]
  · -- one step
    intro s t q hinv hR
    obtain ⟨q₁, hq₁, hR₁⟩ : ∃ q₁ ≤ q, CRel k c mb P' A symTab lo N Ctx Nc s t q₁ := by
      rcases hR with h | ⟨rfl, q₁, h1, h2⟩
      · exact ⟨q, Int.le_refl _, h.rel⟩
      · exact ⟨q₁, h1, h2⟩
    have hprog := fun o => cReach_progress_of hm hl hs L hfit hinv o
    by_cases hcc : s.world.halted = false ∧ ∃ fn sym nr d args n, P'.funs[s.fn]? = some fn ∧
        fn.code[s.pc]? = some (.ext sym nr d args (some n))
    · obtain ⟨hh, fn, sym, nr, d, args, n, hf, hi⟩ := hcc
      obtain ⟨s', e, t', q', hst', hrun, hR', hacc, hall, hpos⟩ :=
        cCall_drive hk hsel hwf hB hstab hbase.symm hDM htop hfuns hC habi' hprog hR₁ hh hf hi
      exact ⟨s', e, t', q', hst', .step hinv hst', hrun, .inl hR', by omega, hall,
        fun h => absurd h (by omega)⟩
    · have hnc : s.world.halted = false → ∀ fn, P'.funs[s.fn]? = some fn → ∀ sym nr d args n,
          fn.code[s.pc]? ≠ some (.ext sym nr d args (some n)) :=
        fun hh fn hf sym nr d args n hi => hcc ⟨hh, fn, sym, nr, d, args, n, hf, hi⟩
      obtain ⟨s', hs'⟩ := hprog oracle
      obtain ⟨e, t', q', hrun, hR', hacc, hall, hμ⟩ :=
        cOther_step (costModel := Millipede.X64.costModel) hk hsel hwf hB hstab hfuns hR₁ hnc
          (by rw [hbase]; exact hs')
      have hstep : CStep x64Linux.costModel D P' fns oracle s s' :=
        .lin (fun hh fn hf sym nr d args n hi => absurd hi (hnc hh fn hf sym nr d args n)) hs'
      exact ⟨s', e, t', q', hstep, .step hinv hstep, hrun, .inl hR', by omega, hall, hμ⟩
  · -- the start, at a potential the budget check bounds by `0`
    refine .inr ⟨rfl, _, ?_, hc, hsp₀, 0, .inr ⟨rfl, ⟨hI, trivial, fun _ _ h => h.elim⟩,
      ⟨by simp [Lin.Prog.init, hv], trivial⟩, rfl⟩⟩
    have hpot : Sel.pot P' Nc { P'.init with clock := 0 } = v := by
      simp [Sel.pot, Lin.Prog.init, hv, Sel.stackPot]
    rw [hpot]; exact hev
  · -- the potential is `0` at a boundary
    intro s t q hR hbd
    rcases hR with h | ⟨rfl, -⟩
    · exact cRun_boundary hfuns h hbd
    · rfl
  · -- the stack condition bounds the stack by the program's bound
    intro m hm'
    have h := hm'
    unfold Sel.SpBound at h
    rw [Sel.Conv.need_main rfl P'] at h
    rw [hI.sp]
    exact h

/-- A program compiled with C calls runs as its source under the C-ABI conformance `CAbi`, as
`CCallSound.Statement` states: the driver's laws (`cDriveLaws`) give it through
`ccallSound_of_laws`. -/
theorem ccallSound : CCallSound.Statement := ccallSound_of_laws cDriveLaws

/-- The selected code of a program with C calls follows a run of `CStep` from an `Init` state, as
`CDrive.Statement` states: `drive` runs the machine under the driver's laws `cDriveLaws`. -/
theorem cDrive : CDrive.Statement := cDrive_of cDriveLaws

/-- The selected code of a program with C calls runs as its source does under some source
environment, as `CRun.Statement` states: the machine follows a run of `CStep` (`cDrive`) and every
such run collapses onto the source run (`cEnv`). -/
theorem cRun : CRun.Statement := cRun_of cDrive cEnv

end Millipede.Comp.X64
