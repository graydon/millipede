module

public import Millipede.Compile.LowerCtCheck
import Millipede.Compile.LowerCtBase
import Millipede.Compile.LowerCtAtoms
import Millipede.Compile.LowerCtExpr

/-!
# Constant-time lowering soundness for Core functions

Proves `lowerFn_ct_sound`: when a function satisfies Core's `CtPremises` and passes `ctLowerFnOk`,
lowering it with `lowerFn .w64` preserves constant-time leakage noninterference at the Flat level.

## Theorem map

* Public theorem bundles: `LowerCtFn`, `LowerCtFn.Ok`, `LowerCtCall`, `LowerCtCall.Ok`,
  `lowerFn_ct_sound`.
* Entry-frame and instantiation lemmas: `enterFrame_of_free`, `entry_leak_ok`, `ct_inst_congr`,
  `targetCells_eq_of_shapeAgree`, `entryCells_ref_val_eq`, `argsView_spans_length`,
  `fn_hidden_targets_eq`.
* Function prologue and epilogue: `entry_init_one`, `entry_preamble`, `entry_before`,
  `fn_body_normal_epilogue`, `lowerFn_body_stage`, `unpack_lowerFn`.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Lower Millipede.Lower.Sim
open Millipede.LabelCheck Millipede.LabelSound Millipede.Core.Noninterference Millipede.CtSound

/-! ## Public theorem bundles -/

/-- Function, lowering target, and ambient contexts for `lowerFn_ct_sound`. This is data. -/
public structure LowerCtFn where
  /-- first Flat leakage context -/
  lctx₁ : Flat.LeakCtx 64
  /-- second Flat leakage context -/
  lctx₂ : Flat.LeakCtx 64
  /-- oracle-indexed Core callee environment -/
  env : Oracle → Core.Env
  /-- Core callee leakage semantics -/
  fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace
  /-- first oracle -/
  o₁ : Oracle
  /-- second oracle -/
  o₂ : Oracle
  /-- source Core function -/
  fn : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- declared constant-time labels for `fn` -/
  own : FnLabels
  /-- stack data-block base address -/
  dataAddr : Nat
  /-- predicate identifying free addresses outside caller memory -/
  free : Nat → Bool
  /-- calling convention for `fn.sig` -/
  conv : Convention

/-- Static lowering, constant-time, and callee premises for `LowerCtFn`. This is proof-only
evidence. -/
public structure LowerCtFn.Ok (c : LowerCtFn) : Prop where
  /-- both Flat leakage contexts share the same callee label map -/
  hsl : c.lctx₁.labels = c.lctx₂.labels
  /-- both oracles agree on public observations -/
  hagree : OraclesAgree c.lctx₁.labels c.o₁ c.o₂
  /-- `lowerFn .w64` produces `c.flatFn` -/
  lowered : lowerFn .w64 c.fn = .ok c.flatFn
  /-- `c.conv` is the calling convention for `c.fn.sig` -/
  convOk : Convention.ofSig .w64 c.fn.sig = .ok c.conv
  /-- `c.fn` satisfies Core constant-time premises -/
  ctPrem : CtPremises c.lctx₁.labels c.env c.fnLeak c.fn c.own
  /-- `c.fn` passes the lowering constant-time check -/
  ctLow : ctLowerFnOk c.lctx₁.labels c.fn c.own = true
  /-- first run satisfies lowering simulation premises -/
  prem₁ : Lower.Premises .w64 ⟨.w64, c.env c.o₁, c.o₁⟩ c.lctx₁.ctx c.fn c.flatFn c.dataAddr c.free
  /-- second run satisfies lowering simulation premises -/
  prem₂ : Lower.Premises .w64 ⟨.w64, c.env c.o₂, c.o₂⟩ c.lctx₂.ctx c.fn c.flatFn c.dataAddr c.free
  /-- all Millipede callees in `c.fn.body` have equal, defined Flat leakage traces -/
  fcallees : FlatCalleesLeak c.lctx₁ c.lctx₂ c.fn.body

/-- Pair of calls and observed Flat leakage traces compared by `lowerFn_ct_sound`. This is data. -/
public structure LowerCtCall where
  /-- instantiation of label variables in `own` -/
  inst : Nat → Bool
  /-- Core arguments for the first call -/
  args₁ : List Val
  /-- Core arguments for the second call -/
  args₂ : List Val
  /-- initial world for the first call -/
  w₁ : World
  /-- initial world for the second call -/
  w₂ : World
  /-- Flat argument words for the first call -/
  words₁ : List Nat
  /-- Flat argument words for the second call -/
  words₂ : List Nat
  /-- initial Flat memory for the first call -/
  mem₁ : Memory
  /-- initial Flat memory for the second call -/
  mem₂ : Memory
  /-- Core call result for the first call -/
  r₁ : Core.CallResult
  /-- Core call result for the second call -/
  r₂ : Core.CallResult
  /-- Flat fuel for the first call -/
  fuel₁ : Nat
  /-- Flat fuel for the second call -/
  fuel₂ : Nat
  /-- observed Flat leakage trace for the first call -/
  tr₁ : Flat.LeakTrace
  /-- observed Flat leakage trace for the second call -/
  tr₂ : Flat.LeakTrace

/-- Relation and execution hypotheses on a pair of calls for `lowerFn_ct_sound`. This is
proof-only evidence. -/
public structure LowerCtCall.Ok (c : LowerCtFn) (call : LowerCtCall) : Prop where
  /-- public Core arguments agree under `c.own.at call.inst` -/
  pub : PublicAgree (c.own.at call.inst).params call.args₁ call.args₂
  /-- initial worlds have identical public traces -/
  trace : publicTrace c.lctx₁.labels call.w₁ = publicTrace c.lctx₁.labels call.w₂
  /-- slice shapes agree under `c.own.at call.inst` -/
  shape : ShapeAgree (c.own.at call.inst).slices call.args₁ call.args₂
  /-- first Core arguments satisfy `PassedFits` -/
  fit₁ : TypeSound.Each TypeSound.PassedFits c.fn.sig.params call.args₁
  /-- second Core arguments satisfy `PassedFits` -/
  fit₂ : TypeSound.Each TypeSound.PassedFits c.fn.sig.params call.args₂
  /-- first Flat argument words fit in 64 bits -/
  small₁ : ∀ w ∈ call.words₁, w < 2 ^ 64
  /-- second Flat argument words fit in 64 bits -/
  small₂ : ∀ w ∈ call.words₂, w < 2 ^ 64
  /-- first Flat memory and words represent `call.args₁` -/
  view₁ : (Lower.callView .w64 c.fn.sig c.conv call.args₁ call.words₁ call.mem₁).represents = true
  /-- second Flat memory and words represent `call.args₂` -/
  view₂ : (Lower.callView .w64 c.fn.sig c.conv call.args₂ call.words₂ call.mem₂).represents = true
  /-- both call views place reference arguments at identical spans -/
  sameSpans :
    (Lower.callView .w64 c.fn.sig c.conv call.args₁ call.words₁ call.mem₁).spans =
      (Lower.callView .w64 c.fn.sig c.conv call.args₂ call.words₂ call.mem₂).spans
  /-- addresses marked `c.free` are unused in `call.mem₁` -/
  freeOk₁ : ∀ a, c.free a = true → (call.mem₁.regions.any fun r => r.contains a) = false
  /-- addresses marked `c.free` are unused in `call.mem₂` -/
  freeOk₂ : ∀ a, c.free a = true → (call.mem₂.regions.any fun r => r.contains a) = false
  /-- first Core function evaluation succeeds -/
  m₁ : c.fn.meaning ⟨.w64, c.env c.o₁, c.o₁⟩ call.args₁ call.w₁ = some call.r₁
  /-- second Core function evaluation succeeds -/
  m₂ : c.fn.meaning ⟨.w64, c.env c.o₂, c.o₂⟩ call.args₂ call.w₂ = some call.r₂
  /-- first Flat leakage evaluation produces `call.tr₁` -/
  lk₁ :
    Flat.Fn.leak c.lctx₁ c.flatFn call.fuel₁ c.dataAddr call.w₁ (call.words₁.map (BitVec.ofNat 64))
        call.mem₁ =
      some call.tr₁
  /-- second Flat leakage evaluation produces `call.tr₂` -/
  lk₂ :
    Flat.Fn.leak c.lctx₂ c.flatFn call.fuel₂ c.dataAddr call.w₂ (call.words₂.map (BitVec.ofNat 64))
        call.mem₂ =
      some call.tr₂

/-! ## Side-indexed projections of `LowerCtFn` and `LowerCtCall` -/

/-- Flat leakage context on side `s`. -/
private abbrev LowerCtFn.lctx (c : LowerCtFn) : Side → Flat.LeakCtx 64 :=
  Side.pair c.lctx₁ c.lctx₂

/-- Oracle on side `s`. -/
private abbrev LowerCtFn.oracle (c : LowerCtFn) : Side → Oracle :=
  Side.pair c.o₁ c.o₂

/-- Core arguments on side `s`. -/
private abbrev LowerCtCall.args (call : LowerCtCall) : Side → List Val :=
  Side.pair call.args₁ call.args₂

/-- Initial world on side `s`. -/
private abbrev LowerCtCall.world (call : LowerCtCall) : Side → World :=
  Side.pair call.w₁ call.w₂

/-- Simulation entry constructed from `LowerCtFn` and `LowerCtCall` on side `s`. -/
private abbrev LowerCtFn.entry (c : LowerCtFn) (call : LowerCtCall) (s : Side) :
    Lower.Sim.Entry .w64 :=
  ⟨⟨.w64, c.env (c.oracle s), c.oracle s⟩, (c.lctx s).ctx, c.fn, c.flatFn, c.dataAddr, c.free,
    c.conv, call.args s, call.world s, Side.pair call.words₁ call.words₂ s,
    Side.pair call.mem₁ call.mem₂ s⟩

/-- `PairEnv` built from `c` and `call`. -/
private abbrev LowerCtFn.pairEnv (c : LowerCtFn) (call : LowerCtCall) : PairEnv :=
  ⟨⟨fun s => (c.entry call s).run, c.lctx⟩, c.env, c.oracle⟩

/-- Finite instantiation of `inst` restricted to the first `c.own.vars` variables. -/
private abbrev finInst (c : LowerCtFn) (inst : Nat → Bool) : Nat → Bool := fun v =>
  ((List.range c.own.vars).map inst).getD v false

/-- Function body typing context for `c.fn`. -/
private abbrev fnCheckCtx (c : LowerCtFn) : Check.Ctx :=
  ⟨.w64, c.fn.sig.params.reverse.map (⟨·, .param⟩), c.fn.sig.result, false, callSites c.fn.body⟩

/-! ## Entry-frame, instantiation, and entry-cell helpers -/

/-- When every byte in `[dataAddr, dataAddr + dataBytes)` is free in `mem`, `enterFrame` succeeds
and prepends the new frame region. -/
private theorem enterFrame_of_free (mem : Memory) (dataAddr dataBytes : Nat)
    (hfree :
      ∀ a,
        dataAddr ≤ a → a < dataAddr + dataBytes → (mem.regions.any fun r => r.contains a) = false) :
    enterFrame mem dataAddr dataBytes =
      some { mem with regions := frameRegion dataAddr dataBytes :: mem.regions } := by
  simp only [enterFrame]
  split
  · rfl
  rename_i h
  refine absurd ?_ h
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro r hr
  refine Classical.byContradiction fun hbad => ?_
  simp only [not_or, Nat.not_le] at hbad
  have hfa :=
    (List.any_eq_false.1
        (hfree (max dataAddr r.base) (Nat.le_max_left _ _) (Nat.max_lt.mpr ⟨by omega, hbad.2⟩)))
      r hr
  simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at hfa
  omega

/-- Statement-level leakage and `ExecOk` extracted from one valid entry call. -/
private theorem entry_leak_ok {e : Lower.Sim.Entry .w64} {lctx : Flat.LeakCtx 64} {fuel tr}
    (ok : e.Ok) (hpar : e.flatFn.params = e.conv.argWords)
    (hlk :
      Flat.Fn.leak lctx e.flatFn fuel e.dataAddr e.world (e.words.map (BitVec.ofNat 64)) e.mem =
        some tr) :
    Flat.Stmt.leak lctx fuel e.flatFn.body e.start = some tr ∧
      ExecOk lctx.ctx fuel e.flatFn.body e.start := by
  have hlen : (e.words.map (BitVec.ofNat 64)).length = e.flatFn.params :=
    (List.length_map _).trans (ok.parts.1.trans hpar.symm)
  have henter :=
    enterFrame_of_free e.mem e.dataAddr e.flatFn.dataBytes fun a lo hi =>
      ok.free a (ok.block a lo hi)
  have hst :
    (⟨Flat.Frame.entry (e.words.map (BitVec.ofNat 64)) e.dataAddr,
          ⟨e.mem.bytes, frameRegion e.dataAddr e.flatFn.dataBytes :: e.mem.regions⟩, e.world, 0⟩ :
        Flat.State 64) =
      e.start :=
    rfl
  simp only [Flat.Fn.leak, hlen, ne_eq, not_true_eq_false, ↓reduceIte, henter, hst] at hlk
  cases hex : Flat.exec lctx.ctx fuel e.flatFn.body (e.start : Flat.State 64) <;>
    cases hsl : Flat.Stmt.leak lctx fuel e.flatFn.body (e.start : Flat.State 64) <;>
    simp only [hex, hsl, reduceCtorEq] at hlk
  all_goals
    split at hlk
    · exact
        ⟨by simpa using hlk,
          ⟨fun h => (by cases hex.symm.trans h), fun h => (by cases hex.symm.trans h)⟩⟩
    · cases hlk

/-- Proof-only specialized constant-time check evidence at `finInst c inst`. -/
private structure InstChecked (c : LowerCtFn) (inst : Nat → Bool) : Prop where
  /-- finite instantiation agrees with `inst` on `c.own` -/
  atCongr : c.own.at inst = c.own.at (finInst c inst)
  /-- parameter label tree count matches `c.fn.sig.params.length` -/
  ptLen : c.own.paramTreesList.length = c.fn.sig.params.length
  /-- slice annotations fit `c.fn.sig.params` -/
  slicesOk : slicesFit c.own.slices c.fn.sig.params = true
  /-- specialized body passes `LabelCheck.ctCheck` -/
  bodyChk :
    ∃ out,
      ctCheck ⟨c.lctx₁.labels, c.own.resTree.at (finInst c inst)⟩
          (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at (finInst c inst))))
          false c.fn.body =
        .ok out
  /-- specialized body passes `ctLowerOk` -/
  bodyLow :
    ctLowerOk ⟨c.lctx₁.labels, c.own.resTree.at (finInst c inst)⟩
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at (finInst c inst))))
        false c.fn.body =
      true

/-- Constant-time premises and `ctLowerFnOk` instantiate at any label assignment `inst`. -/
private theorem ct_inst_congr (c : LowerCtFn) (hc : c.Ok) (inst : Nat → Bool) :
    InstChecked c inst := by
  have hctOk := hc.ctPrem.ctOk
  dsimp only [CtSound.ctFnOk] at hctOk
  split at hctOk
  · cases hctOk
  have forM_ok :
    ∀ {ε : Type} {xs : List (List Bool)} {fn : List Bool → Except ε Unit},
      xs.forM fn = .ok () → ∀ x ∈ xs, fn x = .ok () :=
    fun {ε} xs fn => by
    induction xs with
    | nil => simp
    | cons _ _ ih =>
      intro h x hx
      obtain ⟨_, hu, h⟩ := Borrow.NoAlias.bind_eq_ok h
      exact (List.mem_cons.mp hx).elim (fun heq => by rwa [heq]) (ih h _)
  have mem_inst : ∀ l : List Bool, l ∈ instantiations l.length := fun l => by
    induction l with
    | nil => simp [instantiations]
    | cons b _ ih => exact List.mem_flatMap.2 ⟨_, ih, by cases b <;> simp⟩
  have hmem : (List.range c.own.vars).map inst ∈ instantiations c.own.vars := by
    simpa using mem_inst ((List.range c.own.vars).map inst)
  have hctAt := forM_ok hctOk _ hmem
  dsimp only [ctFnAt] at hctAt
  repeat' split at hctAt <;> try exact (by cases hctAt)
  obtain ⟨out, ho, hctAt⟩ := Borrow.NoAlias.bind_eq_ok hctAt
  split at hctAt
  · cases hctAt
  exact
    ⟨FnLabels.at_congr (by simp_all) fun v hv => by simp [finInst, hv], by simp_all, by simp_all,
      ⟨out, ho⟩, List.all_eq_true.1 hc.ctLow _ hmem⟩

/-- Shape-agreeing passed arguments build identical reference target cells in `Lower.Sim`. -/
private theorem targetCells_eq_of_shapeAgree {tys vals₁ vals₂ spans}
    (hf₁ : TypeSound.Each TypeSound.PassedFits tys vals₁)
    (hf₂ : TypeSound.Each TypeSound.PassedFits tys vals₂)
    (hsa : ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂) :
    Lower.Sim.targetCells tys vals₁ spans = Lower.Sim.targetCells tys vals₂ spans := by
  induction tys generalizing vals₁ vals₂ spans with
  | nil =>
    cases vals₁ <;> cases vals₂
    · rfl
    · exact False.elim hf₂
    · exact False.elim hf₁
    · exact False.elim hf₁
  | cons ty tys ih =>
    rcases vals₁ with _ | ⟨v₁, vs₁⟩
    · exact False.elim hf₁
    rcases vals₂ with _ | ⟨v₂, vs₂⟩
    · exact False.elim hf₂
    have ht : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ := fun k e₁ e₂ hk =>
      hsa (k + 1) e₁ e₂ (by simpa using hk)
    cases ty with
    | ref _ _ => cases spans <;> simp [Lower.Sim.targetCells, ih hf₁.2 hf₂.2 ht]
    | slice _ _ =>
      cases spans with
      | nil => simp [Lower.Sim.targetCells, ih hf₁.2 hf₂.2 ht]
      | cons _ _ =>
        obtain ⟨e₁, rfl, -⟩ := hf₁.1
        obtain ⟨e₂, rfl, -⟩ := hf₂.1
        simp [Lower.Sim.targetCells, hsa 0 e₁ e₂ (by simp [Inline.isSlice]) rfl rfl,
          ih hf₁.2 hf₂.2 ht]
    | _ => exact ih hf₁.2 hf₂.2 ht

/-- Shape-agreeing passed arguments produce identical by-ref parameter cells in `Core.entryCells`. -/
private theorem entryCells_params_ref_eq {tys vals₁ vals₂ next en₁ en₂}
    (hsa : ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂)
    (h₁ : Core.entryCells tys vals₁ next = some en₁)
    (h₂ : Core.entryCells tys vals₂ next = some en₂) :
    en₁.params.length = tys.length ∧
      en₂.params.length = tys.length ∧
      ∀ i : Nat, (tys[i]?.map Ty.isByRef).getD false = true → en₁.params[i]? = en₂.params[i]? := by
  induction tys generalizing vals₁ vals₂ next en₁ en₂ with
  | nil =>
    cases vals₁ <;> cases vals₂ <;> simp [Core.entryCells] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, rfl, fun _ hi => by simp at hi⟩
  | cons ty tys ih =>
    rcases vals₁ with _ | ⟨v₁, vs₁⟩
    · simp [Core.entryCells] at h₁
    rcases vals₂ with _ | ⟨v₂, vs₂⟩
    · simp [Core.entryCells] at h₂
    have ht : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ := fun k e₁ e₂ hk =>
      hsa (k + 1) e₁ e₂ (by simpa using hk)
    cases ty with
    | slice _ _ =>
      cases v₁ <;> simp only [Core.entryCells, reduceCtorEq] at h₁
      cases v₂ <;> simp only [Core.entryCells, reduceCtorEq] at h₂
      obtain ⟨_, hl₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
      obtain ⟨_, hl₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
      obtain ⟨lp₁, lp₂, rec⟩ := ih ht hl₁ hl₂
      exact
        ⟨by simp [lp₁], by simp [lp₂], fun i hi =>
          match i with
          | 0 => by simp [hsa 0 _ _ (by simp [Inline.isSlice]) rfl rfl]
          | j + 1 => rec j (by simpa using hi)⟩
    | _ =>
      obtain ⟨_, hl₁, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₁)
      obtain ⟨_, hl₂, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₂)
      obtain ⟨lp₁, lp₂, rec⟩ := ih ht hl₁ hl₂
      exact
        ⟨by simp [lp₁], by simp [lp₂], fun i hi =>
          match i with
          | 0 => by simp [Ty.isByRef] at hi ⊢
          | j + 1 => rec j (by simpa using hi)⟩

/-- Entry states built from shape-agreeing arguments satisfy `RefAgree`. -/
private theorem entryCells_ref_val_eq {w₁ w₂ tys vals₁ vals₂ secret en₁ en₂}
    (hlen : secret.length = tys.length) (hsa : ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂)
    (hen₁ : Core.entryCells tys vals₁ 0 = some en₁)
    (hen₂ : Core.entryCells tys vals₂ 0 = some en₂) :
    RefAgree (LabelCheck.entryCells tys secret) ⟨en₁.params.reverse ++ en₁.targets.reverse, w₁, 0⟩
      ⟨en₂.params.reverse ++ en₂.targets.reverse, w₂, 0⟩ := by
  intro i c hc href
  obtain ⟨lp₁, lp₂, hpar⟩ := entryCells_params_ref_eq hsa hen₁ hen₂
  have hpc :
    ((tys.zip secret).map fun x => (⟨x.2, x.1.isByRef⟩ : LabelCheck.Cell)).length = tys.length := by
    simp [hlen]
  simp only [LabelCheck.entryCells] at hc
  by_cases hlt : i < tys.length
  · have hrev : tys.length - 1 - i < tys.length := by omega
    rw [List.getElem?_append_left (by simp [lp₁, hlt]),
      List.getElem?_append_left (by simp [lp₂, hlt]), List.getElem?_reverse (by omega),
      List.getElem?_reverse (by omega), lp₁, lp₂]
    rw [List.getElem?_append_left (by simp [hpc, hlt]),
      List.getElem?_reverse (by simpa [hpc] using hlt), hpc, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa [hlen] using hrev), List.getElem_zip] at hc
    cases hc
    exact hpar (tys.length - 1 - i) (by simpa [hrev] using href)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt fun h => hlt (by simpa [hpc] using h))] at hc
    obtain ⟨_, _, hcell⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hc))
    cases hcell
    simp at href

/-- Two valid `argsView`s for the same `ParamClass` and `Ty` lists have the same number of spans. -/
private theorem argsView_spans_length {width mem₁ mem₂ classes tys vals₁ vals₂ w₁ w₂}
    (rep₁ : (Lower.argsView width mem₁ classes tys vals₁ w₁).represents = true)
    (rep₂ : (Lower.argsView width mem₂ classes tys vals₂ w₂).represents = true) :
    (Lower.argsView width mem₁ classes tys vals₁ w₁).spans.length =
      (Lower.argsView width mem₂ classes tys vals₂ w₂).spans.length := by
  have pLen :
    ∀ {mem} {cls : ParamClass} {ty v w},
      (Lower.paramView width mem cls ty v w).represents = true →
        (Lower.paramView width mem cls ty v w).span.toList.length =
          if cls == .ref || cls == .slice then 1 else 0 :=
    fun {mem cls ty v w} hr => by
    cases cls with
    | none => rcases w with _ | _ <;> simp_all [Lower.paramView]
    | word
      _ =>
      rcases w with _ | ⟨_, _ | _⟩ <;> simp only [Lower.paramView] at hr ⊢ <;> try cases hr
      cases ty <;>
        first
        | rfl
        | (split at hr <;> simp_all)
    | wide =>
      rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp only [Lower.paramView] at hr ⊢ <;> try cases hr
      cases ty <;>
        first
        | rfl
        | (split at hr <;> simp_all)
    | ref =>
      rcases w with _ | ⟨_, _ | _⟩ <;> try cases ty
      all_goals simp only [Lower.paramView] at hr ⊢
      all_goals
        first
        | cases hr
        | rfl
        | (split at hr <;> simp_all)
    | slice =>
      rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try cases ty
      all_goals try cases v
      all_goals simp only [Lower.paramView] at hr ⊢
      all_goals
        first
        | cases hr
        | rfl
        | (split at hr <;> simp_all)
  induction classes generalizing tys vals₁ vals₂ w₁ w₂ with
  | nil =>
    cases tys <;> cases vals₁ <;> cases vals₂ <;> cases w₁ <;> cases w₂ <;>
      first
      | rfl
      | (simp [Lower.argsView] at rep₁)
      | (simp [Lower.argsView] at rep₂)
  | cons cls cs ih =>
    rcases tys with _ | ⟨_, _⟩
    · simp [Lower.argsView] at rep₁
    rcases vals₁ with _ | ⟨_, _⟩
    · simp [Lower.argsView] at rep₁
    rcases vals₂ with _ | ⟨_, _⟩
    · simp [Lower.argsView] at rep₂
    simp only [Lower.argsView, Bool.and_eq_true] at rep₁ rep₂
    simp only [Lower.argsView, List.length_append, (pLen rep₁.1).trans (pLen rep₂.1).symm]
    exact congrArg _ (ih rep₁.2 rep₂.2)

/-! ## Function prologue, body epilogue, and unpacking helpers -/

/-- Zero-initialization code emitted by `lowerFn` for a function's result destination. -/
private def entryInitCode : Dest → Flat.Stmt
  | .slot n => .mov n (.imm 0)
  | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
  | _ => .skip

/-- Deterministic post-state after executing `entryInitCode dest`. -/
private def entryInitState (dest : Dest) (fst : Flat.State 64) : Flat.State 64 :=
  match dest with
  | .slot n => { fst with frame := fst.frame.set n 0 }
  | .pair n => { fst with frame := (fst.frame.set n 0).set (n + 1) 0 }
  | _ => fst

/-- Single-side execution of `entryInitCode dest` modifies only fresh slots and preserves `DestOk`. -/
private theorem entry_init_one {run : Run .w64} {ctx : Flat.Ctx 64} {scope a₁ a₂ ty fstQ}
    (dest : Dest) (habove : ∀ n ∈ destSlots dest, a₁.nextSlot ≤ n)
    (hd : DestOk run scope a₂ fstQ ty dest) :
    OnlyFresh a₁ fstQ (entryInitState dest fstQ) ∧
      Reaches ctx (entryInitCode dest) fstQ (entryInitState dest fstQ) ∧
      DestOk run scope a₂ (entryInitState dest fstQ) ty dest := by
  cases dest with
  | slot n =>
    exact
      ⟨OnlyFresh.set (habove n (by simp [destSlots])) (0 : Word 64), ⟨1, rfl⟩,
        DestOk.reframe (d := ⟨run, scope, a₂, fstQ, ty, .slot n⟩) hd (by simp [destReads])⟩
  | pair n =>
    exact
      ⟨(OnlyFresh.set (habove n (by simp [destSlots])) (0 : Word 64)).trans
          (OnlyFresh.set (habove (n + 1) (by simp [destSlots])) 0),
        Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩,
        DestOk.reframe (d := ⟨run, scope, a₂, fstQ, ty, .pair n⟩) hd (by simp [destReads])⟩
  | _ => exact ⟨OnlyFresh.refl _ _, ⟨1, rfl⟩, hd⟩

/-- Unpacked pieces of `lowerFn .w64 f = .ok flatFn`. This is data. -/
private structure LowerFnPieces where
  /-- lowered parameter prologue -/
  params : Params
  /-- allocation state after parameter prologue -/
  a₁ : Alloc
  /-- allocation state after result temporary allocation -/
  a₂ : Alloc
  /-- allocation state after lowering the body -/
  a₃ : Alloc
  /-- final allocation state after emitting the return sequence -/
  a₄ : Alloc
  /-- result temporary setup code -/
  tempCode : Flat.Stmt
  /-- lowered body statement -/
  bodyCode : Flat.Stmt
  /-- lowered return epilogue statement -/
  ret : Flat.Stmt
  /-- result destination for the body -/
  dest : Dest
  /-- source read by `emitReturn` -/
  src : Src

/-- Lowering scope constructed by `lowerFn` from `p.params`. -/
private abbrev LowerFnPieces.scope (p : LowerFnPieces) (f : Core.Fn) (conv : Convention) :
    Lower.Scope :=
  ⟨.w64, p.params.vars.reverse, false, f.sig.result, conv.result, 0⟩

/-- Proof that `p : LowerFnPieces` is the exact decomposition of `lowerFn .w64 f = .ok flatFn`.
This is proof-only evidence. -/
private structure LowerFnPieces.Ok (f : Core.Fn) (flatFn : Flat.Fn) (conv : Convention)
    (p : LowerFnPieces) : Prop where
  /-- parameter prologue lowering equation -/
  paramsOk :
    lowerParams .w64 f.body f.sig.params conv.params
        (match conv.result with
        | .hidden _ => 1
        | _ => 0)
        f.sig.params.length { nextSlot := conv.argWords } =
      .ok (p.params, p.a₁)
  /-- result temporary lowering equation -/
  tempOk : tempFor .w64 f.sig.result p.a₁ = .ok ((p.tempCode, p.dest, p.src), p.a₂)
  /-- body lowering equation -/
  bodyOk : lowerExp (p.scope f conv) f.body p.dest p.a₂ = .ok (p.bodyCode, p.a₃)
  /-- return epilogue lowering equation -/
  retOk : emitReturn (p.scope f conv) p.src p.a₃ = .ok (p.ret, p.a₄)
  /-- Flat parameter count matches `conv.argWords` -/
  hparams : flatFn.params = conv.argWords
  /-- Flat data-block size matches rounded `p.a₄.dataMax` -/
  hbytes : flatFn.dataBytes = Layout.roundUp p.a₄.dataMax p.a₄.dataAlign
  /-- Flat work budget matches `p.a₄.work` -/
  hwork : flatFn.work = p.a₄.work
  /-- Flat body is the 5-stage sequence -/
  hbody : flatFn.body = seqs [p.params.entry, p.tempCode, entryInitCode p.dest, p.bodyCode, p.ret]

/-- A successful `lowerFn .w64 f = .ok flatFn` decomposes into `LowerFnPieces`. -/
private theorem unpack_lowerFn {f : Core.Fn} {flatFn : Flat.Fn} {conv : Convention}
    (convOk : Convention.ofSig .w64 f.sig = .ok conv) (lowered : lowerFn .w64 f = .ok flatFn) :
    ∃ p : LowerFnPieces, p.Ok f flatFn conv := by
  simp only [lowerFn, convOk, bind, Except.bind, pure, Except.pure] at lowered
  split at lowered
  · cases lowered
  rename_i _ _ runOk
  simp only [Except.ok.injEq, StateT.run] at lowered runOk
  obtain ⟨params, a₁, h1⟩ := mBind_ok runOk
  obtain ⟨rt, a₂, h2⟩ := mBind_ok h1.2
  rcases rt with ⟨tempCode, dest, src⟩
  obtain ⟨bodyCode, a₃, h3⟩ := mBind_ok h2.2
  obtain ⟨ret, a₄, h4⟩ := mBind_ok h3.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h4.2
  subst lowered
  exact
    ⟨⟨params, a₁, a₂, a₃, a₄, tempCode, bodyCode, ret, dest, src⟩, h1.1, h2.1, h3.1, h4.1, rfl, rfl,
      rfl, rfl⟩

/-- Any intermediate allocator state growing into `p.a₄` fits inside `c.flatFn.dataBytes`. -/
private theorem lowerFn_fitsAt {c : LowerCtFn} {p : LowerFnPieces} (pok : p.Ok c.fn c.flatFn c.conv)
    {a : Alloc} (g : Alloc.Grows a p.a₄) : a.dataMax ≤ c.flatFn.dataBytes := by
  have g₁ :=
    grows_lowerParams .w64 c.fn.body c.fn.sig.params c.conv.params _ c.fn.sig.params.length _ _ _
      pok.paramsOk
  have al :=
    (g₁.trans
        ((grows_tempFor' pok.tempOk).trans
          ((grows_lowerExp' pok.bodyOk).trans (grows_emitReturn' pok.retOk)))).align
  rw [pok.hbytes]
  exact
    Nat.le_trans g.size
      (Layout.roundUp_ge _ _ (Nat.lt_of_lt_of_le (by decide : 0 < 8) (by simpa using al)))

/-- Paired result of executing the 3-stage prologue across both runs. This is proof-only evidence
returned by `entry_preamble`. -/
private structure PreambleOut (c : LowerCtFn) (call : LowerCtCall) (p : LowerFnPieces)
    (en : Side → EntryCells) (fst₂ : Side → Flat.State 64) : Prop where
  /-- lowered parameter types match `c.fn.sig.params` -/
  pt : p.params.vars.map (·.ty) = c.fn.sig.params
  /-- all lowered parameters are read-only -/
  pw : ∀ v ∈ p.params.vars, v.writable = false
  /-- `p.src` matches the result temporary `p.dest` -/
  srcIs : TempSrc .w64 c.fn.sig.result p.dest p.src
  /-- post-prologue `Inv` at `p.a₂` on each side -/
  inv :
    ∀ s,
      Inv (c.entry call s).run (p.scope c.fn c.conv) p.a₂
        ⟨(en s).params.reverse ++ (en s).targets.reverse, call.world s, 0⟩ (fst₂ s)
  /-- `DestOk` for `p.dest` on each side -/
  dest : ∀ s, DestOk (c.entry call s).run (p.scope c.fn c.conv) p.a₂ (fst₂ s) c.fn.sig.result p.dest
  /-- `p.dest` satisfies `DestAgree` before running the body -/
  hdStart : DestAgree p.a₂ p.dest fst₂
  /-- `p.dest` does not alias any live cell slot -/
  hnc : DestNotCell (c.pairEnv call).toPairRuns (p.scope c.fn c.conv) p.dest
  /-- stripping the 3-stage prologue from non-failing runs preserves `ExecOk` on each side -/
  step :
    ∀ {fE : Side → Nat},
      (∀ s, ExecOk (c.lctx s).ctx (fE s) c.flatFn.body (c.entry call s).start) →
        ∀ s, ∃ f, ExecOk (c.lctx s).ctx f (seqs [p.bodyCode, p.ret]) (fst₂ s)
  /-- prepending the 3-stage prologue preserves `SameLeak` -/
  wrap :
    SameLeak c.lctx (seqs [p.bodyCode, p.ret]) fst₂ →
      SameLeak c.lctx c.flatFn.body fun s => (c.entry call s).start

/-- Stripping one normal-reaching statement from a non-failing sequence preserves `ExecOk`. -/
private theorem exec_seq_ok {ctx : Flat.Ctx 64} {s t : Flat.Stmt} {f : Nat} {a b : Flat.State 64}
    (ho : ExecOk ctx f (.seq s t) a) (hr : Reaches ctx s a b) : ∃ f', ExecOk ctx f' t b := by
  obtain ⟨f', he⟩ := exec_seq_not_stuck ho hr
  exact ⟨f', ⟨by simpa [he] using ho.notOutOfFuel, by simpa [he] using ho.notStuck⟩⟩

/-- The 3-stage function prologue preserves `SameLeak` and establishes `PreambleOut`. -/
private theorem entry_preamble {c call p} {en : Side → EntryCells} (pok : p.Ok c.fn c.flatFn c.conv)
    (hok : ∀ s, (c.entry call s).Ok)
    (hen : ∀ s, Core.entryCells c.fn.sig.params (call.args s) 0 = some (en s)) :
    ∃ fst₂, PreambleOut c call p en fst₂ := by
  have g₂ := grows_tempFor' pok.tempOk
  have g₃₄ := (grows_lowerExp' pok.bodyOk).trans (grows_emitReturn' pok.retOk)
  have hpi := fun s =>
    (hok s).paramsInv (spec := ⟨en s, p.params, p.a₁⟩)
      ⟨hen s, pok.paramsOk, lowerFn_fitsAt pok (g₂.trans g₃₄)⟩
  obtain ⟨fstP, hP⟩ := Side.choose fun s => (hpi s).2.2
  have hreachP :
    PairReaches (fun s => (c.lctx s).ctx) p.params.entry (fun s => (c.entry call s).start) fstP :=
    fun s => (hP s).1
  obtain ⟨sl_params, hagP⟩ :=
    (safe_lowerParams pok.paramsOk).reaches (lctx := c.lctx) (fst := fun s =>
      (c.entry call s).start) ⟨rfl, fun _ => False.elim⟩ hreachP
  obtain ⟨home, shapeT, srcIs⟩ := tempFor_shape ⟨p.tempCode, p.dest, p.src, p.a₂⟩ pok.tempOk
  obtain ⟨fstQ, hQ⟩ :=
    Side.choose fun s =>
      letHome (c :=
        ⟨(c.entry call s).run, p.scope c.fn c.conv, p.a₁,
          ⟨(en s).params.reverse ++ (en s).targets.reverse, call.world s, 0⟩, fstP s⟩)
        (hP s).2 ⟨⟨c.fn.sig.result, home, true⟩, p.tempCode, p.dest, p.a₂⟩ shapeT
        (lowerFn_fitsAt pok g₃₄)
  have hreachQ : PairReaches (fun s => (c.lctx s).ctx) p.tempCode fstP fstQ := fun s => (hQ s).1
  have sto := safe_tempFor (pub := fun _ => False) pok.tempOk
  obtain ⟨sl_temp, hagQ⟩ := sto.safe.reaches hagP hreachQ
  have hI := fun s => entry_init_one (ctx := (c.lctx s).ctx) p.dest sto.slotsGe (hQ s).2.2.dest
  have sfInit : SafeFlat (fun _ => False) (entryInitCode p.dest) (fun _ => False) := by
    cases p.dest with
    | slot _ => exact SafeFlatBr.mov.weaken_post fun _ => False.elim
    | pair _ =>
      exact
        SafeFlatBr.seq (SafeFlatBr.mov.weaken_post fun _ => False.elim)
          (SafeFlatBr.mov.weaken_post fun _ => False.elim)
    | _ => exact .skip
  have sl_init := (sfInit.reaches ⟨hagQ.1, fun _ => False.elim⟩ fun s => (hI s).2.1).1
  exact
    ⟨fun s => entryInitState p.dest (fstQ s), (hpi .left).1, (hpi .left).2.1, srcIs, fun s =>
      (((hQ s).2.1.trans (hI s).1).inv (hP s).2).realloc ((hP s).2.allocated.grow g₂), fun s =>
      (hI s).2.2,
      ⟨fun a o hd => by
        simpa only [entryInitState, hd] using
          And.intro (hagQ.2 a (by simp [hd])) (sto.memBound a o hd),
        fun g hd => ((hQ .left).2.2.dest.below g (by simp [destSlots, hd])).1⟩,
      fun a _ hd s cell hc hm =>
      Nat.ne_of_lt
        (Nat.lt_of_lt_of_le ((hP s).2.allocated.slots _ (List.mem_flatMap.2 ⟨cell, hc, hm⟩)).1
          (sto.slotsGe a (by simp [destSlots, hd])))
        rfl,
      fun hokE s => by
      have ho := hokE s
      rw [pok.hbody] at ho
      exact
        exec_seq_ok (exec_seq_ok (exec_seq_ok ho (hreachP s)).choose_spec (hreachQ s)).choose_spec
          (hI s).2.1,
      fun sl_end => by
      rw [pok.hbody]
      exact
        SameLeak.seq_normal ⟨hreachP, sl_params⟩
          (SameLeak.seq_normal ⟨hreachQ, sl_temp⟩
            (SameLeak.seq_normal ⟨fun s => (hI s).2.1, sl_init⟩ sl_end))⟩

/-- Shape-agreeing entry calls with identical `callView` spans have equal `hidden` and `targets`. -/
private theorem fn_hidden_targets_eq {c call inst'} (hcall : LowerCtCall.Ok c call)
    (hok : ∀ s, (c.entry call s).Ok) (hslices : slicesFit c.own.slices c.fn.sig.params = true)
    (hshape : ShapeAgree (c.own.at inst').slices call.args₁ call.args₂) :
    (c.entry call .left).run.hidden = (c.entry call .right).run.hidden ∧
      (c.entry call .left).run.targets = (c.entry call .right).run.targets := by
  obtain ⟨_, hargs₁, hrest₁⟩ := (hok .left).parts
  obtain ⟨_, hargs₂, hrest₂⟩ := (hok .right).parts
  obtain ⟨_, _, hsp₁⟩ := hrest₁
  obtain ⟨_, _, hsp₂⟩ := hrest₂
  have hlen :=
    argsView_spans_length (width := .w64) (mem₁ := call.mem₁) (mem₂ := call.mem₂) (classes :=
      c.conv.params) (tys := c.fn.sig.params) (vals₁ := call.args₁) (vals₂ := call.args₂) (w₁ :=
      Lower.paramWords c.conv call.words₁) (w₂ := Lower.paramWords c.conv call.words₂) hargs₁ hargs₂
  have hsp := hsp₁.symm.trans (hcall.sameSpans.trans hsp₂)
  have hargs : (c.entry call .left).args.spans = (c.entry call .right).args.spans :=
    List.append_inj_left hsp hlen
  have hhs := List.append_inj_right hsp hlen
  have hhid : (c.entry call .left).run.hidden = (c.entry call .right).run.hidden := by
    cases hr : c.conv.result with
    | none
    | words _ _ => simp [LowerCtFn.entry, Lower.Sim.Entry.run, Lower.Sim.Entry.hiddenCount, hr]
    | hidden
      bytes =>
      cases h1 : call.words₁ <;> cases h2 : call.words₂ <;>
        simp [LowerCtFn.entry, Lower.Sim.Entry.run, Lower.Sim.Entry.hiddenCount, Lower.hiddenSpan,
          hr, h1, h2] at hhs ⊢
      exact hhs
  exact
    ⟨hhid, by
      simp only [LowerCtFn.entry, Lower.Sim.Entry.run, hargs]
      congr 1
      exact
        targetCells_eq_of_shapeAgree hcall.fit₁ hcall.fit₂
          (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) hshape)⟩

/-- Function type-checking and borrow-checking yield body checks in `fnCheckCtx c`. -/
private theorem unpack_fn_checks (c : LowerCtFn) (hc : c.Ok) :
    (∃ tyB,
        Check.typeOf (fnCheckCtx c) c.fn.body = .ok tyB ∧ ∀ t, tyB = some t → t = c.fn.sig.result) ∧
      (∃ r, Borrow.borrowExp (fnCheckCtx c) [] [] c.fn.body = .ok r) := by
  have hchkFn : Check.fn .w64 (callSites c.fn.body) c.fn = .ok () := by
    simpa [hc.prem₁.sameWidth] using hc.prem₁.checked.1
  refine ⟨?_, ?_⟩
  · simp only [Check.fn, hc.convOk] at hchkFn
    split at hchkFn <;> try cases hchkFn
    · exact ⟨_, ‹_›, by simp⟩
    · split at hchkFn <;> try cases hchkFn
      exact
        ⟨_, ‹_›, fun _ h' => by
          cases h'
          exact beq_iff_eq.1 ‹_›⟩
  · have h := hc.ctPrem.borrowed
    unfold Borrow.fn at h
    dsimp only at h
    repeat' split at h
    all_goals
      first
      | exact ⟨_, (Borrow.borrowExp_inLoop ⟨false, []⟩ c.fn.body).symm.trans ‹_›⟩
      | simp only [bind, Except.bind, reduceCtorEq] at h

/-! ## Headline constant-time lowering soundness theorem -/

/-- Data and proof premises for `lowerFn_body_stage` and its epilogue helpers. This mixes data and
proof evidence. -/
private structure BodyStageIn (c : LowerCtFn) (call : LowerCtCall) where
  /-- unpacked pieces of `lowerFn` -/
  p : LowerFnPieces
  /-- Core entry cells on each side -/
  en : Side → EntryCells
  /-- Core body outcome on each side -/
  out : Side → Core.Outcome
  /-- post-prologue Flat state on each side -/
  fst₂ : Side → Flat.State 64
  /-- constant-time label check output on the body -/
  chkOut : LabelCheck.Out
  /-- Flat fuel for `[bodyCode, ret]` on each side -/
  fE : Side → Nat
  /-- `p` unpacks `c.flatFn` -/
  pok : p.Ok c.fn c.flatFn c.conv
  /-- specialized CT check at `finInst c call.inst` -/
  instOk : InstChecked c call.inst
  /-- body `ctCheck` succeeds with `chkOut` -/
  bodyChk :
    LabelCheck.ctCheck ⟨c.lctx₁.labels, c.own.resTree.at (finInst c call.inst)⟩
        (LabelCheck.entryCells c.fn.sig.params
          (c.own.paramTreesList.map (·.at (finInst c call.inst))))
        false c.fn.body =
      .ok chkOut
  /-- Core entry-cell construction succeeds on each side -/
  entryOk : ∀ s, Core.entryCells c.fn.sig.params (call.args s) 0 = some (en s)
  /-- Core body evaluation succeeds on each side -/
  evalOk :
    ∀ s,
      c.fn.body.eval ⟨.w64, c.env (c.oracle s), c.oracle s⟩
          ⟨(en s).params.reverse ++ (en s).targets.reverse, call.world s, 0⟩ =
        some (out s)
  /-- body output signal carries a return value on the first side -/
  hasResult : (out .left).signal.result.isSome
  /-- post-prologue evidence -/
  pre : PreambleOut c call p en fst₂
  /-- both entry runs have equal hidden return pointers -/
  hiddenEq : (c.entry call .left).run.hidden = (c.entry call .right).run.hidden
  /-- both entry runs have equal reference targets -/
  targetsEq : (c.entry call .left).run.targets = (c.entry call .right).run.targets
  /-- `[bodyCode, ret]` executes without failing on each side -/
  execOk : ∀ s, ExecOk (c.lctx s).ctx (fE s) (seqs [p.bodyCode, p.ret]) (fst₂ s)

/-- Entry Core state built from `q.en s` and `call.world s`. -/
private abbrev BodyStageIn.entrySt {c call} (q : BodyStageIn c call) (s : Side) : Core.State :=
  ⟨(q.en s).params.reverse ++ (q.en s).targets.reverse, call.world s, 0⟩

/-- Entry security cell stack specialized to `finInst c call.inst`. -/
private abbrev entryLabelCells (c : LowerCtFn) (call : LowerCtCall) : List LabelCheck.Cell :=
  LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at (finInst c call.inst)))

/-- Function body visits under `PassedFits` arguments are well-typed. -/
private theorem fn_body_visits_typed {c : LowerCtFn} {o args w en} (hc : c.Ok)
    (hfit : TypeSound.Each TypeSound.PassedFits c.fn.sig.params args)
    (hen : Core.entryCells c.fn.sig.params args 0 = some en) :
    ∀
      x ∈
        Borrow.NoAlias.visits ⟨.w64, c.env o, o⟩ c.fn.body
          ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩,
      TypeSound.Typed ⟨.w64, c.env o, o⟩ x := by
  simpa only [Borrow.NoAlias.fnVisits, hen] using
    TypeSound.fn_typed (ctx := ⟨.w64, c.env o, o⟩)
      ⟨hc.ctPrem.checked, hc.ctPrem.borrowed, fun s sg m => hc.ctPrem.fits s sg m o, fun s _ =>
        hc.ctPrem.envOk.refFree s o⟩
      hfit

/-- The function body satisfies `Before` on each side from `LowerCtFn.Ok` and post-prologue `Inv`. -/
private theorem entry_before {c call tyB} (hc : c.Ok) (hcall : call.Ok c) (q : BodyStageIn c call)
    (htyped : Check.typeOf (fnCheckCtx c) c.fn.body = .ok tyB) :
    ∀ s,
      Before (c.entry call s).run ⟨q.p.scope c.fn c.conv, q.p.dest, q.p.a₂, q.p.a₃, q.p.bodyCode⟩
        ⟨fnCheckCtx c, tyB, [], []⟩ c.fn.body (q.entrySt s) (q.fst₂ s) := by
  obtain ⟨htype, borrowed⟩ := unpack_fn_checks c hc
  obtain ⟨tyB', typed', tyIs'⟩ := htype
  rw [htyped, Except.ok.injEq] at typed'
  subst typed'
  intro s
  have prem :
    Lower.Premises .w64 (c.entry call s).core (c.entry call s).flat c.fn c.flatFn c.dataAddr
      c.free :=
    match s with
    | .left => hc.prem₁
    | .right => hc.prem₂
  have hview :
    (Lower.callView .w64 c.fn.sig c.conv (c.entry call s).vals (c.entry call s).words
          (c.entry call s).mem).represents =
      true :=
    match s with
    | .left => hcall.view₁
    | .right => hcall.view₂
  have hag : Agrees (q.p.scope c.fn c.conv) (fnCheckCtx c) :=
    ⟨rfl, by simp [List.map_reverse, Function.comp_def, q.pre.pt], rfl, rfl,
      (ofSig_parts hc.convOk).2, by
      simp only [List.map_map, Function.comp_def]
      rw [← q.pre.pt, List.map_reverse, List.map_reverse, List.map_map]
      exact congrArg List.reverse (List.map_congr_left fun v h => by simp [q.pre.pw v h])⟩
  have fnP :
    Borrow.NoAlias.Premises (c.entry call s).core (callSites c.fn.body) c.fn
      (c.entry call s).vals :=
    ⟨by simpa [prem.sameWidth] using prem.checked.1, by simpa [prem.sameWidth] using prem.checked.2,
      callView_refFree
        ⟨.w64, c.fn.sig, c.conv, (c.entry call s).vals, (c.entry call s).words,
          (c.entry call s).mem⟩
        hview,
      prem.calleesRefFree⟩
  refine
    ⟨q.pok.bodyOk, lowerFn_fitsAt q.pok (grows_emitReturn' q.pok.retOk), by
      show q.p.a₃.work ≤ c.flatFn.work
      rw [q.pok.hwork]
      exact (grows_emitReturn' q.pok.retOk).work, htyped, borrowed, hag,
      ⟨prem.callees, prem.externs, prem.syscalls, prem.sameOracle⟩, q.pre.inv s, fun visit mem' =>
      ?_, fun t ht => by
      rw [tyIs' t ht]
      exact q.pre.dest s⟩
  have fnMem :
    visit ∈
      Borrow.NoAlias.fnVisits (c.entry call s).core c.fn (c.entry call s).vals
        (c.entry call s).world := by
    unfold Borrow.NoAlias.fnVisits
    rw [q.entryOk s]
    cases s <;> exact mem'
  exact
    ⟨by
      simpa [prem.sameWidth] using
        Borrow.NoAlias.statement (c.entry call s).core _ c.fn (c.entry call s).vals
          (c.entry call s).world fnP visit fnMem,
      Borrow.NoAlias.valueNoEscape (c.entry call s).core _ c.fn (c.entry call s).vals
        (c.entry call s).world fnP visit fnMem⟩

/-- Normal-exit epilogue stage for `lowerFn_body_stage`. -/
private theorem fn_body_normal_epilogue {c call tyB} {fB : Side → Nat}
    {vs : Side → Val × Core.State} (q : BodyStageIn c call)
    (hfin :
      ∀ s,
        Finish (c.entry call s).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest (q.fst₂ s)
          ⟨.normal (vs s).1, (vs s).2⟩
          (Flat.exec (c.entry call s).run.flat (fB s) q.p.bodyCode (q.fst₂ s)))
    (hsl : SameLeak c.lctx q.p.bodyCode q.fst₂) :
    SameLeak c.lctx (seqs [q.p.bodyCode, q.p.ret]) q.fst₂ := by
  obtain ⟨fstB, hfn⟩ := Side.choose fun s => finish_normal_inv (hfin s)
  have rB : PairReaches (fun s => (c.lctx s).ctx) q.p.bodyCode q.fst₂ fstB := fun s =>
    ⟨fB s, (hfn s).eq⟩
  obtain ⟨fR, hfR⟩ := Side.choose fun s => exec_seq_ok (q.execOk s) (rB s)
  have g₁ :=
    grows_lowerParams .w64 c.fn.body c.fn.sig.params c.conv.params _ c.fn.sig.params.length _ _ _
      q.pok.paramsOk
  have g₃ := grows_lowerExp' q.pok.bodyOk
  have htsMem : ∀ a o, q.p.src = .mem a o → q.p.dest = .mem a o := fun a o hs => by
    rcases q.pre.srcIs with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, hd, h'⟩ <;>
      rw [h'] at hs <;>
      cases hs
    exact hd
  have hretSafe : SafeFlat (ctPub (q.p.scope c.fn c.conv) q.p.dest) q.p.ret (fun _ => False) :=
    safe_emitReturn
      ⟨rfl, fun k hk =>
        hk.elim
          (fun h => by
            cases hr : c.conv.result <;> simp [hr] at h
            subst h
            have harg : 0 < c.conv.argWords := by
              simp only [Convention.argWords, hr]
              omega
            exact Nat.lt_of_lt_of_le harg (g₁.trans ((grows_tempFor' q.pok.tempOk).trans g₃)).slots)
          (SlotSet.bounded_mono q.pre.hdStart.bounded g₃.slots k),
        fun _ hr => by
        dsimp only [LowerFnPieces.scope] at hr
        simp [ctPub, hr], fun _ _ hs => by simp [ctPub, htsMem _ _ hs]⟩
      q.pok.retOk
  have hda := (hfn .left).inv.dataAddr.trans (hfn .right).inv.dataAddr.symm
  have hag : FrameAgree (ctPub (q.p.scope c.fn c.conv) q.p.dest) fstB :=
    FrameAgree.or
      ⟨hda, fun _ hk => by
        cases hr : c.conv.result <;> simp [hr] at hk
        subst hk
        have hhs : 0 ∈ hiddenSlots (q.p.scope c.fn c.conv) := by simp [hiddenSlots, hr]
        rw [(hfn .left).inv.hidden 0 hhs, (hfn .right).inv.hidden 0 hhs, q.hiddenEq]⟩
      ⟨hda, fun k hk => by
        cases hd : q.p.dest <;> simp [hd] at hk
        subst hk
        have ha := q.pre.hdStart.1 k _ hd
        have hnc' := q.pre.hnc k _ hd
        rw [(hfn .left).keeps.slots k ha.2 (fun cell hc hm => absurd hm (hnc' .left cell hc))
            (by simp [hd, destWrites]),
          (hfn .right).keeps.slots k ha.2 (fun cell hc hm => absurd hm (hnc' .right cell hc))
            (by simp [hd, destWrites]),
          ha.1]⟩
  exact SameLeak.seq_normal ⟨rB, hsl⟩ (hretSafe.sound (lctx := c.lctx) (f := fR) hag hfR).1

/-- Body-plus-epilogue stage of `lowerFn_ct_sound`, from post-prologue states to `SameLeak`
on `[q.p.bodyCode, q.p.ret]`. -/
private theorem lowerFn_body_stage {c : LowerCtFn} {call : LowerCtCall} (hc : c.Ok)
    (hcall : call.Ok c) (q : BodyStageIn c call) :
    SameLeak c.lctx (seqs [q.p.bodyCode, q.p.ret]) q.fst₂ := by
  obtain ⟨htype, _⟩ := unpack_fn_checks c hc
  obtain ⟨tyB, typed, _⟩ := htype
  have hbefore := entry_before hc hcall q typed
  have hpub := hcall.pub
  have hshape := hcall.shape
  rw [q.instOk.atCongr] at hpub hshape
  have hsf := ShapeAgree.congr (LabelSound.slicesFit_iff q.instOk.slicesOk) hshape
  let gB : ExpCtx (c.pairEnv call) c.fn.body :=
    ⟨c.own.resTree.at (finInst c call.inst), entryLabelCells c call, q.chkOut,
      ⟨q.p.scope c.fn c.conv, q.p.dest, q.p.a₂, q.p.a₃, q.p.bodyCode⟩, ⟨fnCheckCtx c, tyB, [], []⟩,
      q.entrySt, q.fst₂, q.out⟩
  have hgB : gB.Ok :=
    ⟨⟨fun s => (hbefore s).inv, by
        simpa [gB, FnLabels.at, entryLabelCells, BodyStageIn.entrySt, LowerCtCall.world] using
          LabelSound.start_rel (s :=
            ⟨c.lctx₁.labels, c.fn.sig.params, (c.own.at (finInst c call.inst)).params, call.args₁,
              call.args₂, q.en .left, q.en .right, call.w₁, call.w₂⟩)
            ⟨by simp [FnLabels.at, q.instOk.ptLen], hpub, hsf,
              hcall.fit₁.mem fun _ _ h => h.refFree, hcall.fit₂.mem fun _ _ h => h.refFree,
              q.entryOk .left, q.entryOk .right, hcall.trace⟩,
        entryCells_ref_val_eq (by simp [q.instOk.ptLen]) hsf (q.entryOk .left) (q.entryOk .right),
        hc.hsl, fun s => by cases s <;> rfl,
        (hbefore .left).inv.dataAddr.trans (hbefore .right).inv.dataAddr.symm, q.hiddenEq,
        q.targetsEq, rfl⟩,
      ⟨fun s => by cases s <;> rfl, hc.ctPrem.envOk,
        LabelSound.externs_noninterfere .w64 c.lctx₁.labels, hc.hagree, hc.fcallees,
        fun sym sg m own' inst'' hown => hc.ctPrem.callees sym sg m own' hown inst''⟩,
      fun s =>
      ⟨hbefore s, by cases s <;> exact q.evalOk _,
        match s with
        | .left => fn_body_visits_typed hc hcall.fit₁ (q.entryOk .left)
        | .right => fn_body_visits_typed hc hcall.fit₂ (q.entryOk .right)⟩,
      q.bodyChk, q.instOk.bodyLow, q.pre.hdStart, q.pre.hnc⟩
  have ⟨_, sl_body⟩ := lowerExp_sameLeak c.fn.body gB hgB
  obtain ⟨fB, hfin⟩ := Side.choose fun s => (hgB.run s).finish
  have hsig_same := hgB.lock.agree (ctCheck_exit_false' q.bodyChk)
  have sigResult₁ := q.hasResult
  cases hs₁ : (q.out .left).signal with
  | normal v₁ =>
    cases hs₂ : (q.out .right).signal with
    | normal v₂ =>
      exact
        fn_body_normal_epilogue (vs :=
          Side.pair (v₁, (q.out .left).state) (v₂, (q.out .right).state)) q
          (fun s => by
            cases s <;> simpa only [gB, ExpCtx.spec, Side.pair, ← hs₁, ← hs₂] using hfin _)
          sl_body
    | _ => simp [gB, hs₁, hs₂, LabelSound.Agree] at hsig_same
  | brk
  | cont => simp [hs₁, Signal.result] at sigResult₁
  | ret v₁ =>
    cases hs₂ : (q.out .right).signal with
    | ret v₂ =>
      refine SameLeak.seq_stop (fun s => ⟨fB s, ?_⟩) sl_body
      have fin := hfin s
      dsimp only [gB, ExpCtx.spec] at fin
      cases h : Flat.exec (c.entry call s).run.flat (fB s) q.p.bodyCode (q.fst₂ s) with
      | ret vs m => exact .inr ⟨vs, m, by cases s <;> exact h⟩
      | _ => cases s <;> simp [h, hs₁, hs₂, Finish] at fin
    | _ => simp [gB, hs₁, hs₂, LabelSound.Agree] at hsig_same

/-- Lowering a constant-time checked function to Flat preserves leakage noninterference. The proof
specializes the label checks to `call.inst`, steps both entry frames through the parameter-copy and
result-home prologue via `entry_preamble`, runs `lowerFn_body_stage` on `[bodyCode, ret]`, and
extracts `call.tr₁ = call.tr₂` from the resulting `SameLeak` trace equality. -/
public theorem lowerFn_ct_sound (c : LowerCtFn) (call : LowerCtCall) (hc : c.Ok)
    (hcall : call.Ok c) : call.tr₁ = call.tr₂ := by
  have hinst := ct_inst_congr c hc call.inst
  obtain ⟨chkOut, hbody_chk⟩ := hinst.bodyChk
  obtain ⟨p, pok⟩ := unpack_lowerFn hc.convOk hc.lowered
  have unpackM :
    ∀ {ctx args w r},
      c.fn.meaning ctx args w = some r →
        ∃ en out,
          Core.entryCells c.fn.sig.params args 0 = some en ∧
            c.fn.body.eval ctx ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩ = some out ∧
            out.signal.result.isSome :=
    fun {ctx args w r} hm => by
    simp only [Fn.meaning] at hm
    cases h1 : Core.entryCells c.fn.sig.params args 0 with
    | none => simp [h1] at hm
    | some en =>
      simp only [h1] at hm
      cases h2 : c.fn.body.eval ctx ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩ with
      | none => simp [h2] at hm
      | some out =>
        simp only [h2] at hm
        cases h3 : out.signal.result with
        | none => simp [h3] at hm
        | some _ => exact ⟨en, out, rfl, h2, by simp [h3]⟩
  obtain ⟨en₁, out₁, hm₁⟩ := unpackM hcall.m₁
  obtain ⟨en₂, out₂, hm₂⟩ := unpackM hcall.m₂
  have hok : ∀ s, (c.entry call s).Ok :=
    Side.both
      ⟨hc.prem₁.sameWidth, hc.convOk, hcall.small₁, hcall.view₁, hcall.freeOk₁, hc.prem₁.placed.2.1,
        hc.prem₁.placed.2.2⟩
      ⟨hc.prem₂.sameWidth, hc.convOk, hcall.small₂, hcall.view₂, hcall.freeOk₂, hc.prem₂.placed.2.1,
        hc.prem₂.placed.2.2⟩
  have hshape := hcall.shape
  rw [hinst.atCongr] at hshape
  obtain ⟨hhidden, htargets⟩ := fn_hidden_targets_eq hcall hok hinst.slicesOk hshape
  obtain ⟨fst₂, pre⟩ :=
    entry_preamble (c := c) (call := call) (en := Side.pair en₁ en₂) pok hok (Side.both hm₁.1 hm₂.1)
  obtain ⟨lkStmt₁, hok₁⟩ :=
    entry_leak_ok (e := c.entry call .left) (hok .left) pok.hparams hcall.lk₁
  obtain ⟨lkStmt₂, hok₂⟩ :=
    entry_leak_ok (e := c.entry call .right) (hok .right) pok.hparams hcall.lk₂
  obtain ⟨fE, hbe⟩ :=
    Side.choose (pre.step (fE := Side.pair call.fuel₁ call.fuel₂) (Side.both hok₁ hok₂))
  let stage : BodyStageIn c call :=
    ⟨p, Side.pair en₁ en₂, Side.pair out₁ out₂, fst₂, chkOut, fE, pok, hinst, hbody_chk,
      Side.both hm₁.1 hm₂.1, Side.both hm₁.2.1 hm₂.2.1, hm₁.2.2, pre, hhidden, htargets, hbe⟩
  have htr :=
    (pre.wrap (lowerFn_body_stage hc hcall stage)).leak_eq (f := Side.pair call.fuel₁ call.fuel₂)
      (Side.both (Option.isSome_iff_exists.2 ⟨_, lkStmt₁⟩)
        (Option.isSome_iff_exists.2 ⟨_, lkStmt₂⟩))
  exact Option.some.inj ((lkStmt₁.symm.trans htr).trans lkStmt₂)

end Millipede.LowerCt
