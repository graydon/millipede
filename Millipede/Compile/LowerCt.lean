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
* Entry-frame and instantiation lemmas: `enterFrame_of_free`, `leakTrace_of_fnLeak`,
  `ct_inst_congr`, `targetCells_eq_of_shapeAgree`, `entryCells_ref_val_eq`,
  `argsView_spans_length`, `fn_hidden_targets_eq`.
* Function prologue and epilogue: `entry_init_dest`, `entry_preamble`, `entry_before`,
  `fn_body_ret_sameLeak`, `unpack_lowerFn`, `unpack_meaning`.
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

/-- First simulation entry constructed from `LowerCtFn` and `LowerCtCall`. -/
private abbrev LowerCtFn.entry₁ (c : LowerCtFn) (call : LowerCtCall) : Lower.Sim.Entry .w64 :=
  ⟨⟨.w64, c.env c.o₁, c.o₁⟩, c.lctx₁.ctx, c.fn, c.flatFn, c.dataAddr, c.free, c.conv, call.args₁,
    call.w₁, call.words₁, call.mem₁⟩

/-- Second simulation entry constructed from `LowerCtFn` and `LowerCtCall`. -/
private abbrev LowerCtFn.entry₂ (c : LowerCtFn) (call : LowerCtCall) : Lower.Sim.Entry .w64 :=
  ⟨⟨.w64, c.env c.o₂, c.o₂⟩, c.lctx₂.ctx, c.fn, c.flatFn, c.dataAddr, c.free, c.conv, call.args₂,
    call.w₂, call.words₂, call.mem₂⟩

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
  exfalso
  rename_i h
  apply h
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
  let st0 : Flat.State 64 :=
    ⟨Flat.Frame.entry (e.words.map (BitVec.ofNat 64)) e.dataAddr,
      { e.mem with regions := frameRegion e.dataAddr e.flatFn.dataBytes :: e.mem.regions }, e.world,
      0⟩
  suffices
    Flat.Stmt.leak lctx fuel e.flatFn.body st0 = some tr ∧ ExecOk lctx.ctx fuel e.flatFn.body st0
    from this
  simp only [Flat.Fn.leak, hlen, ne_eq, not_true_eq_false, ↓reduceIte, henter] at hlk
  cases hex : Flat.exec lctx.ctx fuel e.flatFn.body st0 <;>
    cases hst : Flat.Stmt.leak lctx fuel e.flatFn.body st0 <;>
    rw [hex, hst] at hlk <;>
    simp only [reduceCtorEq] at hlk
  all_goals exact ⟨by simp_all, ⟨by simp [hex], by simp [hex]⟩⟩

/-- Constant-time premises and `ctLowerFnOk` instantiate at any label assignment `inst`. -/
private theorem ct_inst_congr (c : LowerCtFn) (hc : c.Ok) (inst : Nat → Bool) :
    let inst' : Nat → Bool := fun v => ((List.range c.own.vars).map inst).getD v false
    c.own.at inst = c.own.at inst' ∧
      c.own.paramTreesList.length = c.fn.sig.params.length ∧
      slicesFit c.own.slices c.fn.sig.params = true ∧
      (∃ out,
        ctCheck ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
            (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false
            c.fn.body =
          .ok out) ∧
      ctLowerOk ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
          (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false
          c.fn.body =
        true := by
  have hctOk := hc.ctPrem.ctOk
  dsimp only [CtSound.ctFnOk] at hctOk
  split at hctOk
  · cases hctOk
  rename_i closed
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
    ⟨FnLabels.at_congr (by simpa using closed) fun v hv => by simp [hv], by simp_all, by simp_all,
      ⟨out, ho⟩, List.all_eq_true.1 hc.ctLow _ hmem⟩

/-- Shape-agreeing passed arguments build identical reference target cells in `Lower.Sim`. -/
private theorem targetCells_eq_of_shapeAgree {tys vals₁ vals₂ spans}
    (hfit :
      TypeSound.Each TypeSound.PassedFits tys vals₁ ∧ TypeSound.Each TypeSound.PassedFits tys vals₂)
    (hsa : ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂) :
    Lower.Sim.targetCells tys vals₁ spans = Lower.Sim.targetCells tys vals₂ spans := by
  obtain ⟨hf₁, hf₂⟩ := hfit
  induction tys generalizing vals₁ vals₂ spans with
  | nil =>
    cases vals₁ <;> cases vals₂ <;>
      first
      | rfl
      | cases hf₁
      | cases hf₂
  | cons ty tys ih =>
    cases vals₁ with
    | nil => cases hf₁
    | cons v₁ vs₁ =>
      cases vals₂ with
      | nil => cases hf₂
      | cons v₂
        vs₂ =>
        have ht : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ := fun k e₁ e₂ hk =>
          hsa (k + 1) e₁ e₂ (by simpa using hk)
        cases ty with
        | ref _ _ => cases spans <;> simp [Lower.Sim.targetCells, ih ht hf₁.2 hf₂.2]
        | slice _ _ =>
          cases spans with
          | nil => simp [Lower.Sim.targetCells, ih ht hf₁.2 hf₂.2]
          | cons _ sps =>
            obtain ⟨e₁, rfl, -⟩ := hf₁.1
            obtain ⟨e₂, rfl, -⟩ := hf₂.1
            simp [Lower.Sim.targetCells, hsa 0 e₁ e₂ (by simp [Inline.isSlice]) rfl rfl,
              ih ht hf₁.2 hf₂.2]
        | _ => exact ih ht hf₁.2 hf₂.2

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
    cases vals₁ with
    | nil => simp [Core.entryCells] at h₁
    | cons v₁ vs₁ =>
      cases vals₂ with
      | nil => simp [Core.entryCells] at h₂
      | cons v₂
        vs₂ =>
        have ht : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ := fun k e₁ e₂ hk =>
          hsa (k + 1) e₁ e₂ (by simpa using hk)
        cases ty with
        | slice _ _ =>
          cases v₁ <;> simp only [Core.entryCells, reduceCtorEq] at h₁
          cases v₂ <;> simp only [Core.entryCells, reduceCtorEq] at h₂
          obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
          obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
          obtain ⟨lp₁, lp₂, rec⟩ := ih ht hl₁ hl₂
          exact
            ⟨by simp [lp₁], by simp [lp₂], fun i hi => by
              cases i with
              | zero => simp [hsa 0 _ _ (by simp [Inline.isSlice]) rfl rfl]
              | succ j => exact rec j (by simpa using hi)⟩
        | _ =>
          obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₁)
          obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₂)
          obtain ⟨lp₁, lp₂, rec⟩ := ih ht hl₁ hl₂
          exact
            ⟨by simp [lp₁], by simp [lp₂], fun i hi => by
              cases i with
              | zero => simp [Ty.isByRef] at hi ⊢
              | succ j => exact rec j (by simpa using hi)⟩

/-- Entry states built from shape-agreeing arguments satisfy `RefAgree`. -/
private theorem entryCells_ref_val_eq {w₁ w₂ tys vals₁ vals₂ secret en₁ en₂}
    (hlen : secret.length = tys.length ∧ ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂)
    (hen : Core.entryCells tys vals₁ 0 = some en₁ ∧ Core.entryCells tys vals₂ 0 = some en₂) :
    RefAgree (LabelCheck.entryCells tys secret) ⟨en₁.params.reverse ++ en₁.targets.reverse, w₁, 0⟩
      ⟨en₂.params.reverse ++ en₂.targets.reverse, w₂, 0⟩ := by
  intro i c hc href
  obtain ⟨lp₁, lp₂, hpar⟩ := entryCells_params_ref_eq hlen.2 hen.1 hen.2
  have hpc :
    ((tys.zip secret).map fun x => (⟨x.2, x.1.isByRef⟩ : LabelCheck.Cell)).length = tys.length := by
    simp [hlen.1]
  simp only [LabelCheck.entryCells] at hc
  by_cases hlt : i < tys.length
  · have hrev : tys.length - 1 - i < tys.length := by omega
    rw [List.getElem?_append_left (by simp [lp₁, hlt]),
      List.getElem?_append_left (by simp [lp₂, hlt]), List.getElem?_reverse (by omega),
      List.getElem?_reverse (by omega), lp₁, lp₂]
    rw [List.getElem?_append_left (by simp [hpc, hlt]),
      List.getElem?_reverse (by simpa [hpc] using hlt), hpc, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa [hlen.1] using hrev), List.getElem_zip] at hc
    cases hc
    exact hpar (tys.length - 1 - i) (by simpa [hrev] using href)
  · exfalso
    rw [List.getElem?_append_right
        (by
          rw [List.length_reverse, hpc]
          omega)] at hc
    obtain ⟨_, _, hcell⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hc))
    cases hcell
    simp at href

/-- A valid `paramView` contributes `1` span for `.ref`/`.slice` and `0` otherwise. -/
private theorem paramView_span_length {width mem} {cls : ParamClass} {ty v w}
    (hr : (Lower.paramView width mem cls ty v w).represents = true) :
    (Lower.paramView width mem cls ty v w).span.toList.length =
      if cls == .ref || cls == .slice then 1 else 0 := by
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

/-- Two valid `argsView`s for the same `ParamClass` and `Ty` lists have the same number of spans. -/
private theorem argsView_spans_length {width mem₁ mem₂ classes tys vals₁ vals₂ w₁ w₂}
    (rep₁ : (Lower.argsView width mem₁ classes tys vals₁ w₁).represents = true)
    (rep₂ : (Lower.argsView width mem₂ classes tys vals₂ w₂).represents = true) :
    (Lower.argsView width mem₁ classes tys vals₁ w₁).spans.length =
      (Lower.argsView width mem₂ classes tys vals₂ w₂).spans.length := by
  induction classes generalizing tys vals₁ vals₂ w₁ w₂ with
  | nil =>
    cases tys <;> cases vals₁ <;> cases vals₂ <;> cases w₁ <;> cases w₂ <;>
      first
      | rfl
      | (simp [Lower.argsView] at rep₁)
      | (simp [Lower.argsView] at rep₂)
  | cons cls cs ih =>
    cases tys with
    | nil => simp [Lower.argsView] at rep₁
    | cons ty tys =>
      cases vals₁ with
      | nil => simp [Lower.argsView] at rep₁
      | cons v₁ vs₁ =>
        cases vals₂ with
        | nil => simp [Lower.argsView] at rep₂
        | cons v₂ vs₂ =>
          simp only [Lower.argsView, Bool.and_eq_true] at rep₁ rep₂
          simp only [Lower.argsView, List.length_append,
            (paramView_span_length rep₁.1).trans (paramView_span_length rep₂.1).symm]
          congr 1
          exact ih rep₁.2 rep₂.2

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

/-- Zero-initializing `dest` is `SafeFlat` with an empty public set. -/
private theorem safe_entryInitCode (dest : Dest) :
    SafeFlat (fun _ => False) (entryInitCode dest) (fun _ => False) := by
  cases dest with
  | slot _ => exact SafeFlatBr.mov.weaken_post fun _ => False.elim
  | pair _ =>
    exact
      SafeFlatBr.seq (SafeFlatBr.mov.weaken_post fun _ => False.elim)
        (SafeFlatBr.mov.weaken_post fun _ => False.elim)
  | _ => exact .skip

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
        hd.reframe (by simp [destReads])⟩
  | pair n =>
    exact
      ⟨(OnlyFresh.set (habove n (by simp [destSlots])) (0 : Word 64)).trans
          (OnlyFresh.set (habove (n + 1) (by simp [destSlots])) 0),
        Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩, hd.reframe (by simp [destReads])⟩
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

/-- A successful `f.meaning ctx args w = some r` decomposes into `entryCells`, body evaluation,
and a result signal. -/
private theorem unpack_meaning {ctx : Core.Ctx} {f : Core.Fn} {args : List Val} {w : World}
    {r : Core.CallResult} (hm : f.meaning ctx args w = some r) :
    ∃ en,
      Core.entryCells f.sig.params args 0 = some en ∧
        ∃ out,
          f.body.eval ctx ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩ = some out ∧
            (out.signal.result).isSome := by
  simp only [Fn.meaning] at hm
  cases h1 : Core.entryCells f.sig.params args 0 with
  | none => simp [h1] at hm
  | some en =>
    simp only [h1] at hm
    cases h2 : f.body.eval ctx ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩ with
    | none => simp [h2] at hm
    | some out =>
      simp only [h2] at hm
      cases h3 : out.signal.result with
      | none => simp [h3] at hm
      | some v => exact ⟨en, rfl, out, h2, by simp [h3]⟩

/-- Paired result of executing the 3-stage prologue across both runs. This is proof-only evidence
returned by `entry_preamble`. -/
private structure PreambleOut (e₁ e₂ : Lower.Sim.Entry .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (p : LowerFnPieces) (en₁ en₂ : EntryCells) (fst₂₁ fst₂₂ : Flat.State 64) : Prop where
  /-- lowered parameter types match `e₁.fn.sig.params` -/
  pt : p.params.vars.map (·.ty) = e₁.fn.sig.params
  /-- all lowered parameters are read-only -/
  pw : ∀ v ∈ p.params.vars, v.writable = false
  /-- `p.src` matches the result temporary `p.dest` -/
  srcIs : TempSrc .w64 e₁.fn.sig.result p.dest p.src
  /-- first run's post-prologue `Inv` at `p.a₂` -/
  inv₁ :
    Inv e₁.run (p.scope e₁.fn e₁.conv) p.a₂ ⟨en₁.params.reverse ++ en₁.targets.reverse, e₁.world, 0⟩
      fst₂₁
  /-- second run's post-prologue `Inv` at `p.a₂` -/
  inv₂ :
    Inv e₂.run (p.scope e₁.fn e₁.conv) p.a₂ ⟨en₂.params.reverse ++ en₂.targets.reverse, e₂.world, 0⟩
      fst₂₂
  /-- first run's `DestOk` for `p.dest` -/
  dest₁ : DestOk e₁.run (p.scope e₁.fn e₁.conv) p.a₂ fst₂₁ e₁.fn.sig.result p.dest
  /-- second run's `DestOk` for `p.dest` -/
  dest₂ : DestOk e₂.run (p.scope e₁.fn e₁.conv) p.a₂ fst₂₂ e₁.fn.sig.result p.dest
  /-- `p.dest` satisfies `DestAgree` before running the body -/
  hdStart : DestAgree p.a₂ p.dest fst₂₁ fst₂₂
  /-- `p.dest` does not alias any live cell slot -/
  hnc : DestNotCell ⟨e₁.run, e₂.run, lctx₁, lctx₂⟩ (p.scope e₁.fn e₁.conv) p.dest
  /-- stripping the 3-stage prologue from non-failing runs preserves `ExecOk` -/
  step :
    ∀ {fE₁ fE₂ : Nat},
      ExecOk lctx₁.ctx fE₁ e₁.flatFn.body e₁.start →
        ExecOk lctx₂.ctx fE₂ e₁.flatFn.body e₂.start →
        (∃ f₁, ExecOk lctx₁.ctx f₁ (seqs [p.bodyCode, p.ret]) fst₂₁) ∧
          (∃ f₂, ExecOk lctx₂.ctx f₂ (seqs [p.bodyCode, p.ret]) fst₂₂)
  /-- prepending the 3-stage prologue preserves `SameLeak` -/
  wrap :
    SameLeak lctx₁ lctx₂ (seqs [p.bodyCode, p.ret]) fst₂₁ fst₂₂ →
      SameLeak lctx₁ lctx₂ e₁.flatFn.body e₁.start e₂.start

/-- Stripping one normal-reaching statement from a non-failing sequence preserves `ExecOk`. -/
private theorem exec_seq_ok {ctx : Flat.Ctx 64} {s t : Flat.Stmt} {f : Nat} {a b : Flat.State 64}
    (ho : ExecOk ctx f (.seq s t) a) (hr : Reaches ctx s a b) : ∃ f', ExecOk ctx f' t b := by
  obtain ⟨f', he⟩ := exec_seq_not_stuck ho hr
  exact ⟨f', ⟨by simpa [he] using ho.notOutOfFuel, by simpa [he] using ho.notStuck⟩⟩

/-- The 3-stage function prologue preserves `SameLeak` and establishes `PreambleOut`. -/
private theorem entry_preamble {c : LowerCtFn} {call : LowerCtCall} {p : LowerFnPieces} {en₁ en₂}
    (pok : p.Ok c.fn c.flatFn c.conv)
    (hok :
      (c.entry₁ call).Ok ∧
        (c.entry₂ call).Ok ∧
        Core.entryCells c.fn.sig.params call.args₁ 0 = some en₁ ∧
        Core.entryCells c.fn.sig.params call.args₂ 0 = some en₂ ∧
        p.a₁.dataMax ≤ c.flatFn.dataBytes ∧ p.a₂.dataMax ≤ c.flatFn.dataBytes) :
    ∃ fst₂₁ fst₂₂,
      PreambleOut (c.entry₁ call) (c.entry₂ call) c.lctx₁ c.lctx₂ p en₁ en₂ fst₂₁ fst₂₂ := by
  have hpi₁ :=
    hok.1.paramsInv (spec := ⟨en₁, p.params, p.a₁⟩) ⟨hok.2.2.1, pok.paramsOk, hok.2.2.2.2.1⟩
  have hpi₂ :=
    hok.2.1.paramsInv (spec := ⟨en₂, p.params, p.a₁⟩) ⟨hok.2.2.2.1, pok.paramsOk, hok.2.2.2.2.1⟩
  obtain ⟨fstP₁, reachP₁, invP₁⟩ := hpi₁.2.2
  obtain ⟨fstP₂, reachP₂, invP₂⟩ := hpi₂.2.2
  obtain ⟨sl_params, hagP⟩ :=
    (safe_lowerParams pok.paramsOk).reaches (lctx₁ := c.lctx₁) (lctx₂ := c.lctx₂) (fst₁ :=
      (c.entry₁ call).start) (fst₂ := (c.entry₂ call).start) ⟨rfl, fun _ => False.elim⟩
      ⟨reachP₁, reachP₂⟩
  obtain ⟨home, shapeT, srcIs⟩ := tempFor_shape ⟨p.tempCode, p.dest, p.src, p.a₂⟩ pok.tempOk
  obtain ⟨fstQ₁, reachQ₁, hq₁⟩ :=
    letHome (c :=
      ⟨(c.entry₁ call).run, p.scope c.fn c.conv, p.a₁,
        ⟨en₁.params.reverse ++ en₁.targets.reverse, (c.entry₁ call).world, 0⟩, fstP₁⟩)
      invP₁ ⟨⟨c.fn.sig.result, home, true⟩, p.tempCode, p.dest, p.a₂⟩ shapeT hok.2.2.2.2.2
  obtain ⟨fstQ₂, reachQ₂, hq₂⟩ :=
    letHome (c :=
      ⟨(c.entry₂ call).run, p.scope c.fn c.conv, p.a₁,
        ⟨en₂.params.reverse ++ en₂.targets.reverse, (c.entry₂ call).world, 0⟩, fstP₂⟩)
      invP₂ ⟨⟨c.fn.sig.result, home, true⟩, p.tempCode, p.dest, p.a₂⟩ shapeT hok.2.2.2.2.2
  have sto := safe_tempFor (pub := fun _ => False) pok.tempOk
  obtain ⟨sl_temp, hagQ⟩ := sto.safe.reaches hagP ⟨reachQ₁, reachQ₂⟩
  obtain ⟨frI₁, rI₁, dOk₁⟩ := entry_init_one (ctx := c.lctx₁.ctx) p.dest sto.slotsGe hq₁.2.dest
  obtain ⟨frI₂, rI₂, dOk₂⟩ := entry_init_one (ctx := c.lctx₂.ctx) p.dest sto.slotsGe hq₂.2.dest
  have sl_init := ((safe_entryInitCode p.dest).reaches ⟨hagQ.1, fun _ => False.elim⟩ ⟨rI₁, rI₂⟩).1
  have g₂ := grows_tempFor' pok.tempOk
  have notCell :
    ∀ {rn : Run .w64} {st : Core.State} {fst : Flat.State 64} {a},
      Inv rn (p.scope c.fn c.conv) p.a₁ st fst →
        p.a₁.nextSlot ≤ a → ∀ cell ∈ cellsOf rn (p.scope c.fn c.conv), a ∉ cell.slots :=
    fun hi ha cell hc hm =>
    Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (hi.allocated.slots _ (List.mem_flatMap.2 ⟨cell, hc, hm⟩)).1 ha) rfl
  refine
    ⟨entryInitState p.dest fstQ₁, entryInitState p.dest fstQ₂, hpi₁.1, hpi₁.2.1, srcIs,
      ((hq₁.1.trans frI₁).inv invP₁).realloc (invP₁.allocated.grow g₂),
      ((hq₂.1.trans frI₂).inv invP₂).realloc (invP₂.allocated.grow g₂), dOk₁, dOk₂,
      ⟨fun a o hd => by
        simpa only [entryInitState, hd] using
          And.intro (hagQ.2 a (by simp [hd])) (sto.memBound a o hd),
        fun g hd => (hq₁.2.dest.below g (by simp [destSlots, hd])).1⟩,
      fun a _ hd =>
      ⟨notCell invP₁ (sto.slotsGe a (by simp [destSlots, hd])),
        notCell invP₂ (sto.slotsGe a (by simp [destSlots, hd]))⟩,
      fun hok₁ hok₂ => by
      rw [pok.hbody] at hok₁ hok₂
      exact
        ⟨(exec_seq_ok (exec_seq_ok (exec_seq_ok hok₁ reachP₁).choose_spec reachQ₁).choose_spec rI₁),
          (exec_seq_ok (exec_seq_ok (exec_seq_ok hok₂ reachP₂).choose_spec reachQ₂).choose_spec
            rI₂)⟩,
      fun sl_end => by
      rw [pok.hbody]
      exact
        SameLeak.seq_normal ⟨reachP₁, reachP₂, sl_params⟩
          (SameLeak.seq_normal ⟨reachQ₁, reachQ₂, sl_temp⟩
            (SameLeak.seq_normal ⟨rI₁, rI₂, sl_init⟩ sl_end))⟩

/-- The function body satisfies `Before` from `Lower.Premises` and the post-prologue `Inv`. -/
private theorem entry_before {e : Lower.Sim.Entry .w64} {p : LowerFnPieces} {tyB en fst₂}
    (pok : p.Ok e.fn e.flatFn e.conv)
    (hpre :
      Lower.Premises .w64 e.core e.flat e.fn e.flatFn e.dataAddr e.free ∧
        Convention.ofSig .w64 e.fn.sig = .ok e.conv ∧
        (Lower.callView .w64 e.fn.sig e.conv e.vals e.words e.mem).represents = true ∧
        Core.entryCells e.fn.sig.params e.vals 0 = some en ∧ p.a₃.dataMax ≤ e.run.dataBytes)
    (hchk :
      Check.typeOf
            ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
              callSites e.fn.body⟩
            e.fn.body =
          .ok tyB ∧
        (∀ t, tyB = some t → t = e.fn.sig.result) ∧
        (∃ r,
          Borrow.borrowExp
              ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
                callSites e.fn.body⟩
              [] [] e.fn.body =
            .ok r) ∧
        p.params.vars.map (·.ty) = e.fn.sig.params ∧
        (∀ v ∈ p.params.vars, v.writable = false) ∧
        Inv e.run (p.scope e.fn e.conv) p.a₂ ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩
          fst₂ ∧
        DestOk e.run (p.scope e.fn e.conv) p.a₂ fst₂ e.fn.sig.result p.dest) :
    Before e.run ⟨p.scope e.fn e.conv, p.dest, p.a₂, p.a₃, p.bodyCode⟩
      ⟨⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
          callSites e.fn.body⟩,
        tyB, [], []⟩
      e.fn.body ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩ fst₂ := by
  have prem := hpre.1
  have hag :
    Agrees (p.scope e.fn e.conv)
      ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
        callSites e.fn.body⟩ :=
    ⟨rfl, by simp [List.map_reverse, Function.comp_def, hchk.2.2.2.1], rfl, rfl,
      (ofSig_parts hpre.2.1).2, by
      simp only [List.map_map, Function.comp_def]
      rw [← hchk.2.2.2.1, List.map_reverse, List.map_reverse, List.map_map]
      congr 1
      exact List.map_congr_left fun v h => by simp [hchk.2.2.2.2.1 v h]⟩
  have fnP : Borrow.NoAlias.Premises e.core (callSites e.fn.body) e.fn e.vals :=
    ⟨by simpa [prem.sameWidth] using prem.checked.1, by simpa [prem.sameWidth] using prem.checked.2,
      callView_refFree ⟨.w64, e.fn.sig, e.conv, e.vals, e.words, e.mem⟩ hpre.2.2.1,
      prem.calleesRefFree⟩
  refine
    ⟨pok.bodyOk, hpre.2.2.2.2, by
      show p.a₃.work ≤ e.flatFn.work
      rw [pok.hwork]
      exact (grows_emitReturn' pok.retOk).work, hchk.1, hchk.2.2.1, hag,
      ⟨prem.callees, prem.externs, prem.syscalls, prem.sameOracle⟩, hchk.2.2.2.2.2.1,
      fun visit mem' => ?_, fun t ht => by
      rw [hchk.2.1 t ht]
      exact hchk.2.2.2.2.2.2⟩
  have fnMem : visit ∈ Borrow.NoAlias.fnVisits e.core e.fn e.vals e.world := by
    unfold Borrow.NoAlias.fnVisits
    rw [hpre.2.2.2.1]
    exact mem'
  exact
    ⟨by
      simpa [prem.sameWidth] using
        Borrow.NoAlias.statement e.core _ e.fn e.vals e.world fnP visit fnMem,
      Borrow.NoAlias.valueNoEscape e.core _ e.fn e.vals e.world fnP visit fnMem⟩

/-- Shape-agreeing entry calls with identical `callView` spans have equal `hidden` and `targets`. -/
private theorem fn_hidden_targets_eq {c : LowerCtFn} {call : LowerCtCall} {inst' : Nat → Bool}
    (hcall : call.Ok c)
    (h :
      (c.entry₁ call).Ok ∧
        (c.entry₂ call).Ok ∧
        slicesFit c.own.slices c.fn.sig.params = true ∧
        ShapeAgree (c.own.at inst').slices call.args₁ call.args₂) :
    (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden ∧
      (c.entry₁ call).run.targets = (c.entry₂ call).run.targets := by
  have hlen :=
    argsView_spans_length (width := .w64) (mem₁ := call.mem₁) (mem₂ := call.mem₂) (classes :=
      c.conv.params) (tys := c.fn.sig.params) (vals₁ := call.args₁) (vals₂ := call.args₂) (w₁ :=
      Lower.paramWords c.conv call.words₁) (w₂ := Lower.paramWords c.conv call.words₂) h.1.parts.2.1
      h.2.1.parts.2.1
  have hsp := h.1.parts.2.2.2.2.symm.trans (hcall.sameSpans.trans h.2.1.parts.2.2.2.2)
  have hargs : (c.entry₁ call).args.spans = (c.entry₂ call).args.spans :=
    List.append_inj_left hsp hlen
  have hhid : (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden := by
    have hhs := List.append_inj_right hsp hlen
    have hgo : ∀ rc, c.conv.result = rc → (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden :=
      fun rc hr => by
      cases rc with
      | none
      | words _ _ => simp [Lower.Sim.Entry.run, Lower.Sim.Entry.hiddenCount, hr]
      | hidden
        bytes =>
        cases h1 : call.words₁ <;> cases h2 : call.words₂ <;>
          simp [Lower.Sim.Entry.run, Lower.Sim.Entry.hiddenCount, Lower.hiddenSpan, hr, h1,
            h2] at hhs ⊢
        exact hhs
    exact hgo _ rfl
  exact
    ⟨hhid, by
      simp only [Lower.Sim.Entry.run, hargs]
      congr 1
      exact
        targetCells_eq_of_shapeAgree ⟨hcall.fit₁, hcall.fit₂⟩
          (ShapeAgree.congr (LabelSound.slicesFit_iff h.2.2.1) h.2.2.2)⟩

/-- Function type-checking and borrow-checking yield body checks in the function context. -/
private theorem unpack_fn_checks (c : LowerCtFn) (hc : c.Ok) :
    let ctx : Check.Ctx :=
      ⟨.w64, c.fn.sig.params.reverse.map (⟨·, .param⟩), c.fn.sig.result, false, callSites c.fn.body⟩
    (∃ tyB, Check.typeOf ctx c.fn.body = .ok tyB ∧ ∀ t, tyB = some t → t = c.fn.sig.result) ∧
      (∃ r, Borrow.borrowExp ctx [] [] c.fn.body = .ok r) := by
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
  /-- finite label variable instantiation -/
  inst' : Nat → Bool
  /-- unpacked pieces of `lowerFn` -/
  p : LowerFnPieces
  /-- first Core entry cells -/
  en₁ : EntryCells
  /-- second Core entry cells -/
  en₂ : EntryCells
  /-- first Core body outcome -/
  out₁ : Core.Outcome
  /-- second Core body outcome -/
  out₂ : Core.Outcome
  /-- first post-prologue Flat state -/
  fst₂₁ : Flat.State 64
  /-- second post-prologue Flat state -/
  fst₂₂ : Flat.State 64
  /-- constant-time label check output on the body -/
  chkOut : LabelCheck.Out
  /-- first Flat fuel for `[bodyCode, ret]` -/
  fE₁ : Nat
  /-- second Flat fuel for `[bodyCode, ret]` -/
  fE₂ : Nat
  /-- `p` unpacks `c.flatFn` -/
  pok : p.Ok c.fn c.flatFn c.conv
  /-- Core meaning decompositions for both runs -/
  mean :
    (Core.entryCells c.fn.sig.params call.args₁ 0 = some en₁ ∧
        c.fn.body.eval ⟨.w64, c.env c.o₁, c.o₁⟩
            ⟨en₁.params.reverse ++ en₁.targets.reverse, call.w₁, 0⟩ =
          some out₁ ∧
        out₁.signal.result.isSome) ∧
      Core.entryCells c.fn.sig.params call.args₂ 0 = some en₂ ∧
      c.fn.body.eval ⟨.w64, c.env c.o₂, c.o₂⟩
          ⟨en₂.params.reverse ++ en₂.targets.reverse, call.w₂, 0⟩ =
        some out₂ ∧
      out₂.signal.result.isSome
  /-- post-prologue evidence -/
  pre : PreambleOut (c.entry₁ call) (c.entry₂ call) c.lctx₁ c.lctx₂ p en₁ en₂ fst₂₁ fst₂₂
  /-- specialized label checks and argument agreement -/
  ct :
    c.own.paramTreesList.length = c.fn.sig.params.length ∧
      slicesFit c.own.slices c.fn.sig.params = true ∧
      PublicAgree (c.own.at inst').params call.args₁ call.args₂ ∧
      ShapeAgree (c.own.at inst').slices call.args₁ call.args₂ ∧
      LabelCheck.ctCheck ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
          (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false
          c.fn.body =
        .ok chkOut ∧
      ctLowerOk ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
          (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false
          c.fn.body =
        true
  /-- entry run agreement, body data fit, and non-failing `[bodyCode, ret]` executions -/
  runs :
    (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden ∧
      (c.entry₁ call).run.targets = (c.entry₂ call).run.targets ∧
      p.a₃.dataMax ≤ c.flatFn.dataBytes ∧
      ExecOk c.lctx₁.ctx fE₁ (seqs [p.bodyCode, p.ret]) fst₂₁ ∧
      ExecOk c.lctx₂.ctx fE₂ (seqs [p.bodyCode, p.ret]) fst₂₂

/-- Normal-exit epilogue stage for `fn_body_ret_sameLeak`. -/
private theorem fn_body_normal_epilogue {c call tyB fB₁ fB₂ v₁ v₂ st₁ st₂} (q : BodyStageIn c call)
    (hbody :
      Finish (c.entry₁ call).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest q.fst₂₁
          ⟨.normal v₁, st₁⟩ (Flat.exec (c.entry₁ call).run.flat fB₁ q.p.bodyCode q.fst₂₁) ∧
        Finish (c.entry₂ call).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest q.fst₂₂
          ⟨.normal v₂, st₂⟩ (Flat.exec (c.entry₂ call).run.flat fB₂ q.p.bodyCode q.fst₂₂) ∧
        SameLeak c.lctx₁ c.lctx₂ q.p.bodyCode q.fst₂₁ q.fst₂₂) :
    SameLeak c.lctx₁ c.lctx₂ (seqs [q.p.bodyCode, q.p.ret]) q.fst₂₁ q.fst₂₂ := by
  obtain ⟨fstB₁, fn₁⟩ := finish_normal_inv hbody.1
  obtain ⟨fstB₂, fn₂⟩ := finish_normal_inv hbody.2.1
  have rB₁ : Reaches c.lctx₁.ctx q.p.bodyCode q.fst₂₁ fstB₁ := ⟨fB₁, fn₁.eq⟩
  have rB₂ : Reaches c.lctx₂.ctx q.p.bodyCode q.fst₂₂ fstB₂ := ⟨fB₂, fn₂.eq⟩
  obtain ⟨_, hR₁⟩ := exec_seq_not_stuck q.runs.2.2.2.1 rB₁
  obtain ⟨_, hR₂⟩ := exec_seq_not_stuck q.runs.2.2.2.2 rB₂
  have g₁ :=
    grows_lowerParams .w64 c.fn.body c.fn.sig.params c.conv.params _ c.fn.sig.params.length _ _ _
      q.pok.paramsOk
  have g₃ := grows_lowerExp' q.pok.bodyOk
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
        simp [ctPub, hr], fun _ _ hs => by
        rcases q.pre.srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨_, hd, h⟩ <;>
          rw [h] at hs <;>
          cases hs
        simp [ctPub, hd]⟩
      q.pok.retOk
  have hag : FrameAgree (ctPub (q.p.scope c.fn c.conv) q.p.dest) fstB₁ fstB₂ :=
    FrameAgree.or
      ⟨fn₁.inv.dataAddr.trans fn₂.inv.dataAddr.symm, fun _ hk => by
        cases hr : c.conv.result <;> simp [hr] at hk
        subst hk
        have hhs : 0 ∈ hiddenSlots (q.p.scope c.fn c.conv) := by simp [hiddenSlots, hr]
        rw [fn₁.inv.hidden 0 hhs, fn₂.inv.hidden 0 hhs, q.runs.1]⟩
      ⟨fn₁.inv.dataAddr.trans fn₂.inv.dataAddr.symm, fun k hk => by
        cases hd : q.p.dest <;> simp [hd] at hk
        subst hk
        have ha := q.pre.hdStart.1 k _ hd
        have hnc' := q.pre.hnc k _ hd
        rw [fn₁.keeps.slots k ha.2 (fun cell hc hm => absurd hm (hnc'.1 cell hc))
            (by simp [hd, destWrites]),
          fn₂.keeps.slots k ha.2 (fun cell hc hm => absurd hm (hnc'.2 cell hc))
            (by simp [hd, destWrites]),
          ha.1]⟩
  exact
    SameLeak.seq_normal ⟨rB₁, rB₂, hbody.2.2⟩
      (hretSafe.sound hag hR₁ q.runs.2.2.2.1.notOutOfFuel q.runs.2.2.2.1.notStuck hR₂
          q.runs.2.2.2.2.notOutOfFuel q.runs.2.2.2.2.notStuck).1

/-- Body `SameLeak` composes with the `emitReturn` epilogue or early `ret` exit. -/
private theorem fn_body_ret_sameLeak {c call tyB fB₁ fB₂} (hc : c.Ok) (q : BodyStageIn c call)
    (hrel :
      LabelSound.Rel
          ⟨c.lctx₁.labels,
            LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at q.inst'))⟩
          ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩
          ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩ ∧
        (∀
          x ∈
            Borrow.NoAlias.visits ⟨.w64, c.env c.o₁, c.o₁⟩ c.fn.body
              ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩,
          TypeSound.Typed ⟨.w64, c.env c.o₁, c.o₁⟩ x) ∧
        (∀
          x ∈
            Borrow.NoAlias.visits ⟨.w64, c.env c.o₂, c.o₂⟩ c.fn.body
              ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩,
          TypeSound.Typed ⟨.w64, c.env c.o₂, c.o₂⟩ x))
    (hbody :
      Finish (c.entry₁ call).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest q.fst₂₁ q.out₁
          (Flat.exec (c.entry₁ call).run.flat fB₁ q.p.bodyCode q.fst₂₁) ∧
        Finish (c.entry₂ call).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest q.fst₂₂ q.out₂
          (Flat.exec (c.entry₂ call).run.flat fB₂ q.p.bodyCode q.fst₂₂) ∧
        SameLeak c.lctx₁ c.lctx₂ q.p.bodyCode q.fst₂₁ q.fst₂₂) :
    SameLeak c.lctx₁ c.lctx₂ (seqs [q.p.bodyCode, q.p.ret]) q.fst₂₁ q.fst₂₂ := by
  have hlock :=
    LabelSound.lock (s :=
      ⟨⟨⟨c.lctx₁.labels, c.own.resTree.at q.inst'⟩, c.env, .w64, c.o₁, c.o₂⟩, c.fn.body,
        LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at q.inst')), q.chkOut,
        ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩,
        ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩, q.out₁, q.out₂⟩)
      (ctCheck_implies_check' q.ct.2.2.2.2.1) hrel.1
      ⟨hc.ctPrem.envOk, LabelSound.externs_noninterfere .w64 c.lctx₁.labels, hc.hagree, hrel.2.1,
        hrel.2.2, fun sym sg m own' inst'' hown => hc.ctPrem.callees sym sg m own' hown inst'',
        q.mean.1.2.1, q.mean.2.2.1⟩
  have hsig_same := hlock.agree (ctCheck_exit_false' q.ct.2.2.2.2.1)
  have sigResult₁ := q.mean.1.2.2
  cases ho₁ : q.out₁ with
  | mk sig₁ st₁' =>
    cases ho₂ : q.out₂ with
    | mk sig₂ st₂' =>
      rw [ho₁, ho₂] at hsig_same
      rw [ho₁] at sigResult₁
      have fin₁ := hbody.1
      have fin₂ := hbody.2.1
      rw [ho₁] at fin₁
      rw [ho₂] at fin₂
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal v₂ => exact fn_body_normal_epilogue q ⟨fin₁, fin₂, hbody.2.2⟩
        | _ => simp [LabelSound.Agree] at hsig_same
      | brk
      | cont => simp [Signal.result] at sigResult₁
      | ret v₁ =>
        cases sig₂ with
        | ret
          v₂ =>
          have hret :
            ∀ {run : Run .w64} {f fst v st'},
              Finish run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest fst ⟨.ret v, st'⟩
                  (Flat.exec run.flat f q.p.bodyCode fst) →
                ∃ vs m, Flat.exec run.flat f q.p.bodyCode fst = .ret vs m :=
            fun {run f fst _ _} fin => by
            cases h : Flat.exec run.flat f q.p.bodyCode fst with
            | ret vs m => exact ⟨vs, m, rfl⟩
            | _ =>
              rw [h] at fin
              simp [Finish] at fin
          obtain ⟨_, _, hx₁⟩ := hret fin₁
          obtain ⟨_, _, hx₂⟩ := hret fin₂
          exact SameLeak.seq_stop ⟨⟨fB₁, .inr ⟨_, _, hx₁⟩⟩, ⟨fB₂, .inr ⟨_, _, hx₂⟩⟩⟩ hbody.2.2
        | _ => simp [LabelSound.Agree] at hsig_same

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

/-- Body-plus-epilogue stage of `lowerFn_ct_sound`, from post-prologue states to `SameLeak`
on `[q.p.bodyCode, q.p.ret]`. -/
private theorem lowerFn_body_stage {c : LowerCtFn} {call : LowerCtCall} (hc : c.Ok)
    (hcall : call.Ok c) (q : BodyStageIn c call) :
    SameLeak c.lctx₁ c.lctx₂ (seqs [q.p.bodyCode, q.p.ret]) q.fst₂₁ q.fst₂₂ := by
  let e₁ := c.entry₁ call
  let e₂ := c.entry₂ call
  obtain ⟨htyp, borrowOk⟩ := unpack_fn_checks c hc
  obtain ⟨tyB, typed, tyIs⟩ := htyp
  let low : Lowered := ⟨q.p.scope c.fn c.conv, q.p.dest, q.p.a₂, q.p.a₃, q.p.bodyCode⟩
  let chk : Checked :=
    ⟨⟨.w64, c.fn.sig.params.reverse.map (⟨·, .param⟩), c.fn.sig.result, false, callSites c.fn.body⟩,
      tyB, [], []⟩
  have before₁ :=
    entry_before (e := e₁) q.pok ⟨hc.prem₁, hc.convOk, hcall.view₁, q.mean.1.1, q.runs.2.2.1⟩
      ⟨typed, tyIs, borrowOk, q.pre.pt, q.pre.pw, q.pre.inv₁, q.pre.dest₁⟩
  have before₂ :=
    entry_before (e := e₂) q.pok ⟨hc.prem₂, hc.convOk, hcall.view₂, q.mean.2.1, q.runs.2.2.1⟩
      ⟨typed, tyIs, borrowOk, q.pre.pt, q.pre.pw, q.pre.inv₂, q.pre.dest₂⟩
  let cells := LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at q.inst'))
  have srel :
    LabelSound.Rel ⟨c.lctx₁.labels, cells⟩
      ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩
      ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩ := by
    simpa [FnLabels.at, cells] using
      LabelSound.start_rel (s :=
        ⟨c.lctx₁.labels, c.fn.sig.params, (c.own.at q.inst').params, call.args₁, call.args₂, q.en₁,
          q.en₂, call.w₁, call.w₂⟩)
        ⟨by simp [FnLabels.at, q.ct.1], q.ct.2.2.1,
          ShapeAgree.congr (LabelSound.slicesFit_iff q.ct.2.1) q.ct.2.2.2.1,
          hcall.fit₁.mem fun _ _ h => h.refFree, hcall.fit₂.mem fun _ _ h => h.refFree, q.mean.1.1,
          q.mean.2.1, hcall.trace⟩
  have htyp₁ := fn_body_visits_typed (c := c) (o := c.o₁) (w := call.w₁) hc hcall.fit₁ q.mean.1.1
  have htyp₂ := fn_body_visits_typed (c := c) (o := c.o₂) (w := call.w₂) hc hcall.fit₂ q.mean.2.1
  let pe : PairEnv := ⟨⟨e₁.run, e₂.run, c.lctx₁, c.lctx₂⟩, c.env, c.o₁, c.o₂⟩
  have ⟨_, sl_body⟩ :=
    lowerExp_sameLeak (pe := pe) c.fn.body
      ⟨c.own.resTree.at q.inst', cells, q.chkOut, low, chk,
        ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩,
        ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩, q.fst₂₁, q.fst₂₂, q.out₁,
        q.out₂⟩
      ⟨⟨before₁.inv, before₂.inv, srel,
          entryCells_ref_val_eq
            ⟨by simp [q.ct.1], ShapeAgree.congr (LabelSound.slicesFit_iff q.ct.2.1) q.ct.2.2.2.1⟩
            ⟨q.mean.1.1, q.mean.2.1⟩,
          hc.hsl, rfl, rfl, before₁.inv.dataAddr.trans before₂.inv.dataAddr.symm, q.runs.1,
          q.runs.2.1, rfl⟩,
        ⟨rfl, rfl, hc.ctPrem.envOk, LabelSound.externs_noninterfere .w64 c.lctx₁.labels, hc.hagree,
          hc.fcallees, fun sym sg m own' inst'' hown =>
          hc.ctPrem.callees sym sg m own' hown inst''⟩,
        ⟨before₁, q.mean.1.2.1, htyp₁⟩, ⟨before₂, q.mean.2.2.1, htyp₂⟩, q.ct.2.2.2.2.1,
        q.ct.2.2.2.2.2, q.pre.hdStart, q.pre.hnc⟩
  obtain ⟨fB₁, fin₁⟩ :=
    Lower.Sim.expSim .w64 c.fn.body e₁.run low chk _ q.fst₂₁ q.out₁ before₁ q.mean.1.2.1
  obtain ⟨fB₂, fin₂⟩ :=
    Lower.Sim.expSim .w64 c.fn.body e₂.run low chk _ q.fst₂₂ q.out₂ before₂ q.mean.2.2.1
  exact fn_body_ret_sameLeak hc q ⟨srel, htyp₁, htyp₂⟩ ⟨fin₁, fin₂, sl_body⟩

/-- Intermediate allocator states in `LowerFnPieces` fit inside `c.flatFn.dataBytes`. -/
private theorem lowerFn_stage_fits {c : LowerCtFn} {p : LowerFnPieces}
    (pok : p.Ok c.fn c.flatFn c.conv) :
    p.a₁.dataMax ≤ c.flatFn.dataBytes ∧
      p.a₂.dataMax ≤ c.flatFn.dataBytes ∧ p.a₃.dataMax ≤ c.flatFn.dataBytes := by
  have g₁ :=
    grows_lowerParams .w64 c.fn.body c.fn.sig.params c.conv.params _ c.fn.sig.params.length _ _ _
      pok.paramsOk
  have g₂ := grows_tempFor' pok.tempOk
  have g₃ := grows_lowerExp' pok.bodyOk
  have g₄ := grows_emitReturn' pok.retOk
  have fitsAt : ∀ a, Alloc.Grows a p.a₄ → a.dataMax ≤ c.flatFn.dataBytes := fun a g => by
    have al := (g₁.trans (g₂.trans (g₃.trans g₄))).align
    rw [pok.hbytes]
    exact
      Nat.le_trans g.size
        (Layout.roundUp_ge _ _ (Nat.lt_of_lt_of_le (by decide : 0 < 8) (by simpa using al)))
  exact ⟨fitsAt _ (g₂.trans (g₃.trans g₄)), fitsAt _ (g₃.trans g₄), fitsAt _ g₄⟩

/-- Lowering a constant-time checked function to Flat preserves leakage noninterference. The proof
specializes the label checks to `call.inst`, steps both entry frames through the parameter-copy and
result-home prologue via `entry_preamble`, runs `lowerFn_body_stage` on `[bodyCode, ret]`, and
extracts `call.tr₁ = call.tr₂` from the resulting `SameLeak` trace equality. -/
public theorem lowerFn_ct_sound (c : LowerCtFn) (call : LowerCtCall) (hc : c.Ok)
    (hcall : call.Ok c) : call.tr₁ = call.tr₂ := by
  have hinst := ct_inst_congr c hc call.inst
  have hpub := hcall.pub
  have hshape := hcall.shape
  rw [hinst.1] at hpub hshape
  obtain ⟨chkOut, hbody_chk⟩ := hinst.2.2.2.1
  have hlow_at := hinst.2.2.2.2
  generalize (fun v => ((List.range c.own.vars).map call.inst).getD v false) =
    inst' at hpub hshape hbody_chk hlow_at
  obtain ⟨p, pok⟩ := unpack_lowerFn hc.convOk hc.lowered
  rcases unpack_meaning hcall.m₁ with ⟨en₁, hen₁, out₁, hm₁⟩
  rcases unpack_meaning hcall.m₂ with ⟨en₂, hen₂, out₂, hm₂⟩
  have ok₁ : (c.entry₁ call).Ok :=
    ⟨hc.prem₁.sameWidth, hc.convOk, hcall.small₁, hcall.view₁, hcall.freeOk₁, hc.prem₁.placed.2.1,
      hc.prem₁.placed.2.2⟩
  have ok₂ : (c.entry₂ call).Ok :=
    ⟨hc.prem₂.sameWidth, hc.convOk, hcall.small₂, hcall.view₂, hcall.freeOk₂, hc.prem₂.placed.2.1,
      hc.prem₂.placed.2.2⟩
  obtain ⟨fits₁, fits₂, fits₃⟩ := lowerFn_stage_fits pok
  obtain ⟨hhidden, htargets⟩ := fn_hidden_targets_eq hcall ⟨ok₁, ok₂, hinst.2.2.1, hshape⟩
  obtain ⟨fst₂₁, fst₂₂, pre⟩ :=
    entry_preamble (c := c) (call := call) pok ⟨ok₁, ok₂, hen₁, hen₂, fits₁, fits₂⟩
  obtain ⟨lkStmt₁, hok₁⟩ := entry_leak_ok (e := c.entry₁ call) ok₁ pok.hparams hcall.lk₁
  obtain ⟨lkStmt₂, hok₂⟩ := entry_leak_ok (e := c.entry₂ call) ok₂ pok.hparams hcall.lk₂
  have hbe := pre.step hok₁ hok₂
  obtain ⟨fE₁, hbe₁⟩ := hbe.1
  obtain ⟨fE₂, hbe₂⟩ := hbe.2
  let stage : BodyStageIn c call :=
    ⟨inst', p, en₁, en₂, out₁, out₂, fst₂₁, fst₂₂, chkOut, fE₁, fE₂, pok,
      ⟨⟨hen₁, hm₁⟩, ⟨hen₂, hm₂⟩⟩, pre, ⟨hinst.2.1, hinst.2.2.1, hpub, hshape, hbody_chk, hlow_at⟩,
      ⟨hhidden, htargets, fits₃, hbe₁, hbe₂⟩⟩
  have htr :=
    (pre.wrap (lowerFn_body_stage hc hcall stage)).leak_eq (f₁ := call.fuel₁) (f₂ := call.fuel₂)
      (Option.isSome_iff_exists.2 ⟨_, lkStmt₁⟩) (Option.isSome_iff_exists.2 ⟨_, lkStmt₂⟩)
  exact Option.some.inj ((lkStmt₁.symm.trans htr).trans lkStmt₂)

end Millipede.LowerCt
