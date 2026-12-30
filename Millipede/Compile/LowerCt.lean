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

/-- Data and proof premises for `leakTrace_of_fnLeak`. This is data and proof. -/
private structure FnLeakIn where
  /-- Flat leakage context -/
  lctx : Flat.LeakCtx 64
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- execution fuel -/
  fuel : Nat
  /-- stack data-block base address -/
  dataAddr : Nat
  /-- initial world -/
  w : World
  /-- argument words passed to `flatFn` -/
  words : List Nat
  /-- caller Flat memory -/
  mem : Memory
  /-- observed Flat leakage trace -/
  tr : Flat.LeakTrace
  /-- argument word count matches `flatFn.params` -/
  paramsLen : (words.map (BitVec.ofNat 64)).length = flatFn.params
  /-- `enterFrame` succeeds and prepends the stack frame region -/
  enter :
    enterFrame mem dataAddr flatFn.dataBytes =
      some { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions }
  /-- `Flat.Fn.leak` produces `tr` -/
  leak : Flat.Fn.leak lctx flatFn fuel dataAddr w (words.map (BitVec.ofNat 64)) mem = some tr

/-- Entry Flat state constructed from `FnLeakIn`. -/
private abbrev FnLeakIn.entryState (q : FnLeakIn) : Flat.State 64 :=
  ⟨Flat.Frame.entry (q.words.map (BitVec.ofNat 64)) q.dataAddr,
    { q.mem with regions := frameRegion q.dataAddr q.flatFn.dataBytes :: q.mem.regions }, q.w, 0⟩

/-- A successful `Flat.Fn.leak` yields statement-level leakage and non-failing execution. -/
private theorem leakTrace_of_fnLeak (q : FnLeakIn) :
    Flat.Stmt.leak q.lctx q.fuel q.flatFn.body q.entryState = some q.tr ∧
      ExecOk q.lctx.ctx q.fuel q.flatFn.body q.entryState := by
  have hlk := q.leak
  simp only [Flat.Fn.leak, q.paramsLen, ne_eq, not_true_eq_false, ↓reduceIte, q.enter] at hlk
  cases hex : Flat.exec q.lctx.ctx q.fuel q.flatFn.body q.entryState <;>
    cases hst : Flat.Stmt.leak q.lctx q.fuel q.flatFn.body q.entryState <;>
    rw [hex, hst] at hlk <;>
    simp only [reduceCtorEq] at hlk
  all_goals exact ⟨by simp_all, ⟨by simp [hex], by simp [hex]⟩⟩

/-- Instantiated constant-time check evidence at the finite vector representing `inst`. This is
proof-only evidence returned by `ct_inst_congr`. -/
private structure InstChecked (labels : Callee → Option FnLabels) (f : Core.Fn) (own : FnLabels)
    (inst : Nat → Bool) : Prop where
  /-- `own.at inst` equals `own.at` on the finite instantiation table -/
  atCongr : own.at inst = own.at (fun v => ((List.range own.vars).map inst).getD v false)
  /-- parameter tree list matches `f.sig.params` length -/
  ptLen : own.paramTreesList.length = f.sig.params.length
  /-- slice bitmap fits `f.sig.params` -/
  slicesOk : slicesFit own.slices f.sig.params = true
  /-- `ctCheck` succeeds on `f.body` at the instantiated labels -/
  bodyChk :
    ∃ out,
      ctCheck ⟨labels, own.resTree.at (fun v => ((List.range own.vars).map inst).getD v false)⟩
          (LabelCheck.entryCells f.sig.params
            (own.paramTreesList.map
              (·.at (fun v => ((List.range own.vars).map inst).getD v false))))
          false f.body =
        .ok out
  /-- `ctLowerOk` holds on `f.body` at the instantiated labels -/
  bodyLow :
    ctLowerOk ⟨labels, own.resTree.at (fun v => ((List.range own.vars).map inst).getD v false)⟩
        (LabelCheck.entryCells f.sig.params
          (own.paramTreesList.map (·.at (fun v => ((List.range own.vars).map inst).getD v false))))
        false f.body =
      true

/-- Constant-time premises and `ctLowerFnOk` instantiate at any label assignment `inst`. -/
private theorem ct_inst_congr (c : LowerCtFn) (hc : c.Ok) (inst : Nat → Bool) :
    InstChecked c.lctx₁.labels c.fn c.own inst := by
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
      exact
        (List.mem_cons.mp hx).elim
          (fun heq => by
            rw [heq]
            exact hu)
          (ih h _)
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

/-- Paired Core argument lists sharing a parameter type signature. This is data. -/
private structure PassedPair where
  /-- parameter types -/
  tys : List Ty
  /-- first call argument values -/
  vals₁ : List Val
  /-- second call argument values -/
  vals₂ : List Val

/-- Proof that both argument lists in a `PassedPair` satisfy `PassedFits`. This is proof-only
evidence. -/
private structure PassedPair.Fits (p : PassedPair) : Prop where
  /-- first argument list fits `p.tys` -/
  fit₁ : TypeSound.Each TypeSound.PassedFits p.tys p.vals₁
  /-- second argument list fits `p.tys` -/
  fit₂ : TypeSound.Each TypeSound.PassedFits p.tys p.vals₂

/-- Shape-agreeing passed arguments build identical reference target cells in `Lower.Sim`. -/
private theorem targetCells_eq_of_shapeAgree (p : PassedPair) (spans : List Span) (hfit : p.Fits)
    (hsa : ShapeAgree (p.tys.map Inline.isSlice) p.vals₁ p.vals₂) :
    Lower.Sim.targetCells p.tys p.vals₁ spans = Lower.Sim.targetCells p.tys p.vals₂ spans := by
  rcases p with ⟨tys, vals₁, vals₂⟩
  obtain ⟨hf₁, hf₂⟩ := hfit
  dsimp only at hf₁ hf₂ hsa ⊢
  induction tys generalizing vals₁ vals₂ spans with
  | nil =>
    cases vals₁ <;> cases vals₂
    · rfl
    · cases hf₂
    · cases hf₁
    · cases hf₁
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
        | ref _ _ => cases spans <;> simp [Lower.Sim.targetCells, ih _ vs₁ vs₂ ht hf₁.2 hf₂.2]
        | slice _ _ =>
          cases spans with
          | nil => simp [Lower.Sim.targetCells, ih [] vs₁ vs₂ ht hf₁.2 hf₂.2]
          | cons _ sps =>
            obtain ⟨e₁, rfl, -⟩ := hf₁.1
            obtain ⟨e₂, rfl, -⟩ := hf₂.1
            simp [Lower.Sim.targetCells, hsa 0 e₁ e₂ (by simp [Inline.isSlice]) rfl rfl,
              ih sps vs₁ vs₂ ht hf₁.2 hf₂.2]
        | _ => exact ih spans vs₁ vs₂ ht hf₁.2 hf₂.2

/-- Shape-agreeing passed arguments produce identical by-ref parameter cells in `Core.entryCells`. -/
private theorem entryCells_params_ref_eq (p : PassedPair) {next en₁ en₂}
    (hsa : ShapeAgree (p.tys.map Inline.isSlice) p.vals₁ p.vals₂)
    (h₁ : Core.entryCells p.tys p.vals₁ next = some en₁)
    (h₂ : Core.entryCells p.tys p.vals₂ next = some en₂) :
    en₁.params.length = p.tys.length ∧
      en₂.params.length = p.tys.length ∧
      ∀ i : Nat,
        (p.tys[i]?.map Ty.isByRef).getD false = true → en₁.params[i]? = en₂.params[i]? := by
  rcases p with ⟨tys, vals₁, vals₂⟩
  dsimp only at hsa h₁ h₂ ⊢
  induction tys generalizing vals₁ vals₂ next en₁ en₂ with
  | nil =>
    cases vals₁ <;> cases vals₂
    · simp only [Core.entryCells, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      exact ⟨rfl, rfl, fun _ hi => by simp at hi⟩
    · simp [Core.entryCells] at h₂
    · simp [Core.entryCells] at h₁
    · simp [Core.entryCells] at h₁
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
          obtain ⟨lp₁, lp₂, rec⟩ := ih vs₁ vs₂ ht hl₁ hl₂
          exact
            ⟨by simp [lp₁], by simp [lp₂], fun i hi => by
              cases i with
              | zero => simp [hsa 0 _ _ (by simp [Inline.isSlice]) rfl rfl]
              | succ j => exact rec j (by simpa using hi)⟩
        | _ =>
          obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₁)
          obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₂)
          obtain ⟨lp₁, lp₂, rec⟩ := ih vs₁ vs₂ ht hl₁ hl₂
          exact
            ⟨by simp [lp₁], by simp [lp₂], fun i hi => by
              cases i with
              | zero => simp [Ty.isByRef] at hi ⊢
              | succ j => exact rec j (by simpa using hi)⟩

/-- Proof-only premises for `entryCells_ref_val_eq`. -/
private structure EntryRefOk (p : PassedPair) (secret : List LabelTree) (en₁ en₂ : EntryCells) :
    Prop where
  /-- label tree list length matches parameter count -/
  len : secret.length = p.tys.length
  /-- slice shapes agree across both argument lists -/
  shape : ShapeAgree (p.tys.map Inline.isSlice) p.vals₁ p.vals₂
  /-- first `Core.entryCells` builds `en₁` -/
  en₁Ok : Core.entryCells p.tys p.vals₁ 0 = some en₁
  /-- second `Core.entryCells` builds `en₂` -/
  en₂Ok : Core.entryCells p.tys p.vals₂ 0 = some en₂

/-- Entry states built from shape-agreeing arguments satisfy `RefAgree`. -/
private theorem entryCells_ref_val_eq {w₁ w₂ : World} (p : PassedPair) (secret : List LabelTree)
    {en₁ en₂ : EntryCells} (h : EntryRefOk p secret en₁ en₂) :
    RefAgree (LabelCheck.entryCells p.tys secret) ⟨en₁.params.reverse ++ en₁.targets.reverse, w₁, 0⟩
      ⟨en₂.params.reverse ++ en₂.targets.reverse, w₂, 0⟩ := by
  intro i c hc href
  obtain ⟨lp₁, lp₂, hpar⟩ := entryCells_params_ref_eq p h.shape h.en₁Ok h.en₂Ok
  have hpc :
    ((p.tys.zip secret).map fun x => (⟨x.2, x.1.isByRef⟩ : LabelCheck.Cell)).length =
      p.tys.length := by
    simp [h.len]
  by_cases hlt : i < p.tys.length
  · have hrev : p.tys.length - 1 - i < p.tys.length := by omega
    have hpc_rev :
      i < ((p.tys.zip secret).map fun x => (⟨x.2, x.1.isByRef⟩ : LabelCheck.Cell)).length := by
      rw [hpc]
      exact hlt
    have hzip : p.tys.length - 1 - i < (p.tys.zip secret).length := by
      simp [h.len]
      exact hrev
    rw [List.getElem?_append_left (by simp [lp₁, hlt]),
      List.getElem?_append_left (by simp [lp₂, hlt]), List.getElem?_reverse (by omega),
      List.getElem?_reverse (by omega), lp₁, lp₂]
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_left (by simp [hpc, hlt]), List.getElem?_reverse hpc_rev, hpc,
      List.getElem?_map, List.getElem?_eq_getElem hzip, List.getElem_zip] at hc
    cases hc
    exact
      hpar (p.tys.length - 1 - i)
        (by
          simp [hrev]
          exact href)
  · exfalso
    have hge :
      ((p.tys.zip secret).map fun x => (⟨x.2, x.1.isByRef⟩ : LabelCheck.Cell)).length ≤ i := by
      rw [hpc]
      omega
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_right (by simpa using hge)] at hc
    obtain ⟨pair, _, hcell⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hc))
    cases hcell
    simp at href

/-- Data and proof premises for `argsView_spans_length`. This is data and proof. -/
private structure ArgsViewPair where
  /-- target pointer width -/
  width : Width
  /-- first Flat memory -/
  mem₁ : Memory
  /-- second Flat memory -/
  mem₂ : Memory
  /-- ABI parameter classes -/
  classes : List ParamClass
  /-- Core parameter types -/
  tys : List Ty
  /-- first call values -/
  vals₁ : List Val
  /-- second call values -/
  vals₂ : List Val
  /-- first Flat argument words -/
  w₁ : List Nat
  /-- second Flat argument words -/
  w₂ : List Nat
  /-- first `argsView` represents `vals₁` -/
  rep₁ : (Lower.argsView width mem₁ classes tys vals₁ w₁).represents = true
  /-- second `argsView` represents `vals₂` -/
  rep₂ : (Lower.argsView width mem₂ classes tys vals₂ w₂).represents = true

/-- Number of memory spans contributed by a parameter class. -/
private def paramClassSpans : ParamClass → Nat
  | .ref | .slice => 1
  | _ => 0

/-- A valid `paramView` contributes `paramClassSpans cls` spans. -/
private theorem paramView_span_length {width mem cls ty v w}
    (hr : (Lower.paramView width mem cls ty v w).represents = true) :
    (Lower.paramView width mem cls ty v w).span.toList.length = paramClassSpans cls := by
  cases cls with
  | none => rcases w with _ | _ <;> simp_all [Lower.paramView, paramClassSpans]
  | word
    _ =>
    rcases w with _ | ⟨_, _ | _⟩ <;> simp only [Lower.paramView, paramClassSpans] at hr ⊢ <;>
      try cases hr
    cases ty <;>
      first
      | rfl
      | (split at hr <;> simp_all)
  | wide =>
    rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
      simp only [Lower.paramView, paramClassSpans] at hr ⊢ <;> try cases hr
    cases ty <;>
      first
      | rfl
      | (split at hr <;> simp_all)
  | ref =>
    rcases w with _ | ⟨_, _ | _⟩ <;> try cases ty
    all_goals simp only [Lower.paramView, paramClassSpans] at hr ⊢
    all_goals
      first
      | cases hr
      | rfl
      | (split at hr <;> simp_all)
  | slice =>
    rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try cases ty
    all_goals try cases v
    all_goals simp only [Lower.paramView, paramClassSpans] at hr ⊢
    all_goals
      first
      | cases hr
      | rfl
      | (split at hr <;> simp_all)

/-- Two valid `argsView`s for the same `ParamClass` and `Ty` lists have the same number of spans. -/
private theorem argsView_spans_length (q : ArgsViewPair) :
    (Lower.argsView q.width q.mem₁ q.classes q.tys q.vals₁ q.w₁).spans.length =
      (Lower.argsView q.width q.mem₂ q.classes q.tys q.vals₂ q.w₂).spans.length := by
  have hgo :
    ∀ classes tys vals₁ vals₂ w₁ w₂,
      (Lower.argsView q.width q.mem₁ classes tys vals₁ w₁).represents = true →
        (Lower.argsView q.width q.mem₂ classes tys vals₂ w₂).represents = true →
        (Lower.argsView q.width q.mem₁ classes tys vals₁ w₁).spans.length =
          (Lower.argsView q.width q.mem₂ classes tys vals₂ w₂).spans.length := by
    intro classes
    induction classes with
    | nil =>
      intro tys vals₁ vals₂ w₁ w₂ h₁ h₂
      cases tys <;> cases vals₁ <;> cases vals₂ <;> cases w₁ <;> cases w₂ <;>
        first
        | rfl
        | (simp [Lower.argsView] at h₁)
        | (simp [Lower.argsView] at h₂)
    | cons cls cs ih =>
      intro tys vals₁ vals₂ w₁ w₂ h₁ h₂
      cases tys with
      | nil => simp [Lower.argsView] at h₁
      | cons ty tys =>
        cases vals₁ with
        | nil => simp [Lower.argsView] at h₁
        | cons v₁ vs₁ =>
          cases vals₂ with
          | nil => simp [Lower.argsView] at h₂
          | cons v₂ vs₂ =>
            simp only [Lower.argsView, Bool.and_eq_true] at h₁ h₂
            simp only [Lower.argsView, List.length_append,
              (paramView_span_length h₁.1).trans (paramView_span_length h₂.1).symm]
            congr 1
            exact ih tys vs₁ vs₂ _ _ h₁.2 h₂.2
  exact hgo q.classes q.tys q.vals₁ q.vals₂ q.w₁ q.w₂ q.rep₁ q.rep₂

/-! ## Function prologue, body epilogue, and unpacking helpers -/

/-- Zero-initialization code emitted by `lowerFn` for a function's result destination. -/
private def entryInitCode : Dest → Flat.Stmt
  | .slot n => .mov n (.imm 0)
  | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
  | _ => .skip

/-- Data and proof premises for `entry_init_dest`. This is data and proof. -/
private structure EntryInitIn (dest : Dest) where
  /-- paired simulation runs and Flat leakage contexts -/
  pr : PairRuns
  /-- lowering scope of the function body -/
  scope : Lower.Scope
  /-- allocator state before temporary allocation -/
  a₁ : Alloc
  /-- allocator state after temporary allocation -/
  a₂ : Alloc
  /-- function result type -/
  ty : Ty
  /-- first Flat state before zero-initialization -/
  fstQ₁ : Flat.State 64
  /-- second Flat state before zero-initialization -/
  fstQ₂ : Flat.State 64
  /-- all destination slots lie at or above `a₁.nextSlot` -/
  above : ∀ n ∈ destSlots dest, a₁.nextSlot ≤ n
  /-- destination is `DestOk` in the first run -/
  destOk₁ : DestOk pr.run₁ scope a₂ fstQ₁ ty dest
  /-- destination is `DestOk` in the second run -/
  destOk₂ : DestOk pr.run₂ scope a₂ fstQ₂ ty dest
  /-- destination satisfies `DestAgree` before initialization -/
  destAgree : DestAgree a₂ dest fstQ₁ fstQ₂

/-- Result of running `entryInitCode dest` across both runs. This is proof-only evidence
returned by `entry_init_dest`. -/
private structure EntryInitOut {dest : Dest} (q : EntryInitIn dest) (fst₂₁ fst₂₂ : Flat.State 64) :
    Prop where
  /-- first run modifies only fresh slots above `q.a₁` -/
  fresh₁ : OnlyFresh q.a₁ q.fstQ₁ fst₂₁
  /-- second run modifies only fresh slots above `q.a₁` -/
  fresh₂ : OnlyFresh q.a₁ q.fstQ₂ fst₂₂
  /-- first run executes `entryInitCode dest` to `fst₂₁` -/
  reach₁ : Reaches q.pr.lctx₁.ctx (entryInitCode dest) q.fstQ₁ fst₂₁
  /-- second run executes `entryInitCode dest` to `fst₂₂` -/
  reach₂ : Reaches q.pr.lctx₂.ctx (entryInitCode dest) q.fstQ₂ fst₂₂
  /-- `entryInitCode dest` emits identical leakage traces -/
  sameLeak : SameLeak q.pr.lctx₁ q.pr.lctx₂ (entryInitCode dest) q.fstQ₁ q.fstQ₂
  /-- destination still satisfies `DestAgree` -/
  destAgree : DestAgree q.a₂ dest fst₂₁ fst₂₂
  /-- destination remains `DestOk` in the first run -/
  destOk₁ : DestOk q.pr.run₁ q.scope q.a₂ fst₂₁ q.ty dest
  /-- destination remains `DestOk` in the second run -/
  destOk₂ : DestOk q.pr.run₂ q.scope q.a₂ fst₂₂ q.ty dest

/-- Zero-initializing the result destination is leakage-equivalent and preserves `DestOk`. -/
private theorem entry_init_dest (dest : Dest) (q : EntryInitIn dest) :
    ∃ fst₂₁ fst₂₂, EntryInitOut q fst₂₁ fst₂₂ := by
  cases dest with
  | slot n =>
    have hn := q.above n (by simp [destSlots])
    exact
      ⟨_, _, OnlyFresh.set hn (0 : Word 64), OnlyFresh.set hn 0, ⟨1, rfl⟩, ⟨1, rfl⟩,
        ⟨1, 1, rfl, rfl⟩, DestAgree.nonMem (by nofun) (by nofun),
        q.destOk₁.reframe (by simp [destReads]), q.destOk₂.reframe (by simp [destReads])⟩
  | pair
    n =>
    have of := fun fst =>
      (OnlyFresh.set (fst := fst) (q.above n (by simp [destSlots])) (0 : Word 64)).trans
        (OnlyFresh.set (q.above (n + 1) (by simp [destSlots])) 0)
    exact
      ⟨_, _, of q.fstQ₁, of q.fstQ₂, Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩, Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩,
        SameLeak.mov_seq ⟨1, 1, rfl, rfl⟩, DestAgree.nonMem (by nofun) q.destAgree.2,
        q.destOk₁.reframe (by simp [destReads]), q.destOk₂.reframe (by simp [destReads])⟩
  | _ =>
    exact
      ⟨q.fstQ₁, q.fstQ₂, OnlyFresh.refl _ _, OnlyFresh.refl _ _, ⟨1, rfl⟩, ⟨1, rfl⟩,
        ⟨1, 1, rfl, rfl⟩, q.destAgree, q.destOk₁, q.destOk₂⟩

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

/-- Unpacked Core function evaluation evidence from `Fn.meaning`. This is proof-only evidence
returned by `unpack_meaning`. -/
private structure MeaningOut (ctx : Core.Ctx) (f : Core.Fn) (args : List Val) (w : World)
    (en : EntryCells) (out : Core.Outcome) : Prop where
  /-- `Core.entryCells` builds `en` -/
  entry : Core.entryCells f.sig.params args 0 = some en
  /-- evaluating `f.body` on the entry state yields `out` -/
  evalBody : f.body.eval ctx ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩ = some out
  /-- `out.signal` carries a return or normal result value -/
  hasResult : ∃ v, out.signal.result = some v

/-- A successful `f.meaning ctx args w = some r` decomposes into `MeaningOut`. -/
private theorem unpack_meaning {ctx : Core.Ctx} {f : Core.Fn} {args : List Val} {w : World}
    {r : Core.CallResult} (hm : f.meaning ctx args w = some r) :
    ∃ en out, MeaningOut ctx f args w en out := by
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
      | some v => exact ⟨en, out, h1, h2, v, h3⟩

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

/-- Three consecutive `Reaches` steps for `exec_seq3_not_stuck`. This is proof-only evidence. -/
private structure Seq3Reaches (ctx : Flat.Ctx 64) (s₁ s₂ s₃ : Flat.Stmt) (a b c d : Flat.State 64) :
    Prop where
  /-- `s₁` reaches `b` from `a` -/
  r₁ : Reaches ctx s₁ a b
  /-- `s₂` reaches `c` from `b` -/
  r₂ : Reaches ctx s₂ b c
  /-- `s₃` reaches `d` from `c` -/
  r₃ : Reaches ctx s₃ c d

/-- Stripping three normal-reaching statements from a non-failing 5-stage `seqs` preserves
`ExecOk`. -/
private theorem exec_seq3_not_stuck {ctx : Flat.Ctx 64} {s₁ s₂ s₃ s₄ s₅ : Flat.Stmt} {f : Nat}
    {a b c d : Flat.State 64} (hok : ExecOk ctx f (seqs [s₁, s₂, s₃, s₄, s₅]) a)
    (hr : Seq3Reaches ctx s₁ s₂ s₃ a b c d) : ∃ f', ExecOk ctx f' (seqs [s₄, s₅]) d := by
  have step {s t : Flat.Stmt} {f₀ : Nat} {x y : Flat.State 64} (ho : ExecOk ctx f₀ (.seq s t) x)
    (h : Reaches ctx s x y) : ∃ f', ExecOk ctx f' t y := by
    obtain ⟨f', he⟩ := exec_seq_not_stuck ho h
    exact ⟨f', ⟨by simpa [he] using ho.notOutOfFuel, by simpa [he] using ho.notStuck⟩⟩
  obtain ⟨f₁, hok₁⟩ := step hok hr.r₁
  obtain ⟨f₂, hok₂⟩ := step hok₁ hr.r₂
  exact step hok₂ hr.r₃

/-- Evidence that a destination's slots lie above all live cell slots in both runs. This is data
and proof. -/
private structure DestAbove (pr : PairRuns) (scope : Lower.Scope) (a₁ : Alloc) (dest : Dest) where
  /-- first Core state -/
  st₁ : Core.State
  /-- second Core state -/
  st₂ : Core.State
  /-- first Flat state -/
  fst₁ : Flat.State 64
  /-- second Flat state -/
  fst₂ : Flat.State 64
  /-- first run satisfies `Inv` at `a₁` -/
  inv₁ : Inv pr.run₁ scope a₁ st₁ fst₁
  /-- second run satisfies `Inv` at `a₁` -/
  inv₂ : Inv pr.run₂ scope a₁ st₂ fst₂
  /-- every destination slot lies at or above `a₁.nextSlot` -/
  above : ∀ n ∈ destSlots dest, a₁.nextSlot ≤ n

/-- A destination whose slots lie at or above `a₁.nextSlot` aliases no live cell. -/
private theorem destNotCell_of_above {pr : PairRuns} {scope : Lower.Scope} {a₁ : Alloc}
    {dest : Dest} (h : DestAbove pr scope a₁ dest) : DestNotCell pr scope dest := fun a _ hd =>
  ⟨fun c hc hm => by
    have := (h.inv₁.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, hm⟩)).1
    have := h.above a (by simp [destSlots, hd])
    omega, fun c hc hm => by
    have := (h.inv₂.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, hm⟩)).1
    have := h.above a (by simp [destSlots, hd])
    omega⟩

/-- Inputs and premises for `entry_preamble`. This is data and proof. -/
private structure PreambleIn (c : LowerCtFn) (call : LowerCtCall) where
  /-- unpacked pieces of `lowerFn` -/
  p : LowerFnPieces
  /-- first Core entry cells -/
  en₁ : EntryCells
  /-- second Core entry cells -/
  en₂ : EntryCells
  /-- first entry call is valid -/
  ok₁ : (c.entry₁ call).Ok
  /-- second entry call is valid -/
  ok₂ : (c.entry₂ call).Ok
  /-- first `Core.entryCells` builds `en₁` -/
  hen₁ : Core.entryCells c.fn.sig.params call.args₁ 0 = some en₁
  /-- second `Core.entryCells` builds `en₂` -/
  hen₂ : Core.entryCells c.fn.sig.params call.args₂ 0 = some en₂
  /-- `p` unpacks `c.flatFn` -/
  pok : p.Ok c.fn c.flatFn c.conv
  /-- parameter data fits in `c.flatFn.dataBytes` -/
  fitsP : p.a₁.dataMax ≤ c.flatFn.dataBytes
  /-- temporary data fits in `c.flatFn.dataBytes` -/
  fitsT : p.a₂.dataMax ≤ c.flatFn.dataBytes

/-- The 3-stage function prologue preserves `SameLeak` and establishes `PreambleOut`. -/
private theorem entry_preamble {c : LowerCtFn} {call : LowerCtCall} (q : PreambleIn c call) :
    ∃ fst₂₁ fst₂₂,
      PreambleOut (c.entry₁ call) (c.entry₂ call) c.lctx₁ c.lctx₂ q.p q.en₁ q.en₂ fst₂₁ fst₂₂ := by
  let e₁ := c.entry₁ call
  let e₂ := c.entry₂ call
  have hpi₁ :=
    q.ok₁.paramsInv (spec := ⟨q.en₁, q.p.params, q.p.a₁⟩) ⟨q.hen₁, q.pok.paramsOk, q.fitsP⟩
  obtain ⟨fstP₁, reachP₁, invP₁⟩ := hpi₁.2.2
  have hpi₂ :=
    q.ok₂.paramsInv (spec := ⟨q.en₂, q.p.params, q.p.a₁⟩) ⟨q.hen₂, q.pok.paramsOk, q.fitsP⟩
  obtain ⟨fstP₂, reachP₂, invP₂⟩ := hpi₂.2.2
  dsimp only [Lower.Sim.Entry.scope] at invP₁ invP₂
  obtain ⟨sl_params, hagP⟩ :=
    SafeFlatBr.reaches (r := ⟨c.lctx₁, c.lctx₂, e₁.start, e₂.start, fstP₁, fstP₂⟩)
      (safe_lowerParams (p :=
        ⟨c.fn.body, c.fn.sig.params, c.conv.params,
          match c.conv.result with
          | .hidden _ => 1
          | _ => 0,
          c.fn.sig.params.length⟩)
        q.pok.paramsOk)
      ⟨⟨rfl, fun _ => False.elim⟩, reachP₁, reachP₂⟩
  obtain ⟨home, shapeT, srcIs⟩ :=
    tempFor_shape ⟨q.p.tempCode, q.p.dest, q.p.src, q.p.a₂⟩ q.pok.tempOk
  obtain ⟨fstQ₁, reachQ₁, hq₁⟩ :=
    letHome (c :=
      ⟨e₁.run, { e₁.scope with vars := q.p.params.vars.reverse }, q.p.a₁,
        ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, e₁.world, 0⟩, fstP₁⟩)
      invP₁ ⟨⟨c.fn.sig.result, home, true⟩, q.p.tempCode, q.p.dest, q.p.a₂⟩ shapeT q.fitsT
  obtain ⟨fstQ₂, reachQ₂, hq₂⟩ :=
    letHome (c :=
      ⟨e₂.run, { e₂.scope with vars := q.p.params.vars.reverse }, q.p.a₁,
        ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, e₂.world, 0⟩, fstP₂⟩)
      invP₂ ⟨⟨c.fn.sig.result, home, true⟩, q.p.tempCode, q.p.dest, q.p.a₂⟩ shapeT q.fitsT
  have sto := safe_tempFor (s := ⟨fun _ => False, q.p.a₁, q.p.a₂⟩) q.pok.tempOk
  obtain ⟨sl_temp, hagQ⟩ :=
    SafeFlatBr.reaches (r := ⟨c.lctx₁, c.lctx₂, fstP₁, fstP₂, fstQ₁, fstQ₂⟩) sto.safe
      ⟨hagP, reachQ₁, reachQ₂⟩
  obtain ⟨fst₂₁, fst₂₂, ei⟩ :=
    entry_init_dest q.p.dest
      ⟨⟨e₁.run, e₂.run, c.lctx₁, c.lctx₂⟩, q.p.scope c.fn c.conv, q.p.a₁, q.p.a₂, c.fn.sig.result,
        fstQ₁, fstQ₂, sto.slotsGe, hq₁.2.dest, hq₂.2.dest,
        ⟨fun a o hd => ⟨hagQ.2 a (by simp [hd]), sto.memBound a o hd⟩, fun g hd =>
          (hq₁.2.dest.below g (by simp [destSlots, hd])).1⟩⟩
  have g₂ := grows_tempFor' q.pok.tempOk
  refine
    ⟨fst₂₁, fst₂₂, hpi₁.1, hpi₁.2.1, srcIs,
      ((hq₁.1.trans ei.fresh₁).inv invP₁).realloc (invP₁.allocated.grow g₂),
      ((hq₂.1.trans ei.fresh₂).inv invP₂).realloc (invP₂.allocated.grow g₂), ei.destOk₁, ei.destOk₂,
      ei.destAgree, destNotCell_of_above ⟨_, _, fstP₁, fstP₂, invP₁, invP₂, sto.slotsGe⟩,
      fun hok₁ hok₂ => by
      rw [q.pok.hbody] at hok₁ hok₂
      exact
        ⟨exec_seq3_not_stuck hok₁ ⟨reachP₁, reachQ₁, ei.reach₁⟩,
          exec_seq3_not_stuck hok₂ ⟨reachP₂, reachQ₂, ei.reach₂⟩⟩,
      fun sl_end => by
      rw [q.pok.hbody]
      exact
        SameLeak.seq_normal ⟨reachP₁, reachP₂, sl_params⟩
          (SameLeak.seq_normal ⟨reachQ₁, reachQ₂, sl_temp⟩
            (SameLeak.seq_normal ⟨ei.reach₁, ei.reach₂, ei.sameLeak⟩ sl_end))⟩

/-- Data and proof premises for `entry_before`. This is data and proof. -/
private structure EntryBeforeIn (e : Lower.Sim.Entry .w64) where
  /-- unpacked pieces of `lowerFn` -/
  p : LowerFnPieces
  /-- checked body result type -/
  tyB : Option Ty
  /-- Core entry cells -/
  en : EntryCells
  /-- Flat state after the function prologue -/
  fst₂ : Flat.State 64
  /-- lowering simulation premises for `e` -/
  prem : Lower.Premises .w64 e.core e.flat e.fn e.flatFn e.dataAddr e.free
  /-- calling convention for `e.fn.sig` -/
  convOk : Convention.ofSig .w64 e.fn.sig = .ok e.conv
  /-- Flat arguments represent `e.vals` -/
  hv : (Lower.callView .w64 e.fn.sig e.conv e.vals e.words e.mem).represents = true
  /-- `Core.entryCells` builds `en` -/
  hen : Core.entryCells e.fn.sig.params e.vals 0 = some en
  /-- `p` unpacks `e.flatFn` -/
  pok : p.Ok e.fn e.flatFn e.conv
  /-- body data fits in `e.run.dataBytes` -/
  fits : p.a₃.dataMax ≤ e.run.dataBytes
  /-- body type-checks with result type `tyB` -/
  typed :
    Check.typeOf
        ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
          callSites e.fn.body⟩
        e.fn.body =
      .ok tyB
  /-- any checked body type equals `e.fn.sig.result` -/
  tyIs : ∀ t, tyB = some t → t = e.fn.sig.result
  /-- body borrow-checks in the function context -/
  borrowOk :
    ∃ r,
      Borrow.borrowExp
          ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
            callSites e.fn.body⟩
          [] [] e.fn.body =
        .ok r
  /-- lowered parameter types match `e.fn.sig.params` -/
  pt : p.params.vars.map (·.ty) = e.fn.sig.params
  /-- all lowered parameters are read-only -/
  pw : ∀ v ∈ p.params.vars, v.writable = false
  /-- post-prologue `Inv` holds at `p.a₂` -/
  inv₂ :
    Inv e.run (p.scope e.fn e.conv) p.a₂ ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩ fst₂
  /-- post-prologue `DestOk` holds for `p.dest` -/
  dOk : DestOk e.run (p.scope e.fn e.conv) p.a₂ fst₂ e.fn.sig.result p.dest

/-- The function body satisfies `Before` from `Lower.Premises` and the post-prologue `Inv`. -/
private theorem entry_before {e : Lower.Sim.Entry .w64} (q : EntryBeforeIn e) :
    Before e.run ⟨q.p.scope e.fn e.conv, q.p.dest, q.p.a₂, q.p.a₃, q.p.bodyCode⟩
      ⟨⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
          callSites e.fn.body⟩,
        q.tyB, [], []⟩
      e.fn.body ⟨q.en.params.reverse ++ q.en.targets.reverse, e.world, 0⟩ q.fst₂ := by
  have hag :
    Agrees (q.p.scope e.fn e.conv)
      ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
        callSites e.fn.body⟩ :=
    ⟨rfl, by simp [List.map_reverse, Function.comp_def, q.pt], rfl, rfl, (ofSig_parts q.convOk).2,
      by
      simp only [List.map_map, Function.comp_def]
      rw [← q.pt, List.map_reverse, List.map_reverse, List.map_map]
      congr 1
      exact List.map_congr_left fun v h => by simp [q.pw v h]⟩
  have fnP : Borrow.NoAlias.Premises e.core (callSites e.fn.body) e.fn e.vals :=
    ⟨by simpa [q.prem.sameWidth] using q.prem.checked.1, by
      simpa [q.prem.sameWidth] using q.prem.checked.2,
      callView_refFree ⟨.w64, e.fn.sig, e.conv, e.vals, e.words, e.mem⟩ q.hv, q.prem.calleesRefFree⟩
  refine
    ⟨q.pok.bodyOk, q.fits, by
      show q.p.a₃.work ≤ e.flatFn.work
      rw [q.pok.hwork]
      exact (grows_emitReturn' q.pok.retOk).work, q.typed, q.borrowOk, hag,
      ⟨q.prem.callees, q.prem.externs, q.prem.syscalls, q.prem.sameOracle⟩, q.inv₂,
      fun visit mem' => ?_, fun t ht => by
      rw [q.tyIs t ht]
      exact q.dOk⟩
  have fnMem : visit ∈ Borrow.NoAlias.fnVisits e.core e.fn e.vals e.world := by
    unfold Borrow.NoAlias.fnVisits
    rw [q.hen]
    exact mem'
  exact
    ⟨by
      simpa [q.prem.sameWidth] using
        Borrow.NoAlias.statement e.core _ e.fn e.vals e.world fnP visit fnMem,
      Borrow.NoAlias.valueNoEscape e.core _ e.fn e.vals e.world fnP visit fnMem⟩

/-- Proof-only premises for `fn_hidden_targets_eq`. -/
private structure HiddenTargetsOk (c : LowerCtFn) (call : LowerCtCall) (inst' : Nat → Bool) :
    Prop where
  /-- first entry call is valid -/
  ok₁ : (c.entry₁ call).Ok
  /-- second entry call is valid -/
  ok₂ : (c.entry₂ call).Ok
  /-- slice bitmap fits `c.fn.sig.params` -/
  slices : slicesFit c.own.slices c.fn.sig.params = true
  /-- argument slice shapes agree under `inst'` -/
  shape : ShapeAgree (c.own.at inst').slices call.args₁ call.args₂

/-- Shape-agreeing entry calls with identical `callView` spans have equal `hidden` and `targets`. -/
private theorem fn_hidden_targets_eq {c : LowerCtFn} {call : LowerCtCall} {inst' : Nat → Bool}
    (hcall : call.Ok c) (h : HiddenTargetsOk c call inst') :
    (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden ∧
      (c.entry₁ call).run.targets = (c.entry₂ call).run.targets := by
  have hlen :=
    argsView_spans_length
      ⟨.w64, call.mem₁, call.mem₂, c.conv.params, c.fn.sig.params, call.args₁, call.args₂,
        Lower.paramWords c.conv call.words₁, Lower.paramWords c.conv call.words₂, h.ok₁.parts.2.1,
        h.ok₂.parts.2.1⟩
  have hsp := h.ok₁.parts.2.2.2.2.symm.trans (hcall.sameSpans.trans h.ok₂.parts.2.2.2.2)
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
        targetCells_eq_of_shapeAgree ⟨c.fn.sig.params, call.args₁, call.args₂⟩
          (c.entry₂ call).args.spans ⟨hcall.fit₁, hcall.fit₂⟩
          (ShapeAgree.congr (LabelSound.slicesFit_iff h.slices) h.shape)⟩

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

/-- Data and proof premises for `lowerFn_body_stage` and its epilogue helpers. This is data and
proof. -/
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
  /-- first Core function meaning decomposition -/
  hm₁ : MeaningOut ⟨.w64, c.env c.o₁, c.o₁⟩ c.fn call.args₁ call.w₁ en₁ out₁
  /-- second Core function meaning decomposition -/
  hm₂ : MeaningOut ⟨.w64, c.env c.o₂, c.o₂⟩ c.fn call.args₂ call.w₂ en₂ out₂
  /-- post-prologue evidence -/
  pre : PreambleOut (c.entry₁ call) (c.entry₂ call) c.lctx₁ c.lctx₂ p en₁ en₂ fst₂₁ fst₂₂
  /-- parameter tree list matches `c.fn.sig.params` length -/
  ptlen : c.own.paramTreesList.length = c.fn.sig.params.length
  /-- slice bitmap fits `c.fn.sig.params` -/
  hslices : slicesFit c.own.slices c.fn.sig.params = true
  /-- public Core arguments agree under `inst'` -/
  hpub : PublicAgree (c.own.at inst').params call.args₁ call.args₂
  /-- slice shapes agree under `inst'` -/
  hshape : ShapeAgree (c.own.at inst').slices call.args₁ call.args₂
  /-- `ctCheck` succeeds on the body -/
  hbody_chk :
    LabelCheck.ctCheck ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false
        c.fn.body =
      .ok chkOut
  /-- `ctLowerOk` holds on the body -/
  hlow_at :
    ctLowerOk ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false
        c.fn.body =
      true
  /-- both runs have the same hidden return pointer -/
  hhidden : (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden
  /-- both runs have the same reference target cells -/
  htargets : (c.entry₁ call).run.targets = (c.entry₂ call).run.targets
  /-- body data fits in `c.flatFn.dataBytes` -/
  fitsB : p.a₃.dataMax ≤ c.flatFn.dataBytes
  /-- first `[bodyCode, ret]` run neither runs out of fuel nor gets stuck -/
  hok₁ : ExecOk c.lctx₁.ctx fE₁ (seqs [p.bodyCode, p.ret]) fst₂₁
  /-- second `[bodyCode, ret]` run neither runs out of fuel nor gets stuck -/
  hok₂ : ExecOk c.lctx₂.ctx fE₂ (seqs [p.bodyCode, p.ret]) fst₂₂

/-- Body simulation and leakage witnesses feeding `fn_body_ret_sameLeak`. This is data and
proof. -/
private structure BodyExecOut (c : LowerCtFn) (call : LowerCtCall) (q : BodyStageIn c call) where
  /-- checked body result type -/
  tyB : Option Ty
  /-- first Flat simulation fuel for the body -/
  fB₁ : Nat
  /-- second Flat simulation fuel for the body -/
  fB₂ : Nat
  /-- initial Core states satisfy `LabelSound.Rel` -/
  srel :
    LabelSound.Rel
      ⟨c.lctx₁.labels,
        LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at q.inst'))⟩
      ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩
      ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩
  /-- first run body visits are well-typed -/
  fnTyped₁ :
    ∀
      x ∈
        Borrow.NoAlias.visits ⟨.w64, c.env c.o₁, c.o₁⟩ c.fn.body
          ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩,
      TypeSound.Typed ⟨.w64, c.env c.o₁, c.o₁⟩ x
  /-- second run body visits are well-typed -/
  fnTyped₂ :
    ∀
      x ∈
        Borrow.NoAlias.visits ⟨.w64, c.env c.o₂, c.o₂⟩ c.fn.body
          ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩,
      TypeSound.Typed ⟨.w64, c.env c.o₂, c.o₂⟩ x
  /-- first Flat body simulation finishes -/
  fin₁ :
    Finish (c.entry₁ call).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest q.fst₂₁ q.out₁
      (Flat.exec (c.entry₁ call).run.flat fB₁ q.p.bodyCode q.fst₂₁)
  /-- second Flat body simulation finishes -/
  fin₂ :
    Finish (c.entry₂ call).run (q.p.scope c.fn c.conv) q.p.a₂ tyB q.p.dest q.fst₂₂ q.out₂
      (Flat.exec (c.entry₂ call).run.flat fB₂ q.p.bodyCode q.fst₂₂)
  /-- body emits equal Flat leakage traces -/
  hsl_body : SameLeak c.lctx₁ c.lctx₂ q.p.bodyCode q.fst₂₁ q.fst₂₂

/-- Return-epilogue safety preconditions for `fn_body_normal_epilogue`. -/
private theorem fn_body_epilogue_emitOk {c : LowerCtFn} {call : LowerCtCall}
    (q : BodyStageIn c call) :
    EmitReturnOk ⟨⟨ctPub (q.p.scope c.fn c.conv) q.p.dest, q.p.a₃, q.p.a₄⟩, q.p.scope c.fn c.conv⟩
      q.p.src := by
  have g₁ :=
    grows_lowerParams .w64 c.fn.body c.fn.sig.params c.conv.params
      (match c.conv.result with
      | .hidden _ => 1
      | _ => 0)
      c.fn.sig.params.length { nextSlot := c.conv.argWords } q.p.params q.p.a₁ q.pok.paramsOk
  have g₂ := grows_tempFor' q.pok.tempOk
  have g₃ := grows_lowerExp' q.pok.bodyOk
  refine
    ⟨⟨rfl, fun k hk =>
        hk.elim
          (fun h => by
            cases hr : c.conv.result <;> simp [hr] at h
            subst h
            have harg : 0 < c.conv.argWords := by
              simp only [Convention.argWords, hr]
              omega
            exact Nat.lt_of_lt_of_le harg (g₁.trans (g₂.trans g₃)).slots)
          (SlotSet.bounded_mono q.pre.hdStart.bounded g₃.slots k)⟩,
      fun _ hr => by
      dsimp only [LowerFnPieces.scope] at hr
      simp [ctPub, hr], fun _ _ hs => by
      rcases q.pre.srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨_, hd, h⟩ <;>
        rw [h] at hs <;>
        cases hs
      simp [ctPub, hd]⟩

/-- Normal-exit epilogue stage for `fn_body_ret_sameLeak`. -/
private theorem fn_body_normal_epilogue {c call v₁ v₂ st₁ st₂} (q : BodyStageIn c call)
    (bo : BodyExecOut c call q) (heq₁ : q.out₁ = ⟨.normal v₁, st₁⟩)
    (heq₂ : q.out₂ = ⟨.normal v₂, st₂⟩) :
    SameLeak c.lctx₁ c.lctx₂ (seqs [q.p.bodyCode, q.p.ret]) q.fst₂₁ q.fst₂₂ := by
  have fin₁ := bo.fin₁
  have fin₂ := bo.fin₂
  rw [heq₁] at fin₁
  rw [heq₂] at fin₂
  obtain ⟨fstB₁, fn₁⟩ :=
    finish_normal_inv
      ⟨(c.entry₁ call).run, q.p.scope c.fn c.conv, q.p.a₂, bo.tyB, q.p.dest, q.fst₂₁⟩ fin₁
  obtain ⟨fstB₂, fn₂⟩ :=
    finish_normal_inv
      ⟨(c.entry₂ call).run, q.p.scope c.fn c.conv, q.p.a₂, bo.tyB, q.p.dest, q.fst₂₂⟩ fin₂
  have rB₁ : Reaches c.lctx₁.ctx q.p.bodyCode q.fst₂₁ fstB₁ := ⟨bo.fB₁, fn₁.eq⟩
  have rB₂ : Reaches c.lctx₂.ctx q.p.bodyCode q.fst₂₂ fstB₂ := ⟨bo.fB₂, fn₂.eq⟩
  obtain ⟨_, hR₁⟩ := exec_seq_not_stuck q.hok₁ rB₁
  obtain ⟨_, hR₂⟩ := exec_seq_not_stuck q.hok₂ rB₂
  have hag : FrameAgree (ctPub (q.p.scope c.fn c.conv) q.p.dest) fstB₁ fstB₂ :=
    FrameAgree.or
      ⟨fn₁.inv.dataAddr.trans fn₂.inv.dataAddr.symm, fun _ hk => by
        cases hr : c.conv.result <;> simp [hr] at hk
        subst hk
        have hhs : 0 ∈ hiddenSlots (q.p.scope c.fn c.conv) := by simp [hiddenSlots, hr]
        rw [fn₁.inv.hidden 0 hhs, fn₂.inv.hidden 0 hhs, q.hhidden]⟩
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
    SameLeak.seq_normal ⟨rB₁, rB₂, bo.hsl_body⟩
      ((safe_emitReturn (s :=
              ⟨⟨ctPub (q.p.scope c.fn c.conv) q.p.dest, q.p.a₃, q.p.a₄⟩, q.p.scope c.fn c.conv⟩)
              (post := fun _ => False) (fn_body_epilogue_emitOk q) q.pok.retOk).sound
          hag hR₁ q.hok₁.notOutOfFuel q.hok₁.notStuck hR₂ q.hok₂.notOutOfFuel q.hok₂.notStuck).1

/-- Body `SameLeak` composes with the `emitReturn` epilogue or early `ret` exit. -/
private theorem fn_body_ret_sameLeak {c : LowerCtFn} {call : LowerCtCall} (hc : c.Ok)
    (q : BodyStageIn c call) (bo : BodyExecOut c call q) :
    SameLeak c.lctx₁ c.lctx₂ (seqs [q.p.bodyCode, q.p.ret]) q.fst₂₁ q.fst₂₂ := by
  have hlock :=
    LabelSound.lock (s :=
      ⟨⟨⟨c.lctx₁.labels, c.own.resTree.at q.inst'⟩, c.env, .w64, c.o₁, c.o₂⟩, c.fn.body,
        LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at q.inst')), q.chkOut,
        ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩,
        ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩, q.out₁, q.out₂⟩)
      (ctCheck_implies_check' q.hbody_chk) bo.srel
      ⟨hc.ctPrem.envOk, LabelSound.externs_noninterfere .w64 c.lctx₁.labels, hc.hagree, bo.fnTyped₁,
        bo.fnTyped₂, fun sym sg m own' inst'' hown => hc.ctPrem.callees sym sg m own' hown inst'',
        q.hm₁.evalBody, q.hm₂.evalBody⟩
  have hsig_same := hlock.agree (ctCheck_exit_false' q.hbody_chk)
  obtain ⟨_, sigResult₁⟩ := q.hm₁.hasResult
  cases ho₁ : q.out₁ with
  | mk sig₁ st₁' =>
    cases ho₂ : q.out₂ with
    | mk sig₂ st₂' =>
      rw [ho₁, ho₂] at hsig_same
      rw [ho₁] at sigResult₁
      cases sig₁ with
      | normal v₁ =>
        cases sig₂ with
        | normal v₂ => exact fn_body_normal_epilogue q bo ho₁ ho₂
        | _ => simp [LabelSound.Agree] at hsig_same
      | brk
      | cont => simp [Signal.result] at sigResult₁
      | ret v₁ =>
        cases sig₂ with
        | ret v₂ =>
          have fin₁ := bo.fin₁
          have fin₂ := bo.fin₂
          rw [ho₁] at fin₁
          rw [ho₂] at fin₂
          have hret₁ : ∃ vs m, Flat.exec c.lctx₁.ctx bo.fB₁ q.p.bodyCode q.fst₂₁ = .ret vs m := by
            cases h : Flat.exec (c.entry₁ call).run.flat bo.fB₁ q.p.bodyCode q.fst₂₁ with
            | ret vs m => exact ⟨vs, m, h⟩
            | _ =>
              rw [h] at fin₁
              simp [Finish] at fin₁
          have hret₂ : ∃ vs m, Flat.exec c.lctx₂.ctx bo.fB₂ q.p.bodyCode q.fst₂₂ = .ret vs m := by
            cases h : Flat.exec (c.entry₂ call).run.flat bo.fB₂ q.p.bodyCode q.fst₂₂ with
            | ret vs m => exact ⟨vs, m, h⟩
            | _ =>
              rw [h] at fin₂
              simp [Finish] at fin₂
          obtain ⟨_, _, hx₁⟩ := hret₁
          obtain ⟨_, _, hx₂⟩ := hret₂
          exact
            SameLeak.seq_stop ⟨⟨bo.fB₁, ⟨.inr ⟨_, _, hx₁⟩⟩⟩, ⟨bo.fB₂, ⟨.inr ⟨_, _, hx₂⟩⟩⟩⟩
              bo.hsl_body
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
    entry_before (e := e₁)
      ⟨q.p, tyB, q.en₁, q.fst₂₁, hc.prem₁, hc.convOk, hcall.view₁, q.hm₁.entry, q.pok, q.fitsB,
        typed, tyIs, borrowOk, q.pre.pt, q.pre.pw, q.pre.inv₁, q.pre.dest₁⟩
  have before₂ :=
    entry_before (e := e₂)
      ⟨q.p, tyB, q.en₂, q.fst₂₂, hc.prem₂, hc.convOk, hcall.view₂, q.hm₂.entry, q.pok, q.fitsB,
        typed, tyIs, borrowOk, q.pre.pt, q.pre.pw, q.pre.inv₂, q.pre.dest₂⟩
  let cells := LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at q.inst'))
  have srel :
    LabelSound.Rel ⟨c.lctx₁.labels, cells⟩
      ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩
      ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩ := by
    simpa [FnLabels.at, cells] using
      LabelSound.start_rel (s :=
        ⟨c.lctx₁.labels, c.fn.sig.params, (c.own.at q.inst').params, call.args₁, call.args₂, q.en₁,
          q.en₂, call.w₁, call.w₂⟩)
        ⟨by simp [FnLabels.at, q.ptlen], q.hpub,
          ShapeAgree.congr (LabelSound.slicesFit_iff q.hslices) q.hshape,
          hcall.fit₁.mem fun _ _ h => h.refFree, hcall.fit₂.mem fun _ _ h => h.refFree, q.hm₁.entry,
          q.hm₂.entry, hcall.trace⟩
  have htyp₁ := fn_body_visits_typed (c := c) (o := c.o₁) (w := call.w₁) hc hcall.fit₁ q.hm₁.entry
  have htyp₂ := fn_body_visits_typed (c := c) (o := c.o₂) (w := call.w₂) hc hcall.fit₂ q.hm₂.entry
  let pe : PairEnv := ⟨⟨e₁.run, e₂.run, c.lctx₁, c.lctx₂⟩, c.env, c.o₁, c.o₂⟩
  have ⟨_, sl_body⟩ :=
    lowerExp_sameLeak (pe := pe) c.fn.body
      ⟨c.own.resTree.at q.inst', cells, q.chkOut, low, chk,
        ⟨q.en₁.params.reverse ++ q.en₁.targets.reverse, call.w₁, 0⟩,
        ⟨q.en₂.params.reverse ++ q.en₂.targets.reverse, call.w₂, 0⟩, q.fst₂₁, q.fst₂₂, q.out₁,
        q.out₂⟩
      ⟨⟨before₁.inv, before₂.inv, srel,
          entryCells_ref_val_eq ⟨c.fn.sig.params, call.args₁, call.args₂⟩
            (c.own.paramTreesList.map (·.at q.inst'))
            ⟨by simp [q.ptlen], ShapeAgree.congr (LabelSound.slicesFit_iff q.hslices) q.hshape,
              q.hm₁.entry, q.hm₂.entry⟩,
          hc.hsl, rfl, rfl, before₁.inv.dataAddr.trans before₂.inv.dataAddr.symm, q.hhidden,
          q.htargets, rfl⟩,
        ⟨rfl, rfl, hc.ctPrem.envOk, LabelSound.externs_noninterfere .w64 c.lctx₁.labels, hc.hagree,
          hc.fcallees, fun sym sg m own' inst'' hown =>
          hc.ctPrem.callees sym sg m own' hown inst''⟩,
        ⟨before₁, q.hm₁.evalBody, htyp₁⟩, ⟨before₂, q.hm₂.evalBody, htyp₂⟩, q.hbody_chk, q.hlow_at,
        q.pre.hdStart, q.pre.hnc⟩
  obtain ⟨fB₁, fin₁⟩ :=
    Lower.Sim.expSim .w64 c.fn.body e₁.run low chk _ q.fst₂₁ q.out₁ before₁ q.hm₁.evalBody
  obtain ⟨fB₂, fin₂⟩ :=
    Lower.Sim.expSim .w64 c.fn.body e₂.run low chk _ q.fst₂₂ q.out₂ before₂ q.hm₂.evalBody
  exact fn_body_ret_sameLeak hc q ⟨tyB, fB₁, fB₂, srel, htyp₁, htyp₂, fin₁, fin₂, sl_body⟩

/-- Statement-level leakage and `ExecOk` extracted from one valid entry call. -/
private theorem entry_leak_ok {e : Lower.Sim.Entry .w64} {lctx : Flat.LeakCtx 64} {fuel tr}
    (ok : e.Ok) (hpar : e.flatFn.params = e.conv.argWords)
    (hlk :
      Flat.Fn.leak lctx e.flatFn fuel e.dataAddr e.world (e.words.map (BitVec.ofNat 64)) e.mem =
        some tr) :
    Flat.Stmt.leak lctx fuel e.flatFn.body e.start = some tr ∧
      ExecOk lctx.ctx fuel e.flatFn.body e.start :=
  leakTrace_of_fnLeak
    ⟨lctx, e.flatFn, fuel, e.dataAddr, e.world, e.words, e.mem, tr,
      (List.length_map _).trans (ok.parts.1.trans hpar.symm),
      enterFrame_of_free e.mem e.dataAddr e.flatFn.dataBytes fun a lo hi =>
        ok.free a (ok.block a lo hi),
      hlk⟩

/-- Intermediate allocator states in `LowerFnPieces` fit inside `c.flatFn.dataBytes`. -/
private theorem lowerFn_stage_fits {c : LowerCtFn} {p : LowerFnPieces}
    (pok : p.Ok c.fn c.flatFn c.conv) :
    p.a₁.dataMax ≤ c.flatFn.dataBytes ∧
      p.a₂.dataMax ≤ c.flatFn.dataBytes ∧ p.a₃.dataMax ≤ c.flatFn.dataBytes := by
  have g₁ :=
    grows_lowerParams .w64 c.fn.body c.fn.sig.params c.conv.params
      (match c.conv.result with
      | .hidden _ => 1
      | _ => 0)
      c.fn.sig.params.length { nextSlot := c.conv.argWords } p.params p.a₁ pok.paramsOk
  have g₂ := grows_tempFor' pok.tempOk
  have g₃ := grows_lowerExp' pok.bodyOk
  have g₄ := grows_emitReturn' pok.retOk
  have fitsAt : ∀ a, Alloc.Grows a p.a₄ → a.dataMax ≤ c.flatFn.dataBytes := fun a g => by
    have al := (g₁.trans (g₂.trans (g₃.trans g₄))).align
    rw [pok.hbytes]
    exact
      Nat.le_trans g.size
        (Layout.roundUp_ge _ _
          (by
            simp only at al
            omega))
  exact ⟨fitsAt _ (g₂.trans (g₃.trans g₄)), fitsAt _ (g₃.trans g₄), fitsAt _ g₄⟩

/-- Lowering a constant-time checked function to Flat preserves leakage noninterference. The proof
specializes the label checks to `call.inst`, steps both entry frames through the parameter-copy and
result-home prologue via `entry_preamble`, runs `lowerFn_body_stage` on `[bodyCode, ret]`, and
extracts `call.tr₁ = call.tr₂` from the resulting `SameLeak` trace equality. -/
public theorem lowerFn_ct_sound (c : LowerCtFn) (call : LowerCtCall) (hc : c.Ok)
    (hcall : call.Ok c) : call.tr₁ = call.tr₂ := by
  -- Specialize polymorphic label checks to a finite instantiation of `call.inst`.
  have hinst := ct_inst_congr c hc call.inst
  have hpub := hcall.pub
  have hshape := hcall.shape
  rw [hinst.atCongr] at hpub hshape
  obtain ⟨chkOut, hbody_chk⟩ := hinst.bodyChk
  have hlow_at := hinst.bodyLow
  generalize (fun v => ((List.range c.own.vars).map call.inst).getD v false) =
    inst' at hpub hshape hbody_chk hlow_at
  -- Unpack lowered function pieces, Core meanings, entry validity, and stack-size bounds.
  obtain ⟨p, pok⟩ := unpack_lowerFn hc.convOk hc.lowered
  obtain ⟨en₁, out₁, hm₁⟩ := unpack_meaning hcall.m₁
  obtain ⟨en₂, out₂, hm₂⟩ := unpack_meaning hcall.m₂
  have ok₁ : (c.entry₁ call).Ok :=
    ⟨hc.prem₁.sameWidth, hc.convOk, hcall.small₁, hcall.view₁, hcall.freeOk₁, hc.prem₁.placed.2.1,
      hc.prem₁.placed.2.2⟩
  have ok₂ : (c.entry₂ call).Ok :=
    ⟨hc.prem₂.sameWidth, hc.convOk, hcall.small₂, hcall.view₂, hcall.freeOk₂, hc.prem₂.placed.2.1,
      hc.prem₂.placed.2.2⟩
  obtain ⟨fits₁, fits₂, fits₃⟩ := lowerFn_stage_fits pok
  -- Step both calls through the prologue and extract statement-level leakage witnesses.
  obtain ⟨hhidden, htargets⟩ := fn_hidden_targets_eq hcall ⟨ok₁, ok₂, hinst.slicesOk, hshape⟩
  obtain ⟨fst₂₁, fst₂₂, pre⟩ :=
    entry_preamble (c := c) (call := call)
      ⟨p, en₁, en₂, ok₁, ok₂, hm₁.entry, hm₂.entry, pok, fits₁, fits₂⟩
  obtain ⟨lkStmt₁, hok₁⟩ := entry_leak_ok (e := c.entry₁ call) ok₁ pok.hparams hcall.lk₁
  obtain ⟨lkStmt₂, hok₂⟩ := entry_leak_ok (e := c.entry₂ call) ok₂ pok.hparams hcall.lk₂
  obtain ⟨hs₁, hs₂⟩ := pre.step hok₁ hok₂
  obtain ⟨fE₁, hbe₁⟩ := hs₁
  obtain ⟨fE₂, hbe₂⟩ := hs₂
  -- Combine body-and-epilogue `SameLeak` with the prologue wrapper to equate both traces.
  let stage : BodyStageIn c call :=
    { inst' := inst', p := p, en₁ := en₁, en₂ := en₂, out₁ := out₁, out₂ := out₂, fst₂₁ := fst₂₁,
      fst₂₂ := fst₂₂, chkOut := chkOut, fE₁ := fE₁, fE₂ := fE₂, pok := pok, hm₁ := hm₁, hm₂ := hm₂,
      pre := pre, ptlen := hinst.ptLen, hslices := hinst.slicesOk, hpub := hpub, hshape := hshape,
      hbody_chk := hbody_chk, hlow_at := hlow_at, hhidden := hhidden, htargets := htargets,
      fitsB := fits₃, hok₁ := hbe₁, hok₂ := hbe₂ }
  have htr :=
    (pre.wrap (lowerFn_body_stage hc hcall stage)).leak_eq (f₁ := call.fuel₁) (f₂ := call.fuel₂)
      (Option.isSome_iff_exists.2 ⟨_, lkStmt₁⟩) (Option.isSome_iff_exists.2 ⟨_, lkStmt₂⟩)
  exact Option.some.inj ((lkStmt₁.symm.trans htr).trans lkStmt₂)

end Millipede.LowerCt
