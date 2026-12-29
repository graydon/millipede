module

public import Millipede.Compile.LowerCtExpr

/-!
# Constant-time lowering soundness for Core functions

Proves `lowerFn_ct_sound`: if a function passes Core's constant-time checks (`CtPremises` and
`ctLowerFnOk`), lowering it with `lowerFn .w64` preserves constant-time leakage noninterference
at the Flat level.

## Theorem map

* **Public theorem bundles**: `LowerCtFn`, `LowerCtFn.Ok`, `LowerCtCall`, `LowerCtCall.Ok`,
  `lowerFn_ct_sound`.
* **Entry-frame and instantiation lemmas**: `enterFrame_of_free`, `leakTrace_of_fnLeak`,
  `ct_inst_congr`, `targetCells_eq_of_shapeAgree`, `entryCells_ref_val_eq`,
  `argsView_spans_length`, `fn_hidden_targets_eq`.
* **Function prologue and epilogue**: `entry_init_dest`, `entry_preamble`, `entry_before`,
  `fn_body_ret_sameLeak`, `unpack_lowerFn`, `unpack_meaning`.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Lower Millipede.Lower.Sim
open Millipede.LabelCheck Millipede.LabelSound Millipede.Core.Noninterference Millipede.CtSound

/-! ## Entry-frame, instantiation, and entry-cell helpers -/

/-- When every byte in `[dataAddr, dataAddr + dataBytes)` is free in `mem`, `enterFrame` succeeds
and prepends the new frame region. -/
private theorem enterFrame_of_free (mem : Memory) (dataAddr dataBytes : Nat)
    (hfree : ∀ a, dataAddr ≤ a → a < dataAddr + dataBytes →
      (mem.regions.any fun r => r.contains a) = false) :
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
  have hfa := (List.any_eq_false.1 (hfree (max dataAddr r.base) (Nat.le_max_left _ _)
    (Nat.max_lt.mpr ⟨by omega, hbad.2⟩))) r hr
  simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at hfa
  omega

/-- Unpack a successful `Flat.Fn.leak` into statement-level leakage and non-failing execution. -/
private theorem leakTrace_of_fnLeak {lctx : Flat.LeakCtx 64} {flatFn : Flat.Fn} :
    ∀ {fuel dataAddr w} {words : List Nat} {mem tr},
      (words.map (BitVec.ofNat 64)).length = flatFn.params →
      enterFrame mem dataAddr flatFn.dataBytes =
        some { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions } →
      Flat.Fn.leak lctx flatFn fuel dataAddr w (words.map (BitVec.ofNat 64)) mem = some tr →
      let st : Flat.State 64 :=
        ⟨Flat.Frame.entry (words.map (BitVec.ofNat 64)) dataAddr,
          { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions }, w, 0⟩
      Flat.Stmt.leak lctx fuel flatFn.body st = some tr ∧
        Flat.exec lctx.ctx fuel flatFn.body st ≠ .outOfFuel ∧
        Flat.exec lctx.ctx fuel flatFn.body st ≠ .stuck := by
  intro fuel dataAddr w words mem tr hparams henter hlk
  simp only [Flat.Fn.leak, hparams, ne_eq, not_true_eq_false, ↓reduceIte, henter] at hlk
  cases hex : Flat.exec lctx.ctx fuel flatFn.body _ <;>
    cases hst : Flat.Stmt.leak lctx fuel flatFn.body _ <;>
    rw [hex, hst] at hlk <;> simp only [reduceCtorEq] at hlk
  all_goals exact ⟨by simp_all, by simp [hex], by simp [hex]⟩

/-- Instantiated constant-time check evidence at the finite vector `iv` representing `inst`.
This is proof-only evidence returned by `ct_inst_congr`. -/
private structure InstChecked (labels : Callee → Option FnLabels) (f : Core.Fn) (own : FnLabels)
    (inst : Nat → Bool) : Prop where
  /-- `own.at inst` equals `own.at` on the finite instantiation table -/
  atCongr : own.at inst = own.at (fun v => ((List.range own.vars).map inst).getD v false)
  /-- parameter tree list matches `f.sig.params` length -/
  ptLen : own.paramTreesList.length = f.sig.params.length
  /-- slice bitmap fits `f.sig.params` -/
  slicesOk : slicesFit own.slices f.sig.params = true
  /-- `ctCheck` succeeds on `f.body` at the instantiated labels -/
  bodyChk : ∃ out, ctCheck ⟨labels, own.resTree.at (fun v => ((List.range own.vars).map inst).getD v false)⟩
    (LabelCheck.entryCells f.sig.params
      (own.paramTreesList.map (·.at (fun v => ((List.range own.vars).map inst).getD v false))))
    false f.body = .ok out
  /-- `ctLowerOk` holds on `f.body` at the instantiated labels -/
  bodyLow : ctLowerOk ⟨labels, own.resTree.at (fun v => ((List.range own.vars).map inst).getD v false)⟩
    (LabelCheck.entryCells f.sig.params
      (own.paramTreesList.map (·.at (fun v => ((List.range own.vars).map inst).getD v false))))
    false f.body = true

/-- Project `CtPremises` and `ctLowerFnOk` to any label variable instantiation `inst`. -/
private theorem ct_inst_congr {labels : Callee → Option FnLabels} {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace} :
    ∀ {f : Core.Fn} {own : FnLabels},
      CtPremises labels env fnLeak f own → ctLowerFnOk labels f own = true →
      ∀ inst : Nat → Bool, InstChecked labels f own inst := by
  intro f own ctPrem ctLow inst
  have hctOk := ctPrem.ctOk
  dsimp only [CtSound.ctFnOk] at hctOk
  split at hctOk
  · cases hctOk
  rename_i closed
  have forM_ok : ∀ {ε : Type} {xs : List (List Bool)} {fn : List Bool → Except ε Unit},
      xs.forM fn = .ok () → ∀ x ∈ xs, fn x = .ok () := fun {ε} xs fn => by
    induction xs with
    | nil => simp
    | cons _ _ ih =>
      intro h x hx
      obtain ⟨_, hu, h⟩ := Borrow.NoAlias.bind_eq_ok h
      exact (List.mem_cons.mp hx).elim
        (fun heq => by
          rw [heq]
          exact hu)
        (ih h _)
  have mem_inst : ∀ l : List Bool, l ∈ instantiations l.length := fun l => by
    induction l with
    | nil => simp [instantiations]
    | cons b _ ih => exact List.mem_flatMap.2 ⟨_, ih, by cases b <;> simp⟩
  have hmem : (List.range own.vars).map inst ∈ instantiations own.vars := by
    simpa using mem_inst ((List.range own.vars).map inst)
  have hctAt := forM_ok hctOk _ hmem
  dsimp only [ctFnAt] at hctAt
  repeat' split at hctAt <;> try exact (by cases hctAt)
  obtain ⟨out, ho, hctAt⟩ := Borrow.NoAlias.bind_eq_ok hctAt
  split at hctAt
  · cases hctAt
  exact ⟨FnLabels.at_congr (by simpa using closed) fun v hv => by simp [hv], by simp_all,
    by simp_all, ⟨out, ho⟩, List.all_eq_true.1 ctLow _ hmem⟩

/-- Shape-agreeing passed arguments build identical reference target cells in `Lower.Sim`. -/
private theorem targetCells_eq_of_shapeAgree :
    ∀ (tys : List Ty) (vals₁ vals₂ : List Val) (spans : List Span),
      TypeSound.Each TypeSound.PassedFits tys vals₁ →
      TypeSound.Each TypeSound.PassedFits tys vals₂ →
      ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
      Lower.Sim.targetCells tys vals₁ spans = Lower.Sim.targetCells tys vals₂ spans
  | [], [], [], _, _, _, _ => rfl
  | ty :: tys, v₁ :: vs₁, v₂ :: vs₂, spans, hf₁, hf₂, hsa => by
    have ht : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ :=
      fun k e₁ e₂ hk => hsa (k + 1) e₁ e₂ (by simpa using hk)
    have ih := targetCells_eq_of_shapeAgree tys vs₁ vs₂
    cases ty with
    | ref _ _ => cases spans <;> simp [Lower.Sim.targetCells, ih _ hf₁.2 hf₂.2 ht]
    | slice _ _ =>
      cases spans with
      | nil => simp [Lower.Sim.targetCells, ih [] hf₁.2 hf₂.2 ht]
      | cons _ sps =>
        obtain ⟨e₁, rfl, -⟩ := hf₁.1
        obtain ⟨e₂, rfl, -⟩ := hf₂.1
        simp [Lower.Sim.targetCells, hsa 0 e₁ e₂ (by simp [Inline.isSlice]) rfl rfl,
          ih sps hf₁.2 hf₂.2 ht]
    | _ => exact ih spans hf₁.2 hf₂.2 ht
  | _ :: _, [], _, _, h, _, _ | [], _ :: _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, h, _ | [], [], _ :: _, _, _, h, _ => by cases h

/-- Shape-agreeing passed arguments produce identical by-ref parameter cells in `Core.entryCells`. -/
private theorem entryCells_params_ref_eq :
    ∀ (tys : List Ty) (vals₁ vals₂ : List Val) (next : Nat) (en₁ en₂ : EntryCells),
      ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
      Core.entryCells tys vals₁ next = some en₁ → Core.entryCells tys vals₂ next = some en₂ →
      en₁.params.length = tys.length ∧ en₂.params.length = tys.length ∧
        ∀ i : Nat, (tys[i]?.map Ty.isByRef).getD false = true → en₁.params[i]? = en₂.params[i]?
  | [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [Core.entryCells, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, rfl, fun _ hi => by simp at hi⟩
  | ty :: tys, v₁ :: vs₁, v₂ :: vs₂, next, _, _, hsa, h₁, h₂ => by
    have ht : ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ :=
      fun k e₁ e₂ hk => hsa (k + 1) e₁ e₂ (by simpa using hk)
    cases ty with
    | slice _ _ =>
      cases v₁ <;> simp only [Core.entryCells, reduceCtorEq] at h₁
      cases v₂ <;> simp only [Core.entryCells, reduceCtorEq] at h₂
      obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
      obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
      obtain ⟨lp₁, lp₂, ih⟩ := entryCells_params_ref_eq tys vs₁ vs₂ (next + 1) l₁ l₂ ht hl₁ hl₂
      exact ⟨by simp [lp₁], by simp [lp₂], fun i hi => by
        cases i with
        | zero => simp [hsa 0 _ _ (by simp [Inline.isSlice]) rfl rfl]
        | succ j => exact ih j (by simpa using hi)⟩
    | _ =>
      obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₁)
      obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [Core.entryCells] using h₂)
      obtain ⟨lp₁, lp₂, ih⟩ := entryCells_params_ref_eq tys vs₁ vs₂ _ l₁ l₂ ht hl₁ hl₂
      exact ⟨by simp [lp₁], by simp [lp₂], fun i hi => by
        cases i with
        | zero => simp [Ty.isByRef] at hi ⊢
        | succ j => exact ih j (by simpa using hi)⟩
  | _ :: _, [], _, _, _, _, _, h, _ | [], _ :: _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, _, _, _, h | [], [], _ :: _, _, _, _, _, _, h => by
    simp [Core.entryCells] at h

/-- Entry states built from shape-agreeing arguments satisfy `RefAgree`. -/
private theorem entryCells_ref_val_eq {w₁ w₂ : World} (tys : List Ty) (secret : List LabelTree) :
    ∀ (args₁ args₂ : List Val) (en₁ en₂ : EntryCells),
      secret.length = tys.length → ShapeAgree (tys.map Inline.isSlice) args₁ args₂ →
      Core.entryCells tys args₁ 0 = some en₁ → Core.entryCells tys args₂ 0 = some en₂ →
      RefAgree (LabelCheck.entryCells tys secret)
        ⟨en₁.params.reverse ++ en₁.targets.reverse, w₁, 0⟩
        ⟨en₂.params.reverse ++ en₂.targets.reverse, w₂, 0⟩ := by
  intro args₁ args₂ en₁ en₂ hlen hsa h₁ h₂ i c hc href
  obtain ⟨lp₁, lp₂, hpar⟩ := entryCells_params_ref_eq tys args₁ args₂ 0 en₁ en₂ hsa h₁ h₂
  have hpc : ((tys.zip secret).map fun p => (⟨p.2, p.1.isByRef⟩ : LabelCheck.Cell)).length =
      tys.length := by simp [hlen]
  by_cases hlt : i < tys.length
  · have hrev : tys.length - 1 - i < tys.length := by omega
    have hpc_rev : i < ((tys.zip secret).map fun p => (⟨p.2, p.1.isByRef⟩ : LabelCheck.Cell)).length := by
      rw [hpc]
      exact hlt
    have hzip : tys.length - 1 - i < (tys.zip secret).length := by
      simp [hlen]
      exact hrev
    rw [List.getElem?_append_left (by simp [lp₁, hlt]), List.getElem?_append_left (by simp [lp₂, hlt]),
      List.getElem?_reverse (by omega), List.getElem?_reverse (by omega), lp₁, lp₂]
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_left (by simp [hpc, hlt]),
      List.getElem?_reverse hpc_rev, hpc, List.getElem?_map,
      List.getElem?_eq_getElem hzip, List.getElem_zip] at hc
    cases hc
    exact hpar (tys.length - 1 - i) (by
      simp [hrev]
      exact href)
  · exfalso
    have hge : ((tys.zip secret).map fun p => (⟨p.2, p.1.isByRef⟩ : LabelCheck.Cell)).length ≤ i := by
      rw [hpc]
      omega
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_right (by simpa using hge)] at hc
    obtain ⟨pair, _, hcell⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hc))
    cases hcell
    simp at href

/-- Two valid `argsView`s for the same `ParamClass` and `Ty` lists have the same number of spans. -/
private theorem argsView_spans_length (width : Width) (mem₁ mem₂ : Memory) :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals₁ vals₂ : List Val) (w₁ w₂ : List Nat),
      (Lower.argsView width mem₁ classes tys vals₁ w₁).represents = true →
      (Lower.argsView width mem₂ classes tys vals₂ w₂).represents = true →
      (Lower.argsView width mem₁ classes tys vals₁ w₁).spans.length =
        (Lower.argsView width mem₂ classes tys vals₂ w₂).spans.length
  | [], [], [], [], w₁, w₂, h₁, h₂ => by
    cases w₁ <;> cases w₂ <;>
      first | rfl | (simp [Lower.argsView] at h₁) | (simp [Lower.argsView] at h₂)
  | cls :: cs, ty :: tys, v₁ :: vs₁, v₂ :: vs₂, w₁, w₂, h₁, h₂ => by
    have pLen : ∀ (mem : Memory) v w, (Lower.paramView width mem cls ty v w).represents = true →
        (Lower.paramView width mem cls ty v w).span.toList.length =
          match cls with | .ref | .slice => 1 | _ => 0 := fun _ v w hr => by
      cases cls with
      | none => rcases w with _ | _ <;> simp_all [Lower.paramView]
      | word _ =>
        rcases w with _ | ⟨_, _ | _⟩ <;> simp only [Lower.paramView] at hr ⊢ <;> try cases hr
        cases ty <;> first | rfl | (split at hr <;> simp_all)
      | wide =>
        rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp only [Lower.paramView] at hr ⊢ <;> try cases hr
        cases ty <;> first | rfl | (split at hr <;> simp_all)
      | ref =>
        rcases w with _ | ⟨_, _ | _⟩ <;> try cases ty
        all_goals simp only [Lower.paramView] at hr ⊢
        all_goals first | cases hr | rfl | (split at hr <;> simp_all)
      | slice =>
        rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try cases ty
        all_goals try cases v
        all_goals simp only [Lower.paramView] at hr ⊢
        all_goals first | cases hr | rfl | (split at hr <;> simp_all)
    simp only [Lower.argsView, Bool.and_eq_true] at h₁ h₂
    simp only [Lower.argsView, List.length_append,
      (pLen mem₁ v₁ _ h₁.1).trans (pLen mem₂ v₂ _ h₂.1).symm]
    congr 1
    exact argsView_spans_length width mem₁ mem₂ cs tys vs₁ vs₂ _ _ h₁.2 h₂.2
  | [], _ :: _, _, _, _, _, h, _ | _ :: _, [], _, _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, _, h, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h => by
    simp [Lower.argsView] at h

/-! ## Function prologue, body epilogue, and unpacking helpers -/

/-- Zero-initialization code emitted by `lowerFn` for a function's result destination. -/
private def entryInitCode : Dest → Flat.Stmt
  | .slot n => .mov n (.imm 0)
  | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
  | _ => .skip

/-- Result of running `entryInitCode dest` across both runs. This is proof-only evidence returned
by `entry_init_dest`. -/
private structure EntryInitOut (e₁ e₂ : Lower.Sim.Entry .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (scope : Lower.Scope) (a₁ a₂ : Alloc) (dest : Dest) (ty : Ty)
    (fstQ₁ fstQ₂ fst₂₁ fst₂₂ : Flat.State 64) : Prop where
  /-- first run modifies only fresh slots above `a₁` -/
  fresh₁ : OnlyFresh a₁ fstQ₁ fst₂₁
  /-- second run modifies only fresh slots above `a₁` -/
  fresh₂ : OnlyFresh a₁ fstQ₂ fst₂₂
  /-- first run executes `entryInitCode dest` to `fst₂₁` -/
  reach₁ : Reaches lctx₁.ctx (entryInitCode dest) fstQ₁ fst₂₁
  /-- second run executes `entryInitCode dest` to `fst₂₂` -/
  reach₂ : Reaches lctx₂.ctx (entryInitCode dest) fstQ₂ fst₂₂
  /-- `entryInitCode dest` emits identical leakage traces -/
  sameLeak : SameLeak lctx₁ lctx₂ (entryInitCode dest) fstQ₁ fstQ₂
  /-- destination still satisfies `DestAgree` -/
  destAgree : DestAgree a₂ dest fst₂₁ fst₂₂
  /-- destination remains `DestOk` in the first run -/
  destOk₁ : DestOk e₁.run scope a₂ fst₂₁ ty dest
  /-- destination remains `DestOk` in the second run -/
  destOk₂ : DestOk e₂.run scope a₂ fst₂₂ ty dest

/-- Zero-initializing the result destination is leakage-equivalent and preserves `DestOk`. -/
private theorem entry_init_dest {e₁ e₂ : Lower.Sim.Entry .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64} :
    ∀ {scope a₁ a₂ dest ty fstQ₁ fstQ₂}, (∀ n ∈ destSlots dest, a₁.nextSlot ≤ n) →
      DestOk e₁.run scope a₂ fstQ₁ ty dest → DestOk e₂.run scope a₂ fstQ₂ ty dest →
      DestAgree a₂ dest fstQ₁ fstQ₂ →
      ∃ fst₂₁ fst₂₂,
        EntryInitOut e₁ e₂ lctx₁ lctx₂ scope a₁ a₂ dest ty fstQ₁ fstQ₂ fst₂₁ fst₂₂ := by
  intro scope a₁ a₂ dest ty fstQ₁ fstQ₂ above d₁ d₂ hdQ
  cases dest with
  | slot n =>
    have hn := above n (by simp [destSlots])
    exact ⟨_, _, OnlyFresh.set hn (0 : Word 64), OnlyFresh.set hn 0, ⟨1, rfl⟩, ⟨1, rfl⟩,
      ⟨1, 1, [], rfl, rfl⟩, DestAgree.nonMem (by nofun) (by nofun),
      d₁.reframe (by simp [destReads]), d₂.reframe (by simp [destReads])⟩
  | pair n =>
    have of := fun fst => (OnlyFresh.set (fst := fst) (above n (by simp [destSlots])) (0 : Word 64)).trans
      (OnlyFresh.set (above (n + 1) (by simp [destSlots])) 0)
    exact ⟨_, _, of fstQ₁, of fstQ₂, Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩,
      Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩,
      SameLeak.mov_seq ⟨1, 1, [], rfl, rfl⟩, DestAgree.nonMem (by nofun) hdQ.2,
      d₁.reframe (by simp [destReads]), d₂.reframe (by simp [destReads])⟩
  | _ =>
    exact ⟨fstQ₁, fstQ₂, OnlyFresh.refl _ _, OnlyFresh.refl _ _, ⟨1, rfl⟩, ⟨1, rfl⟩,
      ⟨1, 1, [], rfl, rfl⟩, hdQ, d₁, d₂⟩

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
  /-- source operand/memory read by `emitReturn` -/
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
  paramsOk : lowerParams .w64 f.body f.sig.params conv.params
    (match conv.result with | .hidden _ => 1 | _ => 0) f.sig.params.length
    { nextSlot := conv.argWords } = .ok (p.params, p.a₁)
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

/-- Decompose `lowerFn .w64 f = .ok flatFn` into `LowerFnPieces` and `LowerFnPieces.Ok`. -/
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
  exact ⟨⟨params, a₁, a₂, a₃, a₄, tempCode, bodyCode, ret, dest, src⟩,
    h1.1, h2.1, h3.1, h4.1, rfl, rfl, rfl, rfl⟩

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

/-- Decompose `f.meaning ctx args w = some r` into `MeaningOut`. -/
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

/-- Paired result of executing the 3-stage prologue (`params.entry`, `tempCode`, `entryInitCode`).
This is proof-only evidence returned by `entry_preamble`. -/
private structure PreambleOut (e₁ e₂ : Lower.Sim.Entry .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (p : LowerFnPieces) (en₁ en₂ : EntryCells) (fst₂₁ fst₂₂ : Flat.State 64) : Prop where
  /-- lowered parameter types match `e₁.fn.sig.params` -/
  pt : p.params.vars.map (·.ty) = e₁.fn.sig.params
  /-- all lowered parameters are read-only -/
  pw : ∀ v ∈ p.params.vars, v.writable = false
  /-- `p.src` matches the result temporary `p.dest` -/
  srcIs : TempSrc .w64 e₁.fn.sig.result p.dest p.src
  /-- first run's post-prologue `Inv` at `p.a₂` -/
  inv₁ : Inv e₁.run (p.scope e₁.fn e₁.conv) p.a₂
    ⟨en₁.params.reverse ++ en₁.targets.reverse, e₁.world, 0⟩ fst₂₁
  /-- second run's post-prologue `Inv` at `p.a₂` -/
  inv₂ : Inv e₂.run (p.scope e₁.fn e₁.conv) p.a₂
    ⟨en₂.params.reverse ++ en₂.targets.reverse, e₂.world, 0⟩ fst₂₂
  /-- first run's `DestOk` for `p.dest` -/
  dest₁ : DestOk e₁.run (p.scope e₁.fn e₁.conv) p.a₂ fst₂₁ e₁.fn.sig.result p.dest
  /-- second run's `DestOk` for `p.dest` -/
  dest₂ : DestOk e₂.run (p.scope e₁.fn e₁.conv) p.a₂ fst₂₂ e₁.fn.sig.result p.dest
  /-- `p.dest` satisfies `DestAgree` before running the body -/
  hdStart : DestAgree p.a₂ p.dest fst₂₁ fst₂₂
  /-- `p.dest` does not alias any live cell slot -/
  hnc : DestNotCell ⟨e₁.run, e₂.run, lctx₁, lctx₂⟩ (p.scope e₁.fn e₁.conv) p.dest
  /-- strip the 3-stage prologue from non-failing `Flat.exec` runs on `e₁.flatFn.body` -/
  step : ∀ {fE₁ fE₂ : Nat} {oE₁ oE₂ : Flat.Outcome 64},
    Flat.exec lctx₁.ctx fE₁ e₁.flatFn.body e₁.start = oE₁ →
    oE₁ ≠ .outOfFuel → oE₁ ≠ .stuck →
    Flat.exec lctx₂.ctx fE₂ e₁.flatFn.body e₂.start = oE₂ →
    oE₂ ≠ .outOfFuel → oE₂ ≠ .stuck →
    (∃ f₁, Flat.exec lctx₁.ctx f₁ (seqs [p.bodyCode, p.ret]) fst₂₁ = oE₁) ∧
    (∃ f₂, Flat.exec lctx₂.ctx f₂ (seqs [p.bodyCode, p.ret]) fst₂₂ = oE₂)
  /-- prepend the 3-stage prologue to a `SameLeak` proof on `[bodyCode, ret]` -/
  wrap : SameLeak lctx₁ lctx₂ (seqs [p.bodyCode, p.ret]) fst₂₁ fst₂₂ →
    SameLeak lctx₁ lctx₂ e₁.flatFn.body e₁.start e₂.start

/-- Strip three normal-reaching statements from a non-failing `Flat.exec` on a 5-stage `seqs`. -/
private theorem exec_seq3_not_stuck {ctx : Flat.Ctx 64} {s₁ s₂ s₃ s₄ s₅ : Flat.Stmt} :
    ∀ {f a b c d o},
      Flat.exec ctx f (seqs [s₁, s₂, s₃, s₄, s₅]) a = o → o ≠ .outOfFuel → o ≠ .stuck →
      Reaches ctx s₁ a b → Reaches ctx s₂ b c → Reaches ctx s₃ c d →
      ∃ f', Flat.exec ctx f' (seqs [s₄, s₅]) d = o := by
  intro f a b c d o he hne hns r₁ r₂ r₃
  obtain ⟨_, he⟩ := exec_seq_not_stuck he hne hns r₁
  obtain ⟨_, he⟩ := exec_seq_not_stuck he hne hns r₂
  exact exec_seq_not_stuck he hne hns r₃

/-- A destination whose slots lie at or above `a₁.nextSlot` aliases no live cell in `inv₁`/`inv₂`. -/
private theorem destNotCell_of_above {pr : PairRuns} {scope : Lower.Scope} {a₁ : Alloc} :
    ∀ {st₁ st₂ fst₁ fst₂ dest}, Inv pr.run₁ scope a₁ st₁ fst₁ → Inv pr.run₂ scope a₁ st₂ fst₂ →
      (∀ n ∈ destSlots dest, a₁.nextSlot ≤ n) → DestNotCell pr scope dest := by
  intro st₁ st₂ fst₁ fst₂ dest inv₁ inv₂ above a _ hd
  exact ⟨fun c hc hm => by
      have := (inv₁.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, hm⟩)).1
      have := above a (by simp [destSlots, hd])
      omega,
    fun c hc hm => by
      have := (inv₂.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, hm⟩)).1
      have := above a (by simp [destSlots, hd])
      omega⟩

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
  /-- Core environments agree across both oracles -/
  henv : c.env c.o₁ = c.env c.o₂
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
  lk₁ : Flat.Fn.leak c.lctx₁ c.flatFn call.fuel₁ c.dataAddr call.w₁
    (call.words₁.map (BitVec.ofNat 64)) call.mem₁ = some call.tr₁
  /-- second Flat leakage evaluation produces `call.tr₂` -/
  lk₂ : Flat.Fn.leak c.lctx₂ c.flatFn call.fuel₂ c.dataAddr call.w₂
    (call.words₂.map (BitVec.ofNat 64)) call.mem₂ = some call.tr₂

/-- First simulation entry constructed from `LowerCtFn` and `LowerCtCall`. -/
private abbrev LowerCtFn.entry₁ (c : LowerCtFn) (call : LowerCtCall) : Lower.Sim.Entry .w64 :=
  ⟨⟨.w64, c.env c.o₁, c.o₁⟩, c.lctx₁.ctx, c.fn, c.flatFn,
    c.dataAddr, c.free, c.conv, call.args₁, call.w₁, call.words₁, call.mem₁⟩

/-- Second simulation entry constructed from `LowerCtFn` and `LowerCtCall`. -/
private abbrev LowerCtFn.entry₂ (c : LowerCtFn) (call : LowerCtCall) : Lower.Sim.Entry .w64 :=
  ⟨⟨.w64, c.env c.o₂, c.o₂⟩, c.lctx₂.ctx, c.fn, c.flatFn,
    c.dataAddr, c.free, c.conv, call.args₂, call.w₂, call.words₂, call.mem₂⟩

/-- Execute the 3-stage function prologue across both runs and bundle all post-prologue facts
into `PreambleOut`. -/
private theorem entry_preamble (c : LowerCtFn) (call : LowerCtCall) :
    ∀ {p : LowerFnPieces} {en₁ en₂ : EntryCells},
      (c.entry₁ call).Ok → (c.entry₂ call).Ok →
      Core.entryCells c.fn.sig.params call.args₁ 0 = some en₁ →
      Core.entryCells c.fn.sig.params call.args₂ 0 = some en₂ →
      p.Ok c.fn c.flatFn c.conv →
      p.a₁.dataMax ≤ c.flatFn.dataBytes → p.a₂.dataMax ≤ c.flatFn.dataBytes →
      ∃ fst₂₁ fst₂₂,
        PreambleOut (c.entry₁ call) (c.entry₂ call) c.lctx₁ c.lctx₂ p en₁ en₂ fst₂₁ fst₂₂ := by
  intro p en₁ en₂ ok₁ ok₂ hen₁ hen₂ pok fitsP fitsT
  let e₁ := c.entry₁ call
  let e₂ := c.entry₂ call
  obtain ⟨pt₁, pw₁, hrem₁⟩ := ok₁.paramsInv hen₁ pok.paramsOk fitsP
  obtain ⟨fstP₁, reachP₁, invP₁⟩ := hrem₁
  obtain ⟨_, _, hrem₂⟩ := ok₂.paramsInv hen₂ pok.paramsOk fitsP
  obtain ⟨fstP₂, reachP₂, invP₂⟩ := hrem₂
  dsimp only [Lower.Sim.Entry.scope] at invP₁ invP₂
  obtain ⟨sl_params, hagP⟩ := SafeFlatBr.reaches (lctx₁ := c.lctx₁) (lctx₂ := c.lctx₂)
    (fst₁ := e₁.start) (fst₂ := e₂.start) (safe_lowerParams pok.paramsOk)
    ⟨rfl, fun _ => False.elim⟩ reachP₁ reachP₂
  obtain ⟨home, shapeT, srcIs⟩ := tempFor_shape pok.tempOk
  obtain ⟨fstQ₁, reachQ₁, hq₁⟩ := letHome invP₁ (nv := ⟨c.fn.sig.result, home, true⟩) shapeT fitsT
  obtain ⟨freshQ₁, temp₁⟩ := hq₁
  obtain ⟨fstQ₂, reachQ₂, hq₂⟩ := letHome invP₂ (nv := ⟨c.fn.sig.result, home, true⟩) shapeT fitsT
  obtain ⟨freshQ₂, temp₂⟩ := hq₂
  have sto := safe_tempFor (pub := fun _ => False) pok.tempOk
  obtain ⟨sl_temp, hagQ⟩ := SafeFlatBr.reaches (lctx₁ := c.lctx₁) (lctx₂ := c.lctx₂)
    sto.safe hagP reachQ₁ reachQ₂
  obtain ⟨fst₂₁, fst₂₂, ei⟩ := entry_init_dest (e₁ := e₁) (e₂ := e₂)
    (lctx₁ := c.lctx₁) (lctx₂ := c.lctx₂) (scope := p.scope c.fn c.conv) sto.slotsGe
    temp₁.dest temp₂.dest
    ⟨fun a o hd => ⟨hagQ.2 a (by simp [hd]), (sto.memSpec a o hd).2.2⟩,
     fun g hd => (temp₁.dest.below g (by simp [destSlots, hd])).1⟩
  have g₂ := grows_tempFor' pok.tempOk
  refine ⟨fst₂₁, fst₂₂, pt₁, pw₁, srcIs,
    ((freshQ₁.trans ei.fresh₁).inv invP₁).realloc (invP₁.allocated.grow g₂),
    ((freshQ₂.trans ei.fresh₂).inv invP₂).realloc (invP₂.allocated.grow g₂),
    ei.destOk₁, ei.destOk₂, ei.destAgree, destNotCell_of_above invP₁ invP₂ sto.slotsGe, ?_,
    fun sl_end => by
      rw [pok.hbody]
      exact SameLeak.seq_normal reachP₁ reachP₂ sl_params
        (SameLeak.seq_normal reachQ₁ reachQ₂ sl_temp
          (SameLeak.seq_normal ei.reach₁ ei.reach₂ ei.sameLeak sl_end))⟩
  intro fE₁ fE₂ oE₁ oE₂ he₁ hne₁ hns₁ he₂ hne₂ hns₂
  rw [pok.hbody] at he₁ he₂
  exact ⟨exec_seq3_not_stuck he₁ hne₁ hns₁ reachP₁ reachQ₁ ei.reach₁,
    exec_seq3_not_stuck he₂ hne₂ hns₂ reachP₂ reachQ₂ ei.reach₂⟩

/-- Build `Before` for the function body from `Lower.Premises` and the post-prologue `Inv`. -/
private theorem entry_before {e : Lower.Sim.Entry .w64} {p : LowerFnPieces} {tyB : Option Ty} :
    ∀ {en fst₂},
      Lower.Premises .w64 e.core e.flat e.fn e.flatFn e.dataAddr e.free →
      Convention.ofSig .w64 e.fn.sig = .ok e.conv →
      (Lower.callView .w64 e.fn.sig e.conv e.vals e.words e.mem).represents = true →
      Core.entryCells e.fn.sig.params e.vals 0 = some en →
      p.Ok e.fn e.flatFn e.conv → p.a₃.dataMax ≤ e.run.dataBytes →
      Check.typeOf ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
        callSites e.fn.body⟩ e.fn.body = .ok tyB →
      (∀ t, tyB = some t → t = e.fn.sig.result) →
      (∃ r, Borrow.borrowExp ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩),
        e.fn.sig.result, false, callSites e.fn.body⟩ [] [] e.fn.body = .ok r) →
      p.params.vars.map (·.ty) = e.fn.sig.params → (∀ v ∈ p.params.vars, v.writable = false) →
      Inv e.run (p.scope e.fn e.conv) p.a₂ ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩ fst₂ →
      DestOk e.run (p.scope e.fn e.conv) p.a₂ fst₂ e.fn.sig.result p.dest →
      Before e.run ⟨p.scope e.fn e.conv, p.dest, p.a₂, p.a₃, p.bodyCode⟩
        ⟨⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
          callSites e.fn.body⟩, tyB, [], []⟩ e.fn.body
        ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩ fst₂ := by
  intro en fst₂ prem convOk hv hen pok fits typed tyIs borrowOk pt pw inv₂ dOk
  have hag : Agrees (p.scope e.fn e.conv) ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩),
      e.fn.sig.result, false, callSites e.fn.body⟩ :=
    ⟨rfl, by simp [List.map_reverse, Function.comp_def, pt], rfl, rfl, (ofSig_parts convOk).2,
      by
        simp only [List.map_map, Function.comp_def]
        rw [← pt, List.map_reverse, List.map_reverse, List.map_map]
        congr 1
        exact List.map_congr_left fun v h => by simp [pw v h]⟩
  have fnP : Borrow.NoAlias.Premises e.core (callSites e.fn.body) e.fn e.vals :=
    ⟨by simpa [prem.sameWidth] using prem.checked.1,
      by simpa [prem.sameWidth] using prem.checked.2, callView_refFree hv, prem.calleesRefFree⟩
  refine ⟨pok.bodyOk, fits, by
      show p.a₃.work ≤ e.flatFn.work
      rw [pok.hwork]
      exact (grows_emitReturn' pok.retOk).work,
    typed, borrowOk, hag, ⟨prem.callees, prem.externs, prem.syscalls, prem.sameOracle⟩, inv₂,
    fun visit mem' => ?_, fun t ht => by
      rw [tyIs t ht]
      exact dOk⟩
  have fnMem : visit ∈ Borrow.NoAlias.fnVisits e.core e.fn e.vals e.world := by
    unfold Borrow.NoAlias.fnVisits
    rw [hen]
    exact mem'
  exact ⟨by simpa [prem.sameWidth] using
      Borrow.NoAlias.statement e.core _ e.fn e.vals e.world fnP visit fnMem,
    Borrow.NoAlias.valueNoEscape e.core _ e.fn e.vals e.world fnP visit fnMem⟩

/-- Shape-agreeing entry calls with identical `callView` spans have equal `hidden` and `targets`. -/
private theorem fn_hidden_targets_eq (c : LowerCtFn) (call : LowerCtCall)
    (hcall : call.Ok c) {inst' : Nat → Bool} :
    (c.entry₁ call).Ok → (c.entry₂ call).Ok →
    slicesFit c.own.slices c.fn.sig.params = true →
    ShapeAgree (c.own.at inst').slices call.args₁ call.args₂ →
    (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden ∧
      (c.entry₁ call).run.targets = (c.entry₂ call).run.targets := by
  intro ok₁ ok₂ hslices shape
  have hlen := argsView_spans_length .w64 call.mem₁ call.mem₂ c.conv.params c.fn.sig.params
    call.args₁ call.args₂ _ _ ok₁.parts.2.1 ok₂.parts.2.1
  have hsp := ok₁.parts.2.2.2.2.symm.trans (hcall.sameSpans.trans ok₂.parts.2.2.2.2)
  have hargs : (c.entry₁ call).args.spans = (c.entry₂ call).args.spans :=
    List.append_inj_left hsp hlen
  have hhid : (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden := by
    have hhs := List.append_inj_right hsp hlen
    have hgo : ∀ rc, c.conv.result = rc → (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden :=
      fun rc hr => by
        cases rc with
        | none | words _ _ => simp [Lower.Sim.Entry.run, Lower.Sim.Entry.hiddenCount, hr]
        | hidden bytes =>
          cases h1 : call.words₁ <;> cases h2 : call.words₂ <;>
            simp [Lower.Sim.Entry.run, Lower.Sim.Entry.hiddenCount, Lower.hiddenSpan, hr, h1, h2] at hhs ⊢
          exact hhs
    exact hgo _ rfl
  exact ⟨hhid, by
    simp only [Lower.Sim.Entry.run, hargs]
    congr 1
    exact targetCells_eq_of_shapeAgree c.fn.sig.params call.args₁ call.args₂
      (c.entry₂ call).args.spans hcall.fit₁ hcall.fit₂
      (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) shape)⟩

/-- Extract body type-check and borrow-check results from `Check.fn` and `CtPremises`. -/
private theorem unpack_fn_checks {labels : Callee → Option FnLabels} {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace} :
    ∀ {f own conv}, CtPremises labels env fnLeak f own → Convention.ofSig .w64 f.sig = .ok conv →
      Check.fn .w64 (callSites f.body) f = .ok () →
      let ctx : Check.Ctx := ⟨.w64, f.sig.params.reverse.map (⟨·, .param⟩), f.sig.result, false,
        callSites f.body⟩
      (∃ tyB, Check.typeOf ctx f.body = .ok tyB ∧ ∀ t, tyB = some t → t = f.sig.result) ∧
        (∃ r, Borrow.borrowExp ctx [] [] f.body = .ok r) := by
  intro f own conv ctPrem convOk hchkFn
  refine ⟨?_, ?_⟩
  · simp only [Check.fn, convOk] at hchkFn
    split at hchkFn <;> try cases hchkFn
    · exact ⟨_, ‹_›, by simp⟩
    · split at hchkFn <;> try cases hchkFn
      exact ⟨_, ‹_›, fun _ h' => by
        cases h'
        exact beq_iff_eq.1 ‹_›⟩
  · have h := ctPrem.borrowed
    unfold Borrow.fn at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | exact ⟨_, (Borrow.borrowExp_inLoop _ false [] [] [] f.body).symm.trans ‹_›⟩
      | simp only [bind, Except.bind, reduceCtorEq] at h

/-- Unpack a `Finish` proof for a `.ret` Core outcome into a Flat `.ret` execution. -/
private theorem finish_ret_exec {run : Run .w64} {lctx : Flat.LeakCtx 64} {scope : Lower.Scope} :
    ∀ {a tyB dest bodyCode fst st v fB}, run.flat = lctx.ctx →
      Finish run scope a tyB dest fst ⟨.ret v, st⟩ (Flat.exec run.flat fB bodyCode fst) →
      ∃ vs m, Flat.exec lctx.ctx fB bodyCode fst = .ret vs m := by
  intro a tyB dest bodyCode fst st v fB hctx fin
  cases h : Flat.exec run.flat fB bodyCode fst with
  | ret vs m => exact ⟨vs, m, by rwa [← hctx]⟩
  | _ =>
    rw [h] at fin
    simp [Finish] at fin

/-! ## Headline constant-time lowering soundness theorem -/

/-- Combine body `SameLeak` with the `emitReturn` epilogue (or early `ret` exit). -/
private theorem fn_body_ret_sameLeak (c : LowerCtFn) (call : LowerCtCall) (hc : c.Ok) :
    ∀ {inst' p tyB en₁ en₂ fst₂₁ fst₂₂ out₁ out₂ chkOut fB₁ fB₂ fE₁ fE₂ oE₁ oE₂},
      let e₁ := c.entry₁ call
      let e₂ := c.entry₂ call
      let st₁₀ : Core.State := ⟨en₁.params.reverse ++ en₁.targets.reverse, call.w₁, 0⟩
      let st₂₀ : Core.State := ⟨en₂.params.reverse ++ en₂.targets.reverse, call.w₂, 0⟩
      p.Ok c.fn c.flatFn c.conv →
      MeaningOut ⟨.w64, c.env c.o₁, c.o₁⟩ c.fn call.args₁ call.w₁ en₁ out₁ →
      MeaningOut ⟨.w64, c.env c.o₂, c.o₂⟩ c.fn call.args₂ call.w₂ en₂ out₂ →
      PreambleOut e₁ e₂ c.lctx₁ c.lctx₂ p en₁ en₂ fst₂₁ fst₂₂ →
      e₁.run.hidden = e₂.run.hidden →
      LabelSound.Rel c.lctx₁.labels
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) st₁₀ st₂₀ →
      (∀ x ∈ Borrow.NoAlias.visits ⟨.w64, c.env c.o₁, c.o₁⟩ c.fn.body st₁₀,
        TypeSound.Typed ⟨.w64, c.env c.o₁, c.o₁⟩ x) →
      (∀ x ∈ Borrow.NoAlias.visits ⟨.w64, c.env c.o₂, c.o₂⟩ c.fn.body st₂₀,
        TypeSound.Typed ⟨.w64, c.env c.o₂, c.o₂⟩ x) →
      LabelCheck.ctCheck ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst')))
        false c.fn.body = .ok chkOut →
      Finish e₁.run (p.scope c.fn c.conv) p.a₂ tyB p.dest fst₂₁ out₁
        (Flat.exec e₁.run.flat fB₁ p.bodyCode fst₂₁) →
      Finish e₂.run (p.scope c.fn c.conv) p.a₂ tyB p.dest fst₂₂ out₂
        (Flat.exec e₂.run.flat fB₂ p.bodyCode fst₂₂) →
      Flat.exec c.lctx₁.ctx fE₁ (seqs [p.bodyCode, p.ret]) fst₂₁ = oE₁ →
      oE₁ ≠ .outOfFuel → oE₁ ≠ .stuck →
      Flat.exec c.lctx₂.ctx fE₂ (seqs [p.bodyCode, p.ret]) fst₂₂ = oE₂ →
      oE₂ ≠ .outOfFuel → oE₂ ≠ .stuck →
      SameLeak c.lctx₁ c.lctx₂ p.bodyCode fst₂₁ fst₂₂ →
      SameLeak c.lctx₁ c.lctx₂ (seqs [p.bodyCode, p.ret]) fst₂₁ fst₂₂ := by
  intro inst' p tyB en₁ en₂ fst₂₁ fst₂₂ out₁ out₂ chkOut fB₁ fB₂ fE₁ fE₂ oE₁ oE₂
    e₁ e₂ st₁₀ st₂₀ pok hm₁ hm₂ pre hhidden srel fnTyped₁ fnTyped₂ hbody_chk fin₁ fin₂
    he₁ hne₁ hns₁ he₂ hne₂ hns₂ hsl_body
  have g₁ := grows_lowerParams' pok.paramsOk
  have g₂ := grows_tempFor' pok.tempOk
  have g₃ := grows_lowerExp' pok.bodyOk
  have hlock := LabelSound.lock hc.ctPrem.envOk (LabelSound.externs_noninterfere .w64 c.lctx₁.labels)
    hc.hagree (ctCheck_implies_check' hbody_chk) srel fnTyped₁ fnTyped₂
    (fun sym sg m own' inst'' hown => hc.ctPrem.callees sym sg m own' hown inst'')
    hm₁.evalBody hm₂.evalBody
  have hsig_same := hlock.agree (ctCheck_exit_false' hbody_chk)
  obtain ⟨_, sigResult₁⟩ := hm₁.hasResult
  rcases out₁ with ⟨sig₁, st₁'⟩
  rcases out₂ with ⟨sig₂, st₂'⟩
  cases sig₁ with
  | normal _ =>
    cases sig₂ with
    | normal _ =>
      obtain ⟨fstB₁, fn₁⟩ := finish_normal_inv fin₁
      obtain ⟨fstB₂, fn₂⟩ := finish_normal_inv fin₂
      have rB₁ : Reaches c.lctx₁.ctx p.bodyCode fst₂₁ fstB₁ := ⟨fB₁, fn₁.eq⟩
      have rB₂ : Reaches c.lctx₂.ctx p.bodyCode fst₂₂ fstB₂ := ⟨fB₂, fn₂.eq⟩
      obtain ⟨_, hR₁⟩ := exec_seq_not_stuck he₁ hne₁ hns₁ rB₁
      obtain ⟨_, hR₂⟩ := exec_seq_not_stuck he₂ hne₂ hns₂ rB₂
      let pub := ctPub (p.scope c.fn c.conv) p.dest
      have hb : pub.Bounded p.a₃.nextSlot := fun k hk => hk.elim
        (fun h => by
          cases hr : c.conv.result <;> simp [hr] at h
          subst h
          have harg : 0 < c.conv.argWords := by
            simp only [Convention.argWords, hr]
            omega
          have hsl := (g₁.trans (g₂.trans g₃)).slots
          simp only at hsl
          omega)
        (SlotSet.bounded_mono pre.hdStart.bounded g₃.slots k)
      have hsrc : ∀ a o, p.src = .mem a o → pub a := fun _ _ hs => by
        rcases pre.srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨_, hd, h⟩ <;>
          rw [h] at hs <;> cases hs
        simp [pub, hd]
      have hag : FrameAgree pub fstB₁ fstB₂ := FrameAgree.or
        ⟨fn₁.inv.dataAddr.trans fn₂.inv.dataAddr.symm, fun _ hk => by
          cases hr : c.conv.result <;> simp [hr] at hk
          subst hk
          have hhs : 0 ∈ hiddenSlots (p.scope c.fn c.conv) := by simp [hiddenSlots, hr]
          rw [fn₁.inv.hidden 0 hhs, fn₂.inv.hidden 0 hhs, hhidden]⟩
        ⟨fn₁.inv.dataAddr.trans fn₂.inv.dataAddr.symm, fun k hk => by
          cases hd : p.dest <;> simp [hd] at hk
          subst hk
          have ha := pre.hdStart.1 k _ hd
          have hnc' := pre.hnc k _ hd
          rw [fn₁.keeps.slots k ha.2 (fun c hc hm => absurd hm (hnc'.1 c hc)) (by simp [hd, destWrites]),
            fn₂.keeps.slots k ha.2 (fun c hc hm => absurd hm (hnc'.2 c hc)) (by simp [hd, destWrites]),
            ha.1]⟩
      exact SameLeak.seq_normal rB₁ rB₂ hsl_body
        (SafeFlatBr.sound (safe_emitReturn (pub := pub) (post := fun _ => False) rfl hb
          (fun _ hr => by
            dsimp only [LowerFnPieces.scope] at hr
            simp [pub, hr])
          hsrc pok.retOk) hag hR₁ hne₁ hns₁ hR₂ hne₂ hns₂).1
    | _ => simp [LabelSound.Agree] at hsig_same
  | brk | cont => simp [Signal.result] at sigResult₁
  | ret _ =>
    cases sig₂ with
    | ret _ =>
      obtain ⟨_, _, hx₁⟩ := finish_ret_exec rfl fin₁
      obtain ⟨_, _, hx₂⟩ := finish_ret_exec rfl fin₂
      exact SameLeak.seq_stop hx₁ hx₂ (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩) hsl_body
    | _ => simp [LabelSound.Agree] at hsig_same

/-- Body-plus-epilogue stage of `lowerFn_ct_sound`, from post-prologue states to `SameLeak`
on `[p.bodyCode, p.ret]`. -/
private theorem lowerFn_body_stage (c : LowerCtFn) (call : LowerCtCall)
    (hc : c.Ok) (hcall : call.Ok c) :
    ∀ {inst' p en₁ en₂ out₁ out₂ fst₂₁ fst₂₂ chkOut fE₁ fE₂ oE₁ oE₂},
      p.Ok c.fn c.flatFn c.conv →
      MeaningOut ⟨.w64, c.env c.o₁, c.o₁⟩ c.fn call.args₁ call.w₁ en₁ out₁ →
      MeaningOut ⟨.w64, c.env c.o₂, c.o₂⟩ c.fn call.args₂ call.w₂ en₂ out₂ →
      PreambleOut (c.entry₁ call) (c.entry₂ call) c.lctx₁ c.lctx₂ p en₁ en₂ fst₂₁ fst₂₂ →
      c.own.paramTreesList.length = c.fn.sig.params.length →
      slicesFit c.own.slices c.fn.sig.params = true →
      PublicAgree (c.own.at inst').params call.args₁ call.args₂ →
      ShapeAgree (c.own.at inst').slices call.args₁ call.args₂ →
      LabelCheck.ctCheck ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false c.fn.body =
        .ok chkOut →
      ctLowerOk ⟨c.lctx₁.labels, c.own.resTree.at inst'⟩
        (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst'))) false c.fn.body =
        true →
      (c.entry₁ call).run.hidden = (c.entry₂ call).run.hidden →
      (c.entry₁ call).run.targets = (c.entry₂ call).run.targets →
      p.a₃.dataMax ≤ c.flatFn.dataBytes →
      Flat.exec c.lctx₁.ctx fE₁ (seqs [p.bodyCode, p.ret]) fst₂₁ = oE₁ →
      oE₁ ≠ .outOfFuel → oE₁ ≠ .stuck →
      Flat.exec c.lctx₂.ctx fE₂ (seqs [p.bodyCode, p.ret]) fst₂₂ = oE₂ →
      oE₂ ≠ .outOfFuel → oE₂ ≠ .stuck →
      SameLeak c.lctx₁ c.lctx₂ (seqs [p.bodyCode, p.ret]) fst₂₁ fst₂₂ := by
  intro inst' p en₁ en₂ out₁ out₂ fst₂₁ fst₂₂ chkOut fE₁ fE₂ oE₁ oE₂
    pok hm₁ hm₂ pre ptlen hslices hpub hshape hbody_chk hlow_at hhidden htargets
    fitsB he₁ hne₁ hns₁ he₂ hne₂ hns₂
  let e₁ := c.entry₁ call
  let e₂ := c.entry₂ call
  obtain ⟨htyp, borrowOk⟩ :=
    unpack_fn_checks hc.ctPrem hc.convOk (by simpa [hc.prem₁.sameWidth] using hc.prem₁.checked.1)
  obtain ⟨tyB, typed, tyIs⟩ := htyp
  let low : Lowered := ⟨p.scope c.fn c.conv, p.dest, p.a₂, p.a₃, p.bodyCode⟩
  have before₁ := entry_before (e := e₁) (p := p) hc.prem₁ hc.convOk hcall.view₁ hm₁.entry
    pok fitsB typed tyIs borrowOk pre.pt pre.pw pre.inv₁ pre.dest₁
  have before₂ := entry_before (e := e₂) (p := p) hc.prem₂ hc.convOk hcall.view₂ hm₂.entry
    pok fitsB typed tyIs borrowOk pre.pt pre.pw pre.inv₂ pre.dest₂
  have srel : LabelSound.Rel c.lctx₁.labels
      (LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst')))
      ⟨en₁.params.reverse ++ en₁.targets.reverse, call.w₁, 0⟩
      ⟨en₂.params.reverse ++ en₂.targets.reverse, call.w₂, 0⟩ := by
    simpa [FnLabels.at] using LabelSound.start_rel (by simp [FnLabels.at, ptlen]) hpub
      (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) hshape)
      (hcall.fit₁.mem fun _ _ h => h.refFree) (hcall.fit₂.mem fun _ _ h => h.refFree)
      hm₁.entry hm₂.entry hcall.trace
  have fnTyped : ∀ {o args w en},
      TypeSound.Each TypeSound.PassedFits c.fn.sig.params args →
      Core.entryCells c.fn.sig.params args 0 = some en →
      ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, c.env o, o⟩ c.fn.body
          ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩,
        TypeSound.Typed ⟨.w64, c.env o, o⟩ x := fun {o _ _ _} fit hen => by
    simpa only [Borrow.NoAlias.fnVisits, hen] using TypeSound.fn_typed (ctx := ⟨.w64, c.env o, o⟩)
      ⟨hc.ctPrem.checked, hc.ctPrem.borrowed, fun s sg m => hc.ctPrem.fits s sg m o,
        fun s _ => hc.ctPrem.envOk.refFree s o⟩ fit
  let pe : PairEnv := ⟨⟨e₁.run, e₂.run, c.lctx₁, c.lctx₂⟩, c.env, c.o₁, c.o₂⟩
  have ⟨_, sl_body⟩ := lowerExp_sameLeak (pe := pe) c.fn.body
    (cells := LabelCheck.entryCells c.fn.sig.params (c.own.paramTreesList.map (·.at inst')))
    ⟨before₁.inv, before₂.inv, srel, entryCells_ref_val_eq c.fn.sig.params
      (c.own.paramTreesList.map (·.at inst')) call.args₁ call.args₂ en₁ en₂ (by simp [ptlen])
      (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) hshape) hm₁.entry hm₂.entry,
      hc.hsl, rfl, rfl, before₁.inv.dataAddr.trans before₂.inv.dataAddr.symm, hhidden, htargets, rfl⟩
    ⟨rfl, rfl, hc.ctPrem.envOk, LabelSound.externs_noninterfere .w64 c.lctx₁.labels, hc.hagree,
      hc.fcallees, fun sym sg m own' inst'' hown => hc.ctPrem.callees sym sg m own' hown inst''⟩
    ⟨before₁, hm₁.evalBody, fnTyped hcall.fit₁ hm₁.entry⟩
    ⟨before₂, hm₂.evalBody, fnTyped hcall.fit₂ hm₂.entry⟩
    hbody_chk hlow_at pre.hdStart pre.hnc
  obtain ⟨_, fin₁⟩ := Lower.Sim.expSim .w64 c.fn.body e₁.run low _ _ fst₂₁ out₁ before₁ hm₁.evalBody
  obtain ⟨_, fin₂⟩ := Lower.Sim.expSim .w64 c.fn.body e₂.run low _ _ fst₂₂ out₂ before₂ hm₂.evalBody
  exact fn_body_ret_sameLeak c call hc pok hm₁ hm₂ pre hhidden srel
    (fnTyped hcall.fit₁ hm₁.entry) (fnTyped hcall.fit₂ hm₂.entry)
    hbody_chk fin₁ fin₂ he₁ hne₁ hns₁ he₂ hne₂ hns₂ sl_body

/-- Lowering a constant-time checked function to Flat preserves leakage noninterference. -/
public theorem lowerFn_ct_sound (c : LowerCtFn) (call : LowerCtCall)
    (hc : c.Ok) (hcall : call.Ok c) : call.tr₁ = call.tr₂ := by
  have hinst := ct_inst_congr hc.ctPrem hc.ctLow call.inst
  have hpub := hcall.pub
  have hshape := hcall.shape
  rw [hinst.atCongr] at hpub hshape
  obtain ⟨_, hbody_chk⟩ := hinst.bodyChk
  have hlow_at := hinst.bodyLow
  generalize (fun v => ((List.range c.own.vars).map call.inst).getD v false) = inst'
    at hpub hshape hbody_chk hlow_at
  obtain ⟨p, pok⟩ := unpack_lowerFn hc.convOk hc.lowered
  obtain ⟨en₁, out₁, hm₁⟩ := unpack_meaning hcall.m₁
  obtain ⟨en₂, out₂, hm₂⟩ := unpack_meaning hcall.m₂
  let e₁ := c.entry₁ call
  let e₂ := c.entry₂ call
  have ok₁ : e₁.Ok :=
    ⟨hc.prem₁.sameWidth, hc.convOk, hcall.small₁, hcall.view₁, hcall.freeOk₁,
      hc.prem₁.placed.2.1, hc.prem₁.placed.2.2⟩
  have ok₂ : e₂.Ok :=
    ⟨hc.prem₂.sameWidth, hc.convOk, hcall.small₂, hcall.view₂, hcall.freeOk₂,
      hc.prem₂.placed.2.1, hc.prem₂.placed.2.2⟩
  have g₁ := grows_lowerParams' pok.paramsOk
  have g₂ := grows_tempFor' pok.tempOk
  have g₃ := grows_lowerExp' pok.bodyOk
  have g₄ := grows_emitReturn' pok.retOk
  have fitsAt : ∀ a, Alloc.Grows a p.a₄ → a.dataMax ≤ c.flatFn.dataBytes := fun a g => by
    have al := (g₁.trans (g₂.trans (g₃.trans g₄))).align
    rw [pok.hbytes]
    exact Nat.le_trans g.size (Layout.roundUp_ge _ _ (by
      simp only at al
      omega))
  obtain ⟨hhidden, htargets⟩ := fn_hidden_targets_eq c call hcall ok₁ ok₂ hinst.slicesOk hshape
  obtain ⟨_, _, pre⟩ := entry_preamble c call ok₁ ok₂ hm₁.entry hm₂.entry pok
    (fitsAt _ (g₂.trans (g₃.trans g₄))) (fitsAt _ (g₃.trans g₄))
  obtain ⟨lkStmt₁, hok₁⟩ := leakTrace_of_fnLeak
    ((List.length_map _).trans (ok₁.parts.1.trans pok.hparams.symm))
    (enterFrame_of_free call.mem₁ c.dataAddr c.flatFn.dataBytes
      fun a lo hi => hcall.freeOk₁ a (hc.prem₁.placed.2.1 a lo hi)) hcall.lk₁
  obtain ⟨lkStmt₂, hok₂⟩ := leakTrace_of_fnLeak
    ((List.length_map _).trans (ok₂.parts.1.trans pok.hparams.symm))
    (enterFrame_of_free call.mem₂ c.dataAddr c.flatFn.dataBytes
      fun a lo hi => hcall.freeOk₂ a (hc.prem₂.placed.2.1 a lo hi)) hcall.lk₂
  obtain ⟨hs₁, hs₂⟩ := pre.step rfl hok₁.1 hok₁.2 rfl hok₂.1 hok₂.2
  obtain ⟨_, hbe₁⟩ := hs₁
  obtain ⟨_, hbe₂⟩ := hs₂
  exact (pre.wrap (lowerFn_body_stage c call hc hcall pok hm₁ hm₂ pre hinst.ptLen hinst.slicesOk
    hpub hshape hbody_chk hlow_at hhidden htargets (fitsAt _ g₄)
    hbe₁ hok₁.1 hok₁.2 hbe₂ hok₂.1 hok₂.2)).leak_eq lkStmt₁ lkStmt₂

end Millipede.LowerCt
