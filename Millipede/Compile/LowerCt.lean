module

public import Millipede.Compile.LowerCtExpr

/-!
# Constant-time lowering soundness for Core functions

Proves `lowerFn_ct_sound`: if a function passes Core's constant-time checks (`CtPremises` and
`ctLowerFnOk`), lowering it with `lowerFn .w64` preserves constant-time leakage noninterference
at the Flat level.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Lower Millipede.Lower.Sim
open Millipede.LabelCheck Millipede.LabelSound Millipede.Core.Noninterference Millipede.CtSound

private theorem enterFrame_of_free (mem : Memory) (dataAddr dataBytes : Nat)
    (hfree : ∀ a, dataAddr ≤ a → a < dataAddr + dataBytes →
      (mem.regions.any fun r => r.contains a) = false) :
    enterFrame mem dataAddr dataBytes =
      some { mem with regions := frameRegion dataAddr dataBytes :: mem.regions } := by
  simp only [enterFrame]; split; · rfl
  exfalso; rename_i h; apply h
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro r hr; refine Classical.byContradiction fun hbad => ?_; simp only [not_or, Nat.not_le] at hbad
  have hfa := (List.any_eq_false.1 (hfree (max dataAddr r.base) (Nat.le_max_left _ _)
    (Nat.max_lt.mpr ⟨by omega, hbad.2⟩))) r hr
  simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at hfa; omega

private theorem leakTrace_of_fnLeak {lctx : Flat.LeakCtx 64} {flatFn : Flat.Fn}
    {fuel dataAddr : Nat} {w : World} {words : List Nat} {mem : Memory} {tr : Flat.LeakTrace}
    (hparams : (words.map (BitVec.ofNat 64)).length = flatFn.params)
    (henter : enterFrame mem dataAddr flatFn.dataBytes =
      some { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions })
    (hlk : Flat.Fn.leak lctx flatFn fuel dataAddr w (words.map (BitVec.ofNat 64)) mem = some tr) :
    let s0 : Flat.State 64 := ⟨Flat.Frame.entry (words.map (BitVec.ofNat 64)) dataAddr,
      { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions }, w, 0⟩
    Flat.Stmt.leak lctx fuel flatFn.body s0 = some tr ∧
      ∃ o, Flat.exec lctx.ctx fuel flatFn.body s0 = o ∧ o ≠ .outOfFuel ∧ o ≠ .stuck := by
  simp only [Flat.Fn.leak, hparams, ne_eq, not_true_eq_false, ↓reduceIte, henter] at hlk
  cases hex : Flat.exec lctx.ctx fuel flatFn.body _ <;>
    cases hst : Flat.Stmt.leak lctx fuel flatFn.body _ <;>
    rw [hex, hst] at hlk <;> simp only [reduceCtorEq] at hlk
  all_goals exact ⟨by simp_all, _, hex, by simp, by simp⟩

private theorem ct_inst_congr {labels : Callee → Option FnLabels} {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace}
    {f : Core.Fn} {own : FnLabels}
    (ctPrem : CtPremises labels env fnLeak f own) (ctLow : ctLowerFnOk labels f own = true)
    (inst : Nat → Bool) :
    let iv := fun v => ((List.range own.vars).map inst).getD v false
    own.at inst = own.at iv ∧ own.paramTreesList.length = f.sig.params.length ∧
      slicesFit own.slices f.sig.params = true ∧
      (∃ out, ctCheck ⟨labels, own.resTree.at iv⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at iv))) false f.body =
        .ok out) ∧
      ctLowerOk ⟨labels, own.resTree.at iv⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at iv))) false f.body =
        true := by
  have hctOk := ctPrem.ctOk; dsimp only [CtSound.ctFnOk] at hctOk
  split at hctOk; · cases hctOk
  rename_i closed
  have forM_ok : ∀ {ε : Type} {xs : List (List Bool)} {fn : List Bool → Except ε Unit},
      xs.forM fn = .ok () → ∀ x ∈ xs, fn x = .ok () := fun {ε} xs fn => by
    induction xs with
    | nil => simp
    | cons _ _ ih => intro h x hx; obtain ⟨_, hu, h⟩ := Borrow.NoAlias.bind_eq_ok h
                     exact (List.mem_cons.mp hx).elim (· ▸ hu) (ih h _)
  have mem_inst : ∀ l : List Bool, l ∈ instantiations l.length := fun l => by
    induction l with
    | nil => simp [instantiations]
    | cons b _ ih => exact List.mem_flatMap.2 ⟨_, ih, by cases b <;> simp⟩
  have hmem : (List.range own.vars).map inst ∈ instantiations own.vars := by
    simpa using mem_inst ((List.range own.vars).map inst)
  have hctAt := forM_ok hctOk _ hmem
  dsimp only [ctFnAt] at hctAt; repeat' split at hctAt <;> try (cases hctAt; done)
  obtain ⟨out, ho, hctAt⟩ := Borrow.NoAlias.bind_eq_ok hctAt; split at hctAt; · cases hctAt
  exact ⟨FnLabels.at_congr (by simpa using closed) fun v hv => by simp [hv], by simp_all, by simp_all,
    ⟨out, ho⟩, List.all_eq_true.1 ctLow _ hmem⟩

private theorem targetCells_eq_of_shapeAgree :
    ∀ (tys : List Ty) (vals₁ vals₂ : List Val) (spans : List Span),
      TypeSound.Each TypeSound.PassedFits tys vals₁ → TypeSound.Each TypeSound.PassedFits tys vals₂ →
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
        obtain ⟨e₁, rfl, -⟩ := hf₁.1; obtain ⟨e₂, rfl, -⟩ := hf₂.1
        simp [Lower.Sim.targetCells, hsa 0 e₁ e₂ (by simp [Inline.isSlice]) rfl rfl,
          ih sps hf₁.2 hf₂.2 ht]
    | _ => exact ih spans hf₁.2 hf₂.2 ht
  | _ :: _, [], _, _, h, _, _ | [], _ :: _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, h, _ | [], [], _ :: _, _, _, h, _ => by cases h

private theorem entryCells_params_ref_eq :
    ∀ (tys : List Ty) (vals₁ vals₂ : List Val) (next : Nat) (en₁ en₂ : EntryCells),
      ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
      Core.entryCells tys vals₁ next = some en₁ → Core.entryCells tys vals₂ next = some en₂ →
      en₁.params.length = tys.length ∧ en₂.params.length = tys.length ∧
        ∀ i : Nat, (tys[i]?.map Ty.isByRef).getD false = true → en₁.params[i]? = en₂.params[i]?
  | [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [Core.entryCells, Option.some.injEq] at h₁ h₂; subst h₁ h₂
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
        cases i with | zero => simp [Ty.isByRef] at hi ⊢ | succ j => exact ih j (by simpa using hi)⟩
  | _ :: _, [], _, _, _, _, _, h, _ | [], _ :: _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, _, _, _, h | [], [], _ :: _, _, _, _, _, _, h => by
    simp [Core.entryCells] at h

private theorem entryCells_ref_val_eq {w₁ w₂ : World} (tys : List Ty) (secret : List LabelTree)
    (args₁ args₂ : List Val) (en₁ en₂ : EntryCells) (hlen : secret.length = tys.length)
    (hsa : ShapeAgree (tys.map Inline.isSlice) args₁ args₂)
    (h₁ : Core.entryCells tys args₁ 0 = some en₁) (h₂ : Core.entryCells tys args₂ 0 = some en₂) :
    RefAgree (LabelCheck.entryCells tys secret)
      ⟨en₁.params.reverse ++ en₁.targets.reverse, w₁, 0⟩
      ⟨en₂.params.reverse ++ en₂.targets.reverse, w₂, 0⟩ := by
  intro i c hc href
  obtain ⟨lp₁, lp₂, hpar⟩ := entryCells_params_ref_eq tys args₁ args₂ 0 en₁ en₂ hsa h₁ h₂
  have hpc : ((tys.zip secret).map fun p => (⟨p.2, p.1.isByRef⟩ : LabelCheck.Cell)).length =
      tys.length := by simp [hlen]
  by_cases hlt : i < tys.length
  · rw [List.getElem?_append_left (by simp [lp₁, hlt]), List.getElem?_append_left (by simp [lp₂, hlt]),
      List.getElem?_reverse (by omega), List.getElem?_reverse (by omega), lp₁, lp₂]
    simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_left (by simp [hpc, hlt]), List.getElem?_reverse (by rw [hpc]; omega),
      hpc, List.getElem?_map, List.getElem?_eq_getElem (by simp [hlen]; omega), List.getElem_zip] at hc
    cases hc; exact hpar (tys.length - 1 - i)
      (by simp [show tys.length - 1 - i < tys.length by omega]; exact href)
  · exfalso; simp only [LabelCheck.entryCells] at hc
    rw [List.getElem?_append_right (by simp [hpc]; omega)] at hc
    obtain ⟨⟨_, _⟩, -, hcell⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_getElem? hc))
    cases hcell; simp at href

private theorem argsView_spans_length (width : Width) (mem₁ mem₂ : Memory) :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals₁ vals₂ : List Val) (w₁ w₂ : List Nat),
      (Lower.argsView width mem₁ classes tys vals₁ w₁).represents = true →
      (Lower.argsView width mem₂ classes tys vals₂ w₂).represents = true →
      (Lower.argsView width mem₁ classes tys vals₁ w₁).spans.length =
        (Lower.argsView width mem₂ classes tys vals₂ w₂).spans.length
  | [], [], [], [], w₁, w₂, h₁, h₂ => by
    cases w₁ <;> cases w₂ <;> first | rfl | (simp [Lower.argsView] at h₁; done) | simp [Lower.argsView] at h₂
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
    congr 1; exact argsView_spans_length width mem₁ mem₂ cs tys vs₁ vs₂ _ _ h₁.2 h₂.2
  | [], _ :: _, _, _, _, _, h, _ | _ :: _, [], _, _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, _, h, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h => by
    simp [Lower.argsView] at h

private def entryInitCode : Dest → Flat.Stmt
  | .slot n => .mov n (.imm 0)
  | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
  | _ => .skip

section FnHelpers
variable {e₁ e₂ : Lower.Sim.Entry .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}

private theorem entry_init_dest {scope : Lower.Scope} {a₁ a₂ : Alloc} {dest : Dest} {ty : Ty}
    {fstQ₁ fstQ₂ : Flat.State 64} (above : ∀ n ∈ destSlots dest, a₁.nextSlot ≤ n)
    (d₁ : DestOk e₁.run scope a₂ fstQ₁ ty dest) (d₂ : DestOk e₂.run scope a₂ fstQ₂ ty dest)
    (hdQ : DestAgree a₂ dest fstQ₁ fstQ₂) :
    ∃ fst₂₁ fst₂₂, OnlyFresh a₁ fstQ₁ fst₂₁ ∧ OnlyFresh a₁ fstQ₂ fst₂₂ ∧
      Reaches lctx₁.ctx (entryInitCode dest) fstQ₁ fst₂₁ ∧
      Reaches lctx₂.ctx (entryInitCode dest) fstQ₂ fst₂₂ ∧
      SameLeak lctx₁ lctx₂ (entryInitCode dest) fstQ₁ fstQ₂ ∧
      DestAgree a₂ dest fst₂₁ fst₂₂ ∧
      DestOk e₁.run scope a₂ fst₂₁ ty dest ∧ DestOk e₂.run scope a₂ fst₂₂ ty dest := by
  cases dest with
  | slot n =>
    have hn := above n (by simp [destSlots])
    exact ⟨_, _, OnlyFresh.set hn (0 : Word 64), OnlyFresh.set hn 0, ⟨1, rfl⟩, ⟨1, rfl⟩,
      ⟨1, 1, [], rfl, rfl⟩, DestAgree.nonMem (by nofun) (by nofun),
      d₁.reframe (by simp [destReads]), d₂.reframe (by simp [destReads])⟩
  | pair n =>
    have of := fun fst => (OnlyFresh.set (fst := fst) (above n (by simp [destSlots])) (0 : Word 64)).trans
      (OnlyFresh.set (above (n + 1) (by simp [destSlots])) 0)
    exact ⟨_, _, of fstQ₁, of fstQ₂, Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩, Reaches.seq ⟨1, rfl⟩ ⟨1, rfl⟩,
      SameLeak.mov_seq ⟨1, 1, [], rfl, rfl⟩, DestAgree.nonMem (by nofun) hdQ.2,
      d₁.reframe (by simp [destReads]), d₂.reframe (by simp [destReads])⟩
  | _ =>
    exact ⟨fstQ₁, fstQ₂, OnlyFresh.refl _ _, OnlyFresh.refl _ _, ⟨1, rfl⟩, ⟨1, rfl⟩,
      ⟨1, 1, [], rfl, rfl⟩, hdQ, d₁, d₂⟩

private theorem fn_body_ret_sameLeak {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace} {o₁ o₂ : Oracle}
    {f : Core.Fn} {own : FnLabels} {inst' : Nat → Bool} {conv : Convention}
    {scope : Lower.Scope} {a₂ a₃ a₄ : Alloc} {dest : Dest} {src : Src} {bodyCode ret : Flat.Stmt}
    {chk : Checked} {st₁₀ st₂₀ : Core.State} {fst₂₁ fst₂₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome} {result₁ : Val} {chkOut : LabelCheck.Out}
    {fB₁ fB₂ fE₁ fE₂ : Nat} {oE₁ oE₂ : Flat.Outcome 64}
    (hsw : scope.width = .w64) (hres : scope.result = conv.result) (hhidSlot : scope.hiddenSlot = 0)
    (ctPrem : CtPremises lctx₁.labels env fnLeak f own) (hagree : OraclesAgree lctx₁.labels o₁ o₂)
    (g₃ : Alloc.Grows a₂ a₃) (hslot0 : ∀ bytes, conv.result = .hidden bytes → 0 < a₃.nextSlot)
    (hhidden : e₁.run.hidden = e₂.run.hidden) (hdataAddr : e₁.run.dataAddr = e₂.run.dataAddr)
    (hctx₁ : e₁.run.flat = lctx₁.ctx) (hctx₂ : e₂.run.flat = lctx₂.ctx)
    (srcIs : TempSrc .w64 f.sig.result dest src) (retOk : emitReturn scope src a₃ = .ok (ret, a₄))
    (sigResult₁ : out₁.signal.result = some result₁)
    (hd_start : DestAgree a₂ dest fst₂₁ fst₂₂) (hnc : DestNotCell e₁.run e₂.run scope dest)
    (srel : LabelSound.Rel lctx₁.labels
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) st₁₀ st₂₀)
    (evalBody₁ : f.body.eval ⟨.w64, env o₁, o₁⟩ st₁₀ = some out₁)
    (evalBody₂ : f.body.eval ⟨.w64, env o₂, o₂⟩ st₂₀ = some out₂)
    (fnTyped₁ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₁, o₁⟩ f.body st₁₀,
      TypeSound.Typed ⟨.w64, env o₁, o₁⟩ x)
    (fnTyped₂ : ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o₂, o₂⟩ f.body st₂₀,
      TypeSound.Typed ⟨.w64, env o₂, o₂⟩ x)
    (hbody_chk : LabelCheck.ctCheck ⟨lctx₁.labels, own.resTree.at inst'⟩
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst'))) false f.body =
      .ok chkOut)
    (fin₁ : Finish e₁.run scope a₂ chk.ty dest fst₂₁ out₁ (Flat.exec e₁.run.flat fB₁ bodyCode fst₂₁))
    (fin₂ : Finish e₂.run scope a₂ chk.ty dest fst₂₂ out₂ (Flat.exec e₂.run.flat fB₂ bodyCode fst₂₂))
    (he₁ : Flat.exec lctx₁.ctx fE₁ (seqs [bodyCode, ret]) fst₂₁ = oE₁)
    (hne₁ : oE₁ ≠ .outOfFuel) (hns₁ : oE₁ ≠ .stuck)
    (he₂ : Flat.exec lctx₂.ctx fE₂ (seqs [bodyCode, ret]) fst₂₂ = oE₂)
    (hne₂ : oE₂ ≠ .outOfFuel) (hns₂ : oE₂ ≠ .stuck)
    (hsl_body : SameLeak lctx₁ lctx₂ bodyCode fst₂₁ fst₂₂) :
    SameLeak lctx₁ lctx₂ (seqs [bodyCode, ret]) fst₂₁ fst₂₂ := by
  have hlock := LabelSound.lock ctPrem.envOk (LabelSound.externs_noninterfere .w64 lctx₁.labels)
    hagree (CtSound.ctCheck_implies_check _ _ _ _ _ hbody_chk) srel fnTyped₁ fnTyped₂
    (fun sym sg m own' inst'' hown => ctPrem.callees sym sg m own' hown inst'') evalBody₁ evalBody₂
  have hsig_same := hlock.agree (CtSound.ctCheck_exit_false _ _ _ _ hbody_chk)
  rcases out₁ with ⟨sig₁, st₁'⟩; rcases out₂ with ⟨sig₂, st₂'⟩
  cases sig₁ with
  | normal _ => cases sig₂ with
    | normal _ =>
      obtain ⟨fstB₁, hx₁, k₁, invB₁, _⟩ := finish_normal_inv fin₁
      obtain ⟨fstB₂, hx₂, k₂, invB₂, _⟩ := finish_normal_inv fin₂
      obtain ⟨_, hR₁⟩ := exec_seq_not_stuck he₁ hne₁ hns₁ ⟨fB₁, hctx₁ ▸ hx₁⟩
      obtain ⟨_, hR₂⟩ := exec_seq_not_stuck he₂ hne₂ hns₂ ⟨fB₂, hctx₂ ▸ hx₂⟩
      let pub := ctPub scope dest
      have hb : pub.Bounded a₃.nextSlot := fun k hk => hk.elim
        (fun h => by cases hr : conv.result <;> simp [hres, hhidSlot, hr] at h; subst h; exact hslot0 _ hr)
        (SlotSet.bounded_mono hd_start.bounded g₃.slots k)
      have hsrc : ∀ a o, src = .mem a o → pub a := fun _ _ hs => by
        rcases srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨_, hd, h⟩ <;>
          rw [h] at hs <;> cases hs; simp [pub, hd]
      have hag : FrameAgree pub fstB₁ fstB₂ := FrameAgree.or
        ⟨invB₁.dataAddr.trans (hdataAddr.trans invB₂.dataAddr.symm), fun _ hk => by
          cases hr : conv.result <;> simp [hres, hhidSlot, hr] at hk; subst hk
          have hhs : 0 ∈ hiddenSlots scope := by simp [hiddenSlots, hres, hhidSlot, hr]
          rw [invB₁.hidden 0 hhs, invB₂.hidden 0 hhs, hhidden]⟩
        ⟨invB₁.dataAddr.trans (hdataAddr.trans invB₂.dataAddr.symm), fun k hk => by
          cases hd : dest <;> simp [hd] at hk; subst hk
          have ha := hd_start.1 k _ hd; have hnc' := hnc k _ hd
          rw [k₁.slots k ha.2 (fun c hc hm => absurd hm (hnc'.1 c hc)) (by simp [hd, destWrites]),
            k₂.slots k ha.2 (fun c hc hm => absurd hm (hnc'.2 c hc)) (by simp [hd, destWrites]), ha.1]⟩
      exact SameLeak.seq_normal ⟨fB₁, hctx₁ ▸ hx₁⟩ ⟨fB₂, hctx₂ ▸ hx₂⟩ hsl_body
        (SafeFlatBr.sound (safe_emitReturn (pub := pub) (post := fun _ => False) hsw hb
          (fun _ hr => by simp [pub, hr]) hsrc retOk) hag hR₁ hne₁ hns₁ hR₂ hne₂ hns₂).1
    | _ => simp [LabelSound.Agree] at hsig_same
  | brk | cont => simp [Signal.result] at sigResult₁
  | ret _ => cases sig₂ with
    | ret _ =>
      have getRet : ∀ {e : Lower.Sim.Entry .w64} {lctx : Flat.LeakCtx 64} {fst₂ : Flat.State 64}
          {st : Core.State} {v : Val} {fB : Nat}, e.run.flat = lctx.ctx →
          Finish e.run scope a₂ chk.ty dest fst₂ ⟨.ret v, st⟩ (Flat.exec e.run.flat fB bodyCode fst₂) →
          ∃ vs m, Flat.exec lctx.ctx fB bodyCode fst₂ = .ret vs m := fun {e _ _ _ _ fB} hctx fin => by
        cases h : Flat.exec e.run.flat fB bodyCode _ with
        | ret vs m => exact ⟨vs, m, hctx ▸ h⟩ | _ => rw [h] at fin; simp [Finish] at fin
      obtain ⟨_, _, hx₁⟩ := getRet hctx₁ fin₁; obtain ⟨_, _, hx₂⟩ := getRet hctx₂ fin₂
      exact SameLeak.seq_stop hx₁ hx₂ (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩) hsl_body
    | _ => simp [LabelSound.Agree] at hsig_same

private theorem entry_before {e : Lower.Sim.Entry .w64} {low : Lowered} {tyB : Option Ty}
    {params : Params} {a₁ : Alloc} {en : EntryCells} {fstP fstQ fst₂ : Flat.State 64}
    (prem : Lower.Premises .w64 e.core e.flat e.fn e.flatFn e.dataAddr e.free)
    (hscope : low.scope = ⟨.w64, params.vars.reverse, false, e.fn.sig.result, e.conv.result, 0⟩)
    (convOk : Convention.ofSig .w64 e.fn.sig = .ok e.conv)
    (hv : (Lower.callView .w64 e.fn.sig e.conv e.vals e.words e.mem).represents = true)
    (hen : Core.entryCells e.fn.sig.params e.vals 0 = some en)
    (bodyOk : lowerExp low.scope e.fn.body low.dest low.before = .ok (low.code, low.after))
    (fits : low.after.dataMax ≤ e.run.dataBytes) (workFits : low.after.work ≤ e.run.work)
    (typed : Check.typeOf ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
      callSites e.fn.body⟩ e.fn.body = .ok tyB)
    (tyIs : ∀ t, tyB = some t → t = e.fn.sig.result)
    (borrowOk : ∃ r, Borrow.borrowExp ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩),
      e.fn.sig.result, false, callSites e.fn.body⟩ [] [] e.fn.body = .ok r)
    (pt : params.vars.map (·.ty) = e.fn.sig.params) (pw : ∀ v ∈ params.vars, v.writable = false)
    (g₂ : Alloc.Grows a₁ low.before)
    (invP : Inv e.run low.scope a₁ ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩ fstP)
    (fQ : OnlyFresh a₁ fstP fstQ) (fI : OnlyFresh a₁ fstQ fst₂)
    (dOk : DestOk e.run low.scope low.before fst₂ e.fn.sig.result low.dest) :
    Before e.run low ⟨⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩), e.fn.sig.result, false,
      callSites e.fn.body⟩, tyB, [], []⟩ e.fn.body
      ⟨en.params.reverse ++ en.targets.reverse, e.world, 0⟩ fst₂ := by
  have hag : Agrees low.scope ⟨.w64, e.fn.sig.params.reverse.map (⟨·, .param⟩),
      e.fn.sig.result, false, callSites e.fn.body⟩ :=
    ⟨by rw [hscope], by rw [hscope]; simp [List.map_reverse, Function.comp_def, pt],
      by rw [hscope], by rw [hscope], by rw [hscope]; exact (ofSig_parts convOk).2,
      by rw [hscope]; simp only [List.map_map, Function.comp_def]
         rw [← pt, List.map_reverse, List.map_reverse, List.map_map]; congr 1
         exact List.map_congr_left fun v h => by simp [pw v h]⟩
  have fnP : Borrow.NoAlias.Premises e.core (callSites e.fn.body) e.fn e.vals :=
    ⟨by rw [prem.sameWidth]; exact prem.checked.1, by rw [prem.sameWidth]; exact prem.checked.2,
      callView_refFree hv, prem.calleesRefFree⟩
  refine ⟨bodyOk, fits, workFits, typed, borrowOk, hag,
    ⟨prem.callees, prem.externs, prem.syscalls, prem.sameOracle⟩,
    ((fQ.trans fI).inv invP).realloc (invP.allocated.grow g₂), fun visit mem' => ?_,
    fun t ht => by rw [tyIs t ht]; exact dOk⟩
  have fnMem : visit ∈ Borrow.NoAlias.fnVisits e.core e.fn e.vals e.world := by
    unfold Borrow.NoAlias.fnVisits; rw [hen]; exact mem'
  exact ⟨by simpa [prem.sameWidth] using
      Borrow.NoAlias.statement e.core _ e.fn e.vals e.world fnP visit fnMem,
    Borrow.NoAlias.valueNoEscape e.core _ e.fn e.vals e.world fnP visit fnMem⟩

private theorem fn_hidden_targets_eq {conv : Convention} {own : FnLabels} {inst' : Nat → Bool}
    (ok₁ : e₁.Ok) (ok₂ : e₂.Ok) (hc₁ : e₁.conv = conv) (hc₂ : e₂.conv = conv)
    (hslices : slicesFit own.slices e₁.fn.sig.params = true) (heqFn : e₁.fn = e₂.fn)
    (sameSpans : e₁.view.spans = e₂.view.spans)
    (fit₁ : TypeSound.Each TypeSound.PassedFits e₁.fn.sig.params e₁.vals)
    (fit₂ : TypeSound.Each TypeSound.PassedFits e₂.fn.sig.params e₂.vals)
    (shape : ShapeAgree (own.at inst').slices e₁.vals e₂.vals) :
    e₁.run.hidden = e₂.run.hidden ∧ e₁.run.targets = e₂.run.targets := by
  have hlen := argsView_spans_length .w64 e₁.mem e₂.mem conv.params e₁.fn.sig.params
    e₁.vals e₂.vals _ _ (by simpa [Lower.Sim.Entry.args, hc₁] using ok₁.parts.2.1)
    (by simpa [Lower.Sim.Entry.args, hc₂, heqFn] using ok₂.parts.2.1)
  have hsp := ok₁.parts.2.2.2.2.symm.trans (sameSpans.trans ok₂.parts.2.2.2.2)
  have hargs : e₁.args.spans = e₂.args.spans :=
    List.append_inj_left hsp (by simpa [Lower.Sim.Entry.args, hc₁, hc₂, heqFn] using hlen)
  have hhid : e₁.run.hidden = e₂.run.hidden := by
    dsimp only [Lower.Sim.Entry.run]
    by_cases hhc : e₁.hiddenCount = 1
    · have hhc2 : e₂.hiddenCount = 1 := by simpa [Lower.Sim.Entry.hiddenCount, hc₁, hc₂] using hhc
      simp only [hhc, hhc2, ↓reduceIte]
      have hhs := List.append_inj_right hsp (by simpa [Lower.Sim.Entry.args, hc₁, hc₂, heqFn] using hlen)
      have ⟨_, hres⟩ : ∃ bytes, conv.result = .hidden bytes := by
        dsimp only [Lower.Sim.Entry.hiddenCount] at hhc; rw [hc₁] at hhc
        cases hr : conv.result <;> simp_all
      rw [hc₁, hc₂] at hhs
      cases h1 : e₁.words <;> cases h2 : e₂.words <;> simp [Lower.hiddenSpan, hres, h1, h2] at hhs ⊢
      exact hhs
    · have hhc2 : e₂.hiddenCount ≠ 1 := by simpa [Lower.Sim.Entry.hiddenCount, hc₁, hc₂] using hhc
      simp [hhc, hhc2]
  exact ⟨hhid, by
    simp only [Lower.Sim.Entry.run, hargs, heqFn]; congr 1
    exact targetCells_eq_of_shapeAgree e₂.fn.sig.params e₁.vals e₂.vals e₂.args.spans
      (heqFn ▸ fit₁) fit₂ (ShapeAgree.congr (LabelSound.slicesFit_iff (heqFn ▸ hslices)) shape)⟩

private theorem unpack_fn_checks {labels : Callee → Option FnLabels} {env : Oracle → Core.Env}
    {fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace}
    {f : Core.Fn} {own : FnLabels} {conv : Convention}
    (ctPrem : CtPremises labels env fnLeak f own) (convOk : Convention.ofSig .w64 f.sig = .ok conv)
    (hchkFn : Check.fn .w64 (callSites f.body) f = .ok ()) :
    let ctx : Check.Ctx := ⟨.w64, f.sig.params.reverse.map (⟨·, .param⟩), f.sig.result, false,
      callSites f.body⟩
    (∃ tyB, Check.typeOf ctx f.body = .ok tyB ∧ ∀ t, tyB = some t → t = f.sig.result) ∧
      (∃ r, Borrow.borrowExp ctx [] [] f.body = .ok r) := by
  refine ⟨?_, ?_⟩
  · simp only [Check.fn, convOk] at hchkFn; split at hchkFn <;> try cases hchkFn
    · exact ⟨_, ‹_›, by simp⟩
    · (split at hchkFn <;> try cases hchkFn)
      exact ⟨_, ‹_›, fun _ h' => by cases h'; exact beq_iff_eq.1 ‹_›⟩
  · have h := ctPrem.borrowed; unfold Borrow.fn at h; dsimp only at h; repeat' split at h
    all_goals first
      | exact ⟨_, (Borrow.borrowExp_inLoop _ false [] [] [] f.body).symm.trans ‹_›⟩
      | simp only [bind, Except.bind, reduceCtorEq] at h

private theorem entry_preamble {params : Params} {a₁ a₂ : Alloc}
    {tempCode bodyCode ret : Flat.Stmt} {dest : Dest} {src : Src} {en₁ en₂ : EntryCells}
    (hef : e₂.fn = e₁.fn) (hc : e₂.conv = e₁.conv) (hda : e₁.dataAddr = e₂.dataAddr)
    (hctx₁ : e₁.flat = lctx₁.ctx) (hctx₂ : e₂.flat = lctx₂.ctx)
    (ok₁ : e₁.Ok) (ok₂ : e₂.Ok) (hen₁ : Core.entryCells e₁.fn.sig.params e₁.vals 0 = some en₁)
    (hen₂ : Core.entryCells e₁.fn.sig.params e₂.vals 0 = some en₂)
    (paramsOk : lowerParams .w64 e₁.fn.body e₁.fn.sig.params e₁.conv.params e₁.hiddenCount
      e₁.fn.sig.params.length { nextSlot := e₁.conv.argWords } = .ok (params, a₁))
    (tempOk : tempFor .w64 e₁.fn.sig.result a₁ = .ok ((tempCode, dest, src), a₂))
    (fitsP₁ : a₁.dataMax ≤ e₁.flatFn.dataBytes) (fitsP₂ : a₁.dataMax ≤ e₂.flatFn.dataBytes)
    (fitsT₁ : a₂.dataMax ≤ e₁.run.dataBytes) (fitsT₂ : a₂.dataMax ≤ e₂.run.dataBytes)
    (hbody : e₁.flatFn.body = seqs [params.entry, tempCode, entryInitCode dest, bodyCode, ret]) :
    let scope : Lower.Scope := ⟨.w64, params.vars.reverse, false, e₁.fn.sig.result, e₁.conv.result, 0⟩
    ∃ fstP₁ fstP₂ fstQ₁ fstQ₂ fst₂₁ fst₂₂,
      params.vars.map (·.ty) = e₁.fn.sig.params ∧ (∀ v ∈ params.vars, v.writable = false) ∧
      TempSrc .w64 e₁.fn.sig.result dest src ∧
      Inv e₁.run scope a₁ ⟨en₁.params.reverse ++ en₁.targets.reverse, e₁.world, 0⟩ fstP₁ ∧
      Inv e₂.run scope a₁ ⟨en₂.params.reverse ++ en₂.targets.reverse, e₂.world, 0⟩ fstP₂ ∧
      OnlyFresh a₁ fstP₁ fstQ₁ ∧ OnlyFresh a₁ fstP₂ fstQ₂ ∧
      OnlyFresh a₁ fstQ₁ fst₂₁ ∧ OnlyFresh a₁ fstQ₂ fst₂₂ ∧
      DestOk e₁.run scope a₂ fst₂₁ e₁.fn.sig.result dest ∧
      DestOk e₂.run scope a₂ fst₂₂ e₁.fn.sig.result dest ∧
      DestAgree a₂ dest fst₂₁ fst₂₂ ∧ DestNotCell e₁.run e₂.run scope dest ∧
      (∀ {fE₁ fE₂ : Nat} {oE₁ oE₂ : Flat.Outcome 64},
        Flat.exec lctx₁.ctx fE₁ e₁.flatFn.body e₁.start = oE₁ → oE₁ ≠ .outOfFuel → oE₁ ≠ .stuck →
        Flat.exec lctx₂.ctx fE₂ e₁.flatFn.body e₂.start = oE₂ → oE₂ ≠ .outOfFuel → oE₂ ≠ .stuck →
        (∃ f₁, Flat.exec lctx₁.ctx f₁ (seqs [bodyCode, ret]) fst₂₁ = oE₁) ∧
        (∃ f₂, Flat.exec lctx₂.ctx f₂ (seqs [bodyCode, ret]) fst₂₂ = oE₂)) ∧
      (SameLeak lctx₁ lctx₂ (seqs [bodyCode, ret]) fst₂₁ fst₂₂ →
        SameLeak lctx₁ lctx₂ e₁.flatFn.body e₁.start e₂.start) := by
  have hhc2 : e₂.hiddenCount = e₁.hiddenCount := by simp [Lower.Sim.Entry.hiddenCount, hc]
  obtain ⟨pt₁, pw₁, fstP₁, reachP₁, invP₁⟩ := ok₁.paramsInv hen₁ paramsOk fitsP₁
  obtain ⟨_, _, fstP₂, reachP₂, invP₂⟩ := ok₂.paramsInv (hef ▸ hen₂)
    (by simpa [hef, hc, hhc2] using paramsOk) fitsP₂
  dsimp only [Lower.Sim.Entry.scope] at invP₁ invP₂
  have invP₂' : Inv e₂.run ⟨.w64, params.vars.reverse, false, e₁.fn.sig.result, e₁.conv.result, 0⟩
      a₁ ⟨en₂.params.reverse ++ en₂.targets.reverse, e₂.world, 0⟩ fstP₂ := by simpa [hef, hc] using invP₂
  obtain ⟨sl_params, hagP⟩ := SafeFlatBr.reaches (lctx₁ := lctx₁) (lctx₂ := lctx₂)
    (fst₁ := e₁.start) (fst₂ := e₂.start) (safe_lowerParams paramsOk)
    ⟨hda, fun _ => False.elim⟩ (hctx₁ ▸ reachP₁) (hctx₂ ▸ reachP₂)
  obtain ⟨home, shapeT, srcIs⟩ := tempFor_shape tempOk
  obtain ⟨fstQ₁, reachQ₁, freshQ₁, temp₁⟩ := letHome invP₁ (nv := ⟨e₁.fn.sig.result, home, true⟩) shapeT fitsT₁
  obtain ⟨fstQ₂, reachQ₂, freshQ₂, temp₂⟩ := letHome invP₂' (nv := ⟨e₁.fn.sig.result, home, true⟩) shapeT fitsT₂
  have rQ₁ : Reaches lctx₁.ctx tempCode fstP₁ fstQ₁ := hctx₁ ▸ (reachQ₁ : Reaches e₁.flat _ _ _)
  have rQ₂ : Reaches lctx₂.ctx tempCode fstP₂ fstQ₂ := hctx₂ ▸ (reachQ₂ : Reaches e₂.flat _ _ _)
  obtain ⟨sfTemp, htempMem, htempAbove⟩ := safe_tempFor (pub := fun _ => False) tempOk
  obtain ⟨sl_temp, hagQ⟩ := SafeFlatBr.reaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) sfTemp hagP rQ₁ rQ₂
  let scope : Lower.Scope := ⟨.w64, params.vars.reverse, false, e₁.fn.sig.result, e₁.conv.result, 0⟩
  obtain ⟨fst₂₁, fst₂₂, freshI₁, freshI₂, reachI₁, reachI₂, sl_init, hd_start, d₁, d₂⟩ :=
    entry_init_dest (e₁ := e₁) (e₂ := e₂) (lctx₁ := lctx₁) (lctx₂ := lctx₂) (scope := scope)
      htempAbove temp₁.dest temp₂.dest
      ⟨fun a o hd => ⟨hagQ.2 a (by simp [hd]), (htempMem a o hd).2.2⟩,
       fun g hd => (temp₁.dest.below g (by simp [destSlots, hd])).1⟩
  have hnc : DestNotCell e₁.run e₂.run scope dest := fun a _ hd =>
    ⟨fun c hc hm => by have := (invP₁.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, hm⟩)).1
                       have := htempAbove a (by simp [destSlots, hd]); omega,
     fun c hc hm => by have := (invP₂'.allocated.slots a (List.mem_flatMap.2 ⟨c, hc, hm⟩)).1
                       have := htempAbove a (by simp [destSlots, hd]); omega⟩
  refine ⟨_, _, _, _, fst₂₁, fst₂₂, pt₁, pw₁, srcIs, invP₁, invP₂', freshQ₁, freshQ₂, freshI₁, freshI₂,
    d₁, d₂, hd_start, hnc, ?_, fun sl_end => by
      rw [hbody]
      exact SameLeak.seq_normal (hctx₁ ▸ reachP₁) (hctx₂ ▸ reachP₂) sl_params
        (SameLeak.seq_normal rQ₁ rQ₂ sl_temp (SameLeak.seq_normal reachI₁ reachI₂ sl_init sl_end))⟩
  intro _ _ _ _ he₁ hne₁ hns₁ he₂ hne₂ hns₂; rw [hbody] at he₁ he₂
  obtain ⟨_, he₁⟩ := exec_seq_not_stuck he₁ hne₁ hns₁ (hctx₁ ▸ reachP₁)
  obtain ⟨_, he₁⟩ := exec_seq_not_stuck he₁ hne₁ hns₁ rQ₁
  obtain ⟨_, he₁⟩ := exec_seq_not_stuck he₁ hne₁ hns₁ reachI₁
  obtain ⟨_, he₂⟩ := exec_seq_not_stuck he₂ hne₂ hns₂ (hctx₂ ▸ reachP₂)
  obtain ⟨_, he₂⟩ := exec_seq_not_stuck he₂ hne₂ hns₂ rQ₂
  obtain ⟨_, he₂⟩ := exec_seq_not_stuck he₂ hne₂ hns₂ reachI₂
  exact ⟨⟨_, he₁⟩, ⟨_, he₂⟩⟩

private theorem unpack_lowerFn {f : Core.Fn} {flatFn : Flat.Fn} {conv : Convention}
    (convOk : Convention.ofSig .w64 f.sig = .ok conv) (lowered : lowerFn .w64 f = .ok flatFn) :
    ∃ (params : Params) (a₁ a₂ a₃ a₄ : Alloc) (tempCode bodyCode ret : Flat.Stmt)
      (dest : Dest) (src : Src),
      let scope : Lower.Scope := ⟨.w64, params.vars.reverse, false, f.sig.result, conv.result, 0⟩
      lowerParams .w64 f.body f.sig.params conv.params
        (match conv.result with | .hidden _ => 1 | _ => 0) f.sig.params.length
        { nextSlot := conv.argWords } = .ok (params, a₁) ∧
      tempFor .w64 f.sig.result a₁ = .ok ((tempCode, dest, src), a₂) ∧
      lowerExp scope f.body dest a₂ = .ok (bodyCode, a₃) ∧
      emitReturn scope src a₃ = .ok (ret, a₄) ∧
      flatFn.params = conv.argWords ∧ flatFn.dataBytes = Layout.roundUp a₄.dataMax a₄.dataAlign ∧
      flatFn.work = a₄.work ∧
      flatFn.body = seqs [params.entry, tempCode, entryInitCode dest, bodyCode, ret] := by
  simp only [lowerFn, convOk, bind, Except.bind, pure, Except.pure] at lowered
  split at lowered; · cases lowered
  rename_i _ _ runOk; simp only [Except.ok.injEq, StateT.run] at lowered runOk
  obtain ⟨params, a₁, paramsOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨⟨tempCode, dest, src⟩, a₂, tempOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨bodyCode, a₃, bodyOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨ret, a₄, retOk, runOk⟩ := M.bind_ok.1 runOk; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 runOk
  subst lowered
  exact ⟨params, a₁, a₂, a₃, a₄, tempCode, bodyCode, ret, dest, src,
    paramsOk, tempOk, bodyOk, retOk, rfl, rfl, rfl, rfl⟩

private theorem unpack_meaning {ctx : Core.Ctx} {f : Core.Fn} {args : List Val} {w : World}
    {r : Core.CallResult} (hm : f.meaning ctx args w = some r) :
    ∃ en out v, Core.entryCells f.sig.params args 0 = some en ∧
      f.body.eval ctx ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩ = some out ∧
      out.signal.result = some v := by
  simp only [Fn.meaning] at hm
  (split at hm <;> try (cases hm; done)); (split at hm <;> try (cases hm; done))
  (split at hm <;> try (cases hm; done)); exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
end FnHelpers

/-- Lowering a constant-time checked function to Flat preserves leakage noninterference. -/
public theorem lowerFn_ct_sound
    (lctx₁ lctx₂ : Flat.LeakCtx 64) (env : Oracle → Core.Env)
    (fnLeak : Oracle → String → List Val → World → Option Core.Leakage.LeakTrace)
    (o₁ o₂ : Oracle) (f : Core.Fn) (flatFn : Flat.Fn) (own : FnLabels)
    (dataAddr : Nat) (free : Nat → Bool)
    (hsl : lctx₁.labels = lctx₂.labels)
    (henv : env o₁ = env o₂)
    (hagree : OraclesAgree lctx₁.labels o₁ o₂)
    (lowered : lowerFn .w64 f = .ok flatFn)
    (ctPrem : CtPremises lctx₁.labels env fnLeak f own)
    (ctLow : ctLowerFnOk lctx₁.labels f own = true)
    (prem₁ : Lower.Premises .w64 ⟨.w64, env o₁, o₁⟩ lctx₁.ctx f flatFn dataAddr free)
    (prem₂ : Lower.Premises .w64 ⟨.w64, env o₂, o₂⟩ lctx₂.ctx f flatFn dataAddr free)
    (fcallees : FlatCalleesLeak lctx₁ lctx₂ f.body)
    (inst : Nat → Bool)
    {conv : Convention}
    (convOk : Convention.ofSig .w64 f.sig = .ok conv)
    {args₁ args₂ : List Val} {w₁ w₂ : World}
    {words₁ words₂ : List Nat} {mem₁ mem₂ : Memory}
    {r₁ r₂ : Core.CallResult} {fuel₁ fuel₂ : Nat} {tr₁ tr₂ : Flat.LeakTrace}
    (pub : PublicAgree (own.at inst).params args₁ args₂)
    (trace : publicTrace lctx₁.labels w₁ = publicTrace lctx₁.labels w₂)
    (shape : ShapeAgree (own.at inst).slices args₁ args₂)
    (fit₁ : TypeSound.Each TypeSound.PassedFits f.sig.params args₁)
    (fit₂ : TypeSound.Each TypeSound.PassedFits f.sig.params args₂)
    (small₁ : ∀ w ∈ words₁, w < 2 ^ 64)
    (small₂ : ∀ w ∈ words₂, w < 2 ^ 64)
    (view₁ : (Lower.callView .w64 f.sig conv args₁ words₁ mem₁).represents = true)
    (view₂ : (Lower.callView .w64 f.sig conv args₂ words₂ mem₂).represents = true)
    (sameSpans :
      (Lower.callView .w64 f.sig conv args₁ words₁ mem₁).spans =
        (Lower.callView .w64 f.sig conv args₂ words₂ mem₂).spans)
    (freeOk₁ : ∀ a, free a = true → (mem₁.regions.any fun r => r.contains a) = false)
    (freeOk₂ : ∀ a, free a = true → (mem₂.regions.any fun r => r.contains a) = false)
    (m₁ : f.meaning ⟨.w64, env o₁, o₁⟩ args₁ w₁ = some r₁)
    (m₂ : f.meaning ⟨.w64, env o₂, o₂⟩ args₂ w₂ = some r₂)
    (lk₁ : Flat.Fn.leak lctx₁ flatFn fuel₁ dataAddr w₁ (words₁.map (BitVec.ofNat 64)) mem₁ = some tr₁)
    (lk₂ : Flat.Fn.leak lctx₂ flatFn fuel₂ dataAddr w₂ (words₂.map (BitVec.ofNat 64)) mem₂ = some tr₂) :
    tr₁ = tr₂ := by
  have _ := henv
  obtain ⟨hat_congr, ptlen, hslices, ⟨_, hbody_chk⟩, hlow_at⟩ := ct_inst_congr ctPrem ctLow inst
  rw [hat_congr] at pub shape
  generalize (fun v => ((List.range own.vars).map inst).getD v false) = inst'
    at pub shape hbody_chk hlow_at
  obtain ⟨params, a₁, a₂, a₃, a₄, tempCode, bodyCode, ret, dest, src,
      paramsOk, tempOk, bodyOk, retOk, hparams, hbytes, hwork, hbody⟩ := unpack_lowerFn convOk lowered
  obtain ⟨en₁, out₁, _, hen₁, evalBody₁, sigResult₁⟩ := unpack_meaning m₁
  obtain ⟨en₂, out₂, _, hen₂, evalBody₂, _⟩ := unpack_meaning m₂
  let e₁ : Lower.Sim.Entry .w64 :=
    ⟨⟨.w64, env o₁, o₁⟩, lctx₁.ctx, f, flatFn, dataAddr, free, conv, args₁, w₁, words₁, mem₁⟩
  let e₂ : Lower.Sim.Entry .w64 :=
    ⟨⟨.w64, env o₂, o₂⟩, lctx₂.ctx, f, flatFn, dataAddr, free, conv, args₂, w₂, words₂, mem₂⟩
  have ok₁ : e₁.Ok := ⟨prem₁.sameWidth, convOk, small₁, view₁, freeOk₁, prem₁.placed.2.1, prem₁.placed.2.2⟩
  have ok₂ : e₂.Ok := ⟨prem₂.sameWidth, convOk, small₂, view₂, freeOk₂, prem₂.placed.2.1, prem₂.placed.2.2⟩
  have g₁ := grows_lowerParams .w64 f.body _ _ _ _ _ _ _ paramsOk
  have g₂ := grows_tempFor .w64 f.sig.result _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ bodyOk; have g₄ := grows_emitReturn _ src _ _ _ retOk
  have fitsAt : ∀ (e : Lower.Sim.Entry .w64), e.flatFn = flatFn →
      ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e.run.dataBytes := fun e he a g => by
    simp only [Lower.Sim.Entry.run, he]; have al := (g₁.trans (g₂.trans (g₃.trans g₄))).align
    exact hbytes.symm ▸ Nat.le_trans g.size (Layout.roundUp_ge _ _ (by simp only at al; omega))
  obtain ⟨hhidden, htargets⟩ := fn_hidden_targets_eq ok₁ ok₂ rfl rfl hslices rfl sameSpans fit₁ fit₂ shape
  obtain ⟨_, _, _, _, _, _, pt₁, pw₁, srcIs, invP₁, invP₂, freshQ₁, freshQ₂, freshI₁, freshI₂,
      d₁, d₂, hd_start, hnc, hstep, hwrap⟩ :=
    entry_preamble (e₁ := e₁) (e₂ := e₂) (lctx₁ := lctx₁) (lctx₂ := lctx₂)
      (bodyCode := bodyCode) (ret := ret) rfl rfl rfl rfl rfl ok₁ ok₂ hen₁ hen₂ paramsOk tempOk
      (fitsAt e₁ rfl _ (g₂.trans (g₃.trans g₄))) (fitsAt e₂ rfl _ (g₂.trans (g₃.trans g₄)))
      (fitsAt e₁ rfl _ (g₃.trans g₄)) (fitsAt e₂ rfl _ (g₃.trans g₄)) (by simp [e₁, hbody])
  obtain ⟨⟨tyB, typed, tyIs⟩, borrowOk⟩ :=
    unpack_fn_checks ctPrem convOk (by simpa [prem₁.sameWidth] using prem₁.checked.1)
  let low : Lowered := ⟨⟨.w64, params.vars.reverse, false, f.sig.result, conv.result, 0⟩, dest, a₂, a₃, bodyCode⟩
  have before₁ := entry_before (e := e₁) (low := low) prem₁ rfl convOk view₁ hen₁ bodyOk
    (fitsAt e₁ rfl _ g₄) (by show _ ≤ flatFn.work; rw [hwork]; exact g₄.work)
    typed tyIs borrowOk pt₁ pw₁ g₂ invP₁ freshQ₁ freshI₁ d₁
  have before₂ := entry_before (e := e₂) (low := low) prem₂ rfl convOk view₂ hen₂ bodyOk
    (fitsAt e₂ rfl _ g₄) (by show _ ≤ flatFn.work; rw [hwork]; exact g₄.work)
    typed tyIs borrowOk pt₁ pw₁ g₂ invP₂ freshQ₂ freshI₂ d₂
  have srel := LabelSound.start_rel (by simp [FnLabels.at, ptlen]) pub
    (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) shape)
    (fit₁.mem fun _ _ h => h.refFree) (fit₂.mem fun _ _ h => h.refFree) hen₁ hen₂ trace
  have fnTyped : ∀ {o : Oracle} {args : List Val} {w : World} {en : EntryCells},
      TypeSound.Each TypeSound.PassedFits f.sig.params args → Core.entryCells f.sig.params args 0 = some en →
      ∀ x ∈ Borrow.NoAlias.visits ⟨.w64, env o, o⟩ f.body ⟨en.params.reverse ++ en.targets.reverse, w, 0⟩,
        TypeSound.Typed ⟨.w64, env o, o⟩ x := fun {o _ _ _} fit hen => by
    simpa only [Borrow.NoAlias.fnVisits, hen] using TypeSound.fn_typed (ctx := ⟨.w64, env o, o⟩)
      ⟨ctPrem.checked, ctPrem.borrowed, fun s sg m => ctPrem.fits s sg m o,
        fun s _ => ctPrem.envOk.refFree s o⟩ fit
  have ⟨_, sl_body⟩ := lowerExp_sameLeak f.body
    (cells := LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst')))
    ⟨before₁.inv, before₂.inv, srel, entryCells_ref_val_eq f.sig.params
      (own.paramTreesList.map (·.at inst')) args₁ args₂ en₁ en₂ (by simp [ptlen])
      (ShapeAgree.congr (LabelSound.slicesFit_iff hslices) shape) hen₁ hen₂,
      hsl, rfl, rfl, before₁.inv.dataAddr.trans before₂.inv.dataAddr.symm, hhidden, htargets, rfl⟩
    ⟨rfl, rfl, ctPrem.envOk, LabelSound.externs_noninterfere .w64 lctx₁.labels, hagree, fcallees,
      fun sym sg m own' inst'' hown => ctPrem.callees sym sg m own' hown inst''⟩
    ⟨before₁, evalBody₁, fnTyped fit₁ hen₁⟩ ⟨before₂, evalBody₂, fnTyped fit₂ hen₂⟩
    hbody_chk hlow_at hd_start hnc
  obtain ⟨_, fin₁⟩ := expSim_w64 f.body e₁.run _ _ _ _ _ before₁ evalBody₁
  obtain ⟨_, fin₂⟩ := expSim_w64 f.body e₂.run _ _ _ _ _ before₂ evalBody₂
  obtain ⟨htr₁, _, he₁, hne₁, hns₁⟩ := leakTrace_of_fnLeak (by rw [List.length_map, ok₁.parts.1, hparams])
    (enterFrame_of_free mem₁ dataAddr flatFn.dataBytes fun a lo hi => freeOk₁ a (prem₁.placed.2.1 a lo hi)) lk₁
  obtain ⟨htr₂, _, he₂, hne₂, hns₂⟩ := leakTrace_of_fnLeak (by rw [List.length_map, ok₂.parts.1, hparams])
    (enterFrame_of_free mem₂ dataAddr flatFn.dataBytes fun a lo hi => freeOk₂ a (prem₂.placed.2.1 a lo hi)) lk₂
  obtain ⟨⟨_, he₁⟩, ⟨_, he₂⟩⟩ := hstep he₁ hne₁ hns₁ he₂ hne₂ hns₂
  exact (hwrap (fn_body_ret_sameLeak (scope := low.scope) rfl rfl rfl ctPrem hagree g₃
    (fun _ hr => by have : 0 < conv.argWords := by simp only [Convention.argWords, hr]; omega
                    have := (g₁.trans (g₂.trans g₃)).slots; simp only at this; omega)
    hhidden rfl rfl rfl srcIs retOk sigResult₁ hd_start hnc srel evalBody₁ evalBody₂
    (fnTyped fit₁ hen₁) (fnTyped fit₂ hen₂) hbody_chk fin₁ fin₂ he₁ hne₁ hns₁ he₂ hne₂ hns₂
    sl_body)).leak_eq htr₁ htr₂

end Millipede.LowerCt
