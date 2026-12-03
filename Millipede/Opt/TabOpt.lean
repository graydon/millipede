module

public import Millipede.Opt.TabInline

@[expose] public section

/-!
# The optimiser over a table

`Config.optimizeT` runs the passes of a configuration as `Config.optimize` does, on a program in a
closed table of distinct names, and visits each function of the table once per pass. Its state is a
program in a table with its bounds, a program after `inline` that waits for `fold`, or a plain
program. A pass that cannot be done through the table, such as a pass other than `fold` after
`inline`, or `inline` whose call sites are not good, turns the state into the plain program, on
which the remaining passes run as in `Config.optimize`. `Config.optimizeT_prog` proves that the
program of the final state is `Config.optimize`'s.

## Theorem map

`Config.optimizeT_prog` is the headline: the table optimiser's final program is
`Config.optimize`'s. It rests on one lemma per transition, `sweepStep_prog`, `inlStep_prog`,
`foldStep_prog`, `stepTab_prog` and `step_prog`, and on `applyAll_prog` and `rounds_prog` for a
list of passes and for rounds. `T1_closed` says that the table after `inline` and `fold` is
closed.
-/

namespace Millipede.Opt

open Millipede

/-! ## The passes with their table forms -/

/-- How a pass is applied to a program in a table: by its sweeps, as `fold`, or as `inline`. -/
inductive PassKind where
  | sweeps (l : List Sweep)
  | fold
  | inline (nl : List String)

/-- What a pass of kind `k` does to a term. -/
def PassKind.run : PassKind → {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Exp [] varTypes t
  | .sweeps l, _, _, e => Sweep.runs l e
  | .fold, _, _, e => foldPass.run e
  | .inline nl, _, _, e => e.bu (inlineRule nl)

/-- A registered pass with the way it is applied to a program in a table. This is a mix: `pass`
and `kind` are data and `hrun` a proof. -/
structure PassT where
  /-- the pass -/
  pass : Pass
  /-- how the pass is applied to a table -/
  kind : PassKind
  /-- the table form computes the pass -/
  hrun : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), pass.run e = kind.run e

/-- The registry of passes with their table forms, where `inline` leaves the callees `nl` called. -/
def registryT (nl : List String) : List PassT :=
  [⟨inlinePass nl, .inline nl, fun _ => rfl⟩, ⟨foldPass, .fold, fun _ => rfl⟩,
   ⟨dcePass, .sweeps [dceSweep], fun _ => rfl⟩, ⟨strengthPass, .sweeps [strengthSweep], fun _ => rfl⟩,
   ⟨scPass, .sweeps [scSweep, scSweep], fun _ => rfl⟩]

theorem registryT_pass (nl : List String) : (registryT nl).map (·.pass) = registry nl := rfl

/-- The passes of a configuration with their table forms. -/
def Config.passesT (o : Config) : List PassT :=
  (registryT o.noInline).filter (o.on.contains ·.pass.switch)

/-- The passes of a configuration that run under `costModel`, with their table forms. -/
def Config.passesTAt (o : Config) (costModel : CostModel) : List PassT := o.passesT.filter (·.pass.costOk costModel)

theorem Config.passesT_map (o : Config) : o.passesT.map (·.pass) = o.passes := by
  simp only [Config.passesT, Config.passes, ← registryT_pass o.noInline, List.filter_map]
  rfl

theorem Config.passesTAt_map (o : Config) (costModel : CostModel) :
    (o.passesTAt costModel).map (·.pass) = o.passesAt costModel := by
  simp only [Config.passesTAt, Config.passesAt, ← o.passesT_map, List.filter_map]
  rfl

/-! ## A program after `inline` -/

/-- The program `q` after `inline`, which leaves the callees `nl` called. -/
abbrev inlProg (nl : List String) (q : Program) : Program := (inlinePass nl).onProg q

/-- A program in a table after `inline`, with what `fold` needs next: the memo of `inline`, `init`
and `step` after `inline` with their call sites folded by `F3`, which are in `T1`, the proof that
the call sites of every function of the table are good after `inline`, and the bounds of the
inlined program. This is a mix: `nl`, `tp`, `M`, `initInl`, `stepInl` and `bounds` are data, each
value carrying the proof of what it equals, and `initInT`, `stepInT` and `good` are proofs. -/
structure InlProg (costModel : CostModel) (frameModel : FrameModel) where
  /-- the callees that `inline` leaves called -/
  nl : List String
  /-- the program in its table before `inline` -/
  tp : TabProg
  /-- the memo of `inline` over the table -/
  M : Memo tp.table (IV.Rel nl costModel frameModel tp.table)
  /-- `init` after `inline`, with its call sites folded by `F3` -/
  initInl : {x : Exp [] [] tp.prog.State // x = (tp.prog.init.bu (inlineRule nl)).mapCalls F3}
  /-- `step` after `inline`, with its call sites folded by `F3` -/
  stepInl : {x : Exp [] [tp.prog.State] tp.prog.State // x = (tp.prog.step.bu (inlineRule nl)).mapCalls F3}
  /-- `init`'s call sites are in the inlined table -/
  initInT : initInl.1.InT (T1 nl tp.table)
  /-- `step`'s call sites are in the inlined table -/
  stepInT : stepInl.1.InT (T1 nl tp.table)
  /-- the call sites of every function of the table are in the inlined table after `inline` -/
  good : ∀ n f, tp.table.get? n = some f → ((BI nl f.body).mapCalls F3).InT (T1 nl tp.table)
  /-- the bounds of the inlined program -/
  bounds : {b : Nat × Nat × Nat // b = (inlProg nl tp.prog).bounds costModel frameModel}

/-- `T1` as a list, with each body from the memo. -/
def InlProg.table {costModel : CostModel} {frameModel : FrameModel} (ip : InlProg costModel frameModel) :
    {T' : FnTable // T' = T1 ip.nl ip.tp.table} :=
  let L : ILook ip.nl costModel frameModel ip.tp.table := ⟨ip.M.look, ip.M.look_sound⟩
  ⟨ip.tp.table.attach.map fun f =>
      ⟨f.1.name, f.1.params, f.1.ret, (L.inlF3 f.1.name f.1.body (FnTable.get?_of_mem ip.tp.table ip.tp.distinct f.1 f.2)).1⟩, by
    simp only [T1, FnTable.mapDefs]
    conv => rhs; rw [← List.attach_map_subtype_val ip.tp.table]
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, (ILook.inlF3 _ _ _ _).2]
    rfl⟩

theorem T1_closed {nl : List String} {T : FnTable}
    (good : ∀ n f, T.get? n = some f → ((BI nl f.body).mapCalls F3).InT (T1 nl T)) :
    (T1 nl T).Closed := by
  intro n f' hf'
  rw [T1, FnTable.get?_mapDefs, Option.map_eq_some_iff] at hf'
  obtain ⟨f, hf, rfl⟩ := hf'
  intro g hg
  rw [FnDef.map, ← foldNC_j] at hg
  exact good n f hf g (foldNC_calls _ g hg)

/-- The program after `inline` and `fold`, in `T1`. -/
def InlProg.fold {costModel : CostModel} {frameModel : FrameModel} (ip : InlProg costModel frameModel) :
    {tp : TabProg // tp.prog = foldPass.onProg (inlProg ip.nl ip.tp.prog)} :=
  let T' := ip.table
  ⟨{ prog := { ip.tp.prog with init := foldNC ip.initInl.1, step := foldNC ip.stepInl.1 }
     table := T'.1
     distinct := by rw [T'.2, T1, FnTable.distinct_mapDefs]; exact ip.tp.distinct
     closed := by rw [T'.2]; exact T1_closed ip.good
     initInT := by rw [T'.2]; exact fun g hg => ip.initInT g (foldNC_calls _ g hg)
     stepInT := by rw [T'.2]; exact fun g hg => ip.stepInT g (foldNC_calls _ g hg) }, by
    simp only [ip.initInl.2, ip.stepInl.2, foldNC_j, Pass.onProg]; rfl⟩

/-- The program after `inline` in the table of bodies after `inline`, when no call site is inside
an inlined body, so that the program has one body under each name. -/
def InlProg.tab0 {costModel : CostModel} {frameModel : FrameModel} (ip : InlProg costModel frameModel) :
    Option {tp : TabProg // tp.prog = inlProg ip.nl ip.tp.prog} :=
  let L : ILook ip.nl costModel frameModel ip.tp.table := ⟨ip.M.look, ip.M.look_sound⟩
  let bi := L.bt ip.tp.prog.init ip.tp.initInT
  let bs := L.bt ip.tp.prog.step ip.tp.stepInT
  if hg : (ip.tp.table.all fun f => (ip.M.1[f.name]?).any (·.inlInT)) && bi.1.2 && bs.1.2 then
    have hg' := hg
    let T' : {T' : FnTable // T' = ip.tp.table.mapDefs (BI ip.nl)} :=
      ⟨ip.tp.table.attach.map fun f =>
        ⟨f.1.name, f.1.params, f.1.ret, (L.inlDef f.1.name f.1.body (FnTable.get?_of_mem ip.tp.table ip.tp.distinct f.1 f.2)).1⟩, by
        simp only [FnTable.mapDefs]
        conv => rhs; rw [← List.attach_map_subtype_val ip.tp.table]
        rw [List.map_map]
        refine List.map_congr_left fun f _ => ?_
        simp only [Function.comp_apply, (ILook.inlDef _ _ _ _).2]
        rfl⟩
    some ⟨{ prog := { ip.tp.prog with init := bi.1.1, step := bs.1.1 }
            table := T'.1
            distinct := by rw [T'.2, FnTable.distinct_mapDefs]; exact ip.tp.distinct
            closed := by
              rw [T'.2]
              intro n f' hf'
              rw [FnTable.get?_mapDefs, Option.map_eq_some_iff] at hf'
              obtain ⟨f, hf, rfl⟩ := hf'
              simp only [Bool.and_eq_true, List.all_eq_true] at hg
              have hm := hg.1.1 f (List.mem_of_find?_eq_some hf)
              have hn := FnTable.get?_self hf
              cases hv : ip.M.1[f.name]? with
              | none => simp [hv] at hm
              | some v =>
                simp only [hv, Option.any_some] at hm
                exact (ip.M.2 _ v hv f hn).inlInT hm
            initInT := by
              rw [T'.2]; simp only [Bool.and_eq_true] at hg'; exact bi.2.2 hg'.1.2
            stepInT := by
              rw [T'.2]; simp only [Bool.and_eq_true] at hg'; exact bs.2.2 hg'.2 }, by
      simp only [bi.2.1, bs.2.1, inlProg, Pass.onProg]; rfl⟩
  else none

/-! ## The optimiser's state -/

/-- The state of the optimiser: a program in a table with its bounds, a program after `inline`
that waits for `fold`, or a plain program. -/
inductive OptSt (costModel : CostModel) (frameModel : FrameModel) where
  | tab (tp : TabProg) (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel})
  | inl (ip : InlProg costModel frameModel)
  | plain (q : Program)

namespace OptSt

variable {costModel : CostModel} {frameModel : FrameModel}

/-- The program the state stands for. -/
def prog : OptSt costModel frameModel → Program
  | .tab tp _ => tp.prog
  | .inl ip => inlProg ip.nl ip.tp.prog
  | .plain q => q

/-- Whether bounds `b` are within bounds `b₀`, as `Program.Within` compares them. -/
def withinB (b b₀ : Nat × Nat × Nat) : Bool :=
  decide (b.1 ≤ b₀.1) && decide (b.2.1 ≤ b₀.2.1) && decide (b.2.2 ≤ b₀.2.2)

theorem withinB_eq (q p : Program) : withinB (q.bounds costModel frameModel) (p.bounds costModel frameModel) = q.Within costModel frameModel p := rfl

/-- A pass with sweeps `l` applied under the resource guard to a program in a table. -/
def sweepStep (l : List Sweep) (tp : TabProg) (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) :
    OptSt costModel frameModel :=
  let tp' := tp.sweeps l
  let b' := tp'.1.bounds costModel frameModel
  if withinB b'.1 b.1 then .tab tp'.1 b' else .tab tp b

theorem sweepStep_prog (P : Pass) (l : List Sweep)
    (hP : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), P.run e = Sweep.runs l e) (tp : TabProg)
    (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) :
    (sweepStep l tp b).prog = P.apply costModel frameModel tp.prog := by
  have hq : (tp.sweeps l).1.prog = P.onProg tp.prog := by
    rw [(tp.sweeps l).2]; simp only [Pass.onProg, hP]
  have hw : withinB ((tp.sweeps l).1.bounds costModel frameModel).1 b.1 = (P.onProg tp.prog).Within costModel frameModel tp.prog := by
    rw [((tp.sweeps l).1.bounds costModel frameModel).2, b.2, hq, withinB_eq]
  simp only [sweepStep, Pass.apply]
  split <;> rename_i h <;> simp only [prog, hq, ← hw, h, ite_true, Bool.false_eq_true, ite_false]

/-- The state after `inline` on a program in a table, from the memo of `inline`, `init` and `step`
after `inline` with their call sites folded by `F3`, and the inlined program's bounds `b₁`. When
`b₁` is within the program's bounds and every call site is good, the state waits for `fold`. -/
def inlNext (nl : List String) (tp : TabProg) (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel})
    (M : Memo tp.table (IV.Rel nl costModel frameModel tp.table))
    (ji : Built (T1 nl tp.table) ((tp.prog.init.bu (inlineRule nl)).mapCalls F3))
    (js : Built (T1 nl tp.table) ((tp.prog.step.bu (inlineRule nl)).mapCalls F3))
    (b₁ : {b : Nat × Nat × Nat // b = (inlProg nl tp.prog).bounds costModel frameModel}) : OptSt costModel frameModel :=
  if withinB b₁.1 b.1 then
    if hg : (tp.table.all fun f => (M.1[f.name]?).any (·.ok)) && ji.1.2 && js.1.2 then
      have hg' := hg
      .inl ⟨nl, tp, M, ⟨ji.1.1, ji.2.1⟩, ⟨js.1.1, js.2.1⟩,
        ji.2.2 (by simp only [Bool.and_eq_true] at hg'; exact hg'.1.2),
        js.2.2 (by simp only [Bool.and_eq_true] at hg'; exact hg'.2), fun n f hf => by
          simp only [Bool.and_eq_true, List.all_eq_true] at hg
          have hm := hg.1.1 f (List.mem_of_find?_eq_some hf)
          have hn := FnTable.get?_self hf
          cases hv : M.1[f.name]? with
          | none => simp [hv] at hm
          | some v =>
            simp only [hv, Option.any_some] at hm
            exact (M.2 _ v hv f hn).ok hm, b₁⟩
    else .plain (inlProg nl tp.prog)
  else .tab tp b

theorem inlNext_prog (nl : List String) (tp : TabProg)
    (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) (M : Memo tp.table (IV.Rel nl costModel frameModel tp.table))
    (ji : Built (T1 nl tp.table) ((tp.prog.init.bu (inlineRule nl)).mapCalls F3))
    (js : Built (T1 nl tp.table) ((tp.prog.step.bu (inlineRule nl)).mapCalls F3))
    (b₁ : {b : Nat × Nat × Nat // b = (inlProg nl tp.prog).bounds costModel frameModel}) :
    (inlNext nl tp b M ji js b₁).prog = (inlinePass nl).apply costModel frameModel tp.prog := by
  have hw : withinB b₁.1 b.1 = (inlProg nl tp.prog).Within costModel frameModel tp.prog := by rw [b₁.2, b.2]; rfl
  unfold inlNext
  rw [hw]
  simp only [Pass.apply]
  split
  · split <;> rfl
  · rfl

/-- The bounds of a program after `inline`, from the memo of `inline`. -/
def inlBounds {nl : List String} (tp : TabProg) (L : ILook nl costModel frameModel tp.table)
    (ji : Built (T1 nl tp.table) ((tp.prog.init.bu (inlineRule nl)).mapCalls F3))
    (js : Built (T1 nl tp.table) ((tp.prog.step.bu (inlineRule nl)).mapCalls F3)) :
    {b : Nat × Nat × Nat // b = (inlProg nl tp.prog).bounds costModel frameModel} :=
  let hb : Hb := if js.1.1.tailVar 0 then .whole 0 else .copy
  let ci := L.cost .copy tp.prog.init tp.initInT
  let cs := L.cost hb tp.prog.step tp.stepInT
  let si := L.stack tp.prog.init tp.initInT
  let ss := L.stack tp.prog.step tp.stepInT
  -- `main`'s own data counts no callee body, so it is read off the inlined bodies directly
  let mainData := tp.prog.State.size + max ji.1.1.ownData (tp.prog.State.size + js.1.1.ownData)
  ⟨(ci.1, cs.1, frameModel.frame (frameWords (max ji.1.1.slotWords js.1.1.slotWords)) +
      8 * ((mainData + 7) / 8) + max si.1 ss.1), by
    have hhb : hb = (inlProg nl tp.prog).stepHb := by
      simp only [hb, js.2.1, Exp.tailVar_mapCalls, Program.stepHb, inlProg, Pass.onProg]; rfl
    simp only [Program.bounds, ci.2, cs.2, si.2, ss.2, mainData, ji.2.1, js.2.1, Exp.slotWords_mapCalls,
      Exp.ownData_mapCalls, hhb, Program.stackOwn, Program.mainData]
    rfl⟩

/-- `inline` applied under the resource guard to a program in a table. -/
def inlStep (nl : List String) (tp : TabProg) (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) :
    OptSt costModel frameModel :=
  let M := Memo.build tp.closed (imaker (nl := nl) costModel frameModel tp.closed)
  let L : ILook nl costModel frameModel tp.table := ⟨M.look, M.look_sound⟩
  let ji := L.jt tp.prog.init tp.initInT
  let js := L.jt tp.prog.step tp.stepInT
  inlNext nl tp b M ji js (inlBounds tp L ji js)

theorem inlStep_prog (nl : List String) (tp : TabProg)
    (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) :
    (inlStep nl tp b).prog = (inlinePass nl).apply costModel frameModel tp.prog := inlNext_prog ..

/-- `fold` applied under the resource guard to a program after `inline`. -/
def foldStep (ip : InlProg costModel frameModel) : OptSt costModel frameModel :=
  let tp := ip.fold
  let b := tp.1.bounds costModel frameModel
  if withinB b.1 ip.bounds.1 then .tab tp.1 b else .plain (inlProg ip.nl ip.tp.prog)

theorem foldStep_prog (ip : InlProg costModel frameModel) :
    (foldStep ip).prog = foldPass.apply costModel frameModel (inlProg ip.nl ip.tp.prog) := by
  have hw : withinB (ip.fold.1.bounds costModel frameModel).1 ip.bounds.1 =
      (foldPass.onProg (inlProg ip.nl ip.tp.prog)).Within costModel frameModel (inlProg ip.nl ip.tp.prog) := by
    rw [(ip.fold.1.bounds costModel frameModel).2, ip.bounds.2, ip.fold.2]; rfl
  unfold foldStep
  simp only [Pass.apply]
  rw [← hw]
  split <;> simp only [prog, ip.fold.2]

/-- One pass applied under the resource guard to a program in a table. -/
def stepTab (P : PassT) (tp : TabProg) (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) :
    OptSt costModel frameModel :=
  match P.kind with
  | .sweeps l => sweepStep l tp b
  | .fold => sweepStep [foldSweep, foldSweep, foldSweep] tp b
  | .inline nl => inlStep nl tp b

theorem stepTab_prog (P : PassT) (tp : TabProg) (b : {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel}) :
    (stepTab P tp b).prog = P.pass.apply costModel frameModel tp.prog := by
  obtain ⟨pass, kind, hrun⟩ := P
  cases kind with
  | sweeps l => exact sweepStep_prog pass l hrun tp b
  | fold => exact sweepStep_prog pass _ (fun e => (hrun e).trans (foldPass_run e)) tp b
  | inline nl =>
    show (inlStep nl tp b).prog = _
    rw [inlStep_prog]
    simp only [Pass.apply, Pass.onProg, hrun]; rfl

/-- One pass applied under the resource guard. After `inline`, `fold` gives a program in a table
again, and so does any pass when no call site is inside an inlined body. -/
def step (P : PassT) : OptSt costModel frameModel → OptSt costModel frameModel
  | .plain q => .plain (P.pass.apply costModel frameModel q)
  | .tab tp b => stepTab P tp b
  | .inl ip =>
    match P.kind with
    | .fold => foldStep ip
    | _ => match ip.tab0 with
      | some tp => stepTab P tp.1 ⟨ip.bounds.1, by rw [ip.bounds.2, tp.2]⟩
      | none => .plain (P.pass.apply costModel frameModel (inlProg ip.nl ip.tp.prog))

theorem step_prog (P : PassT) (s : OptSt costModel frameModel) : (step P s).prog = P.pass.apply costModel frameModel s.prog := by
  cases s with
  | plain q => rfl
  | tab tp b => exact stepTab_prog P tp b
  | inl ip =>
    obtain ⟨pass, kind, hrun⟩ := P
    have hother : (match ip.tab0 with
        | some tp => stepTab ⟨pass, kind, hrun⟩ tp.1 ⟨ip.bounds.1, by rw [ip.bounds.2, tp.2]⟩
        | none => .plain (pass.apply costModel frameModel (inlProg ip.nl ip.tp.prog))).prog =
        pass.apply costModel frameModel (inlProg ip.nl ip.tp.prog) := by
      split
      · rename_i tp _; rw [stepTab_prog, tp.2]
      · rfl
    cases kind with
    | fold =>
      show (foldStep ip).prog = _
      rw [foldStep_prog]
      simp only [Pass.apply, Pass.onProg, hrun]; rfl
    | sweeps l => exact hother
    | inline _ => exact hother

/-- `applyAll` on the state. -/
def applyAll : List PassT → OptSt costModel frameModel → OptSt costModel frameModel
  | [], s => s
  | P :: Ps, s => applyAll Ps (step P s)

theorem applyAll_prog : ∀ (Ps : List PassT) (s : OptSt costModel frameModel),
    (applyAll Ps s).prog = Opt.applyAll costModel frameModel (Ps.map (·.pass)) s.prog
  | [], _ => rfl
  | P :: Ps, s => by
    simp only [applyAll, List.map_cons, Opt.applyAll, applyAll_prog Ps, step_prog]

/-- `rounds` on the state. -/
def rounds (Ps : List PassT) : Nat → OptSt costModel frameModel → OptSt costModel frameModel
  | 0, s => s
  | n + 1, s => rounds Ps n (applyAll Ps s)

theorem rounds_prog (Ps : List PassT) : ∀ (n : Nat) (s : OptSt costModel frameModel),
    (rounds Ps n s).prog = Opt.rounds costModel frameModel (Ps.map (·.pass)) n s.prog
  | 0, _ => rfl
  | n + 1, s => by simp only [rounds, Opt.rounds, rounds_prog Ps n, applyAll_prog]

/-- The state of a program in a table, or of the plain program when it is not in a closed
table. -/
def start (costModel : CostModel) (frameModel : FrameModel) (p : Program) (T : FnTable) (h : p.Coh T)
    (hd : T.Distinct) : OptSt costModel frameModel :=
  let ix := T.index
  if hc : (T.all fun f => f.body.allIn ix) = true then
    if hi : p.init.allIn ix = true then
      if hst : p.step.allIn ix = true then
        let closed : T.Closed := fun n f hf =>
          Exp.inT_of_allIn f.body (h.1 n f hf)
            (List.all_eq_true.1 hc f (List.mem_of_find?_eq_some hf))
        let tp : TabProg := ⟨p, T, hd, closed, Exp.inT_of_allIn _ h.2.1 hi,
          Exp.inT_of_allIn _ h.2.2 hst⟩
        .tab tp (tp.bounds costModel frameModel)
      else .plain p
    else .plain p
  else .plain p

theorem start_prog (costModel : CostModel) (frameModel : FrameModel) (p : Program) (T : FnTable)
    (h : p.Coh T) (hd : T.Distinct) : (start costModel frameModel p T h hd).prog = p := by
  unfold start; simp only; repeat (first | rfl | split)

end OptSt

/-- `Config.optimize` for a program with a table, which applies the passes to each function of the
table once while the program stays in a table. -/
def Config.optimizeT (o : Config) (costModel : CostModel) (frameModel : FrameModel) (p : Program) (T : FnTable)
    (h : p.Coh T) (hd : T.Distinct) : OptSt costModel frameModel :=
  if o.passes.isEmpty then OptSt.start costModel frameModel p T h hd
  else OptSt.rounds (o.passesTAt costModel) o.rounds (OptSt.start costModel frameModel p T h hd)

theorem Config.optimizeT_prog (o : Config) (costModel : CostModel) (frameModel : FrameModel) (p : Program)
    (T : FnTable) (h : p.Coh T) (hd : T.Distinct) :
    (o.optimizeT costModel frameModel p T h hd).prog = o.optimize costModel frameModel p := by
  unfold Config.optimizeT Config.optimize
  split
  · exact OptSt.start_prog costModel frameModel p T h hd
  · rw [OptSt.rounds_prog, OptSt.start_prog, Config.passesTAt_map]

/-! ## The callees left called across modules -/

/-- The named functions that program `p` reaches, each once: the callees of `init` and `step` and,
in turn, the callees of their bodies. -/
def reachedFns (p : Program) : List FnDef :=
  go 100000 (p.init.calls ++ p.step.calls) []
where
  go : Nat → List FnDef → List FnDef → List FnDef
    | 0, _, acc => acc.reverse
    | _ + 1, [], acc => acc.reverse
    | fuel + 1, f :: todo, acc =>
      if acc.any (·.name == f.name) then go fuel todo acc
      else go fuel (f.body.calls ++ todo) (f :: acc)

/-- The names of the functions that program `p` reaches. -/
def reachedNames (p : Program) : List String := (reachedFns p).map (·.name)

/-- The callees that `inline` leaves called in program `p`, whose functions sit in modules: each
function that a function of another module calls, or that `init` or `step` calls from the
program's module `top`, and that is not declared `inline`. `modOf n` is the module of the
function named `n` and `inl n` says whether it is declared `inline`. -/
def noInlineOf (p : Program) (modOf : String → String) (top : String) (inl : String → Bool) :
    List String :=
  let cross := fun (m : String) (cs : List FnDef) =>
    cs.filterMap fun c => if modOf c.name != m && !inl c.name then some c.name else none
  (cross top (p.init.calls ++ p.step.calls) ++
    (reachedFns p).flatMap fun f => cross (modOf f.name) f.body.calls).eraseDups

end Millipede.Opt
