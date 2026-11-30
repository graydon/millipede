module

public import Millipede.Opt.Memo
public import Millipede.Compile.CostTab

@[expose] public section

/-!
# The Core passes over a table of functions

A sweep applies a rule at every node bottom-up, as `Exp.bu` does, and enters each callee's body at
every call site. `Sweep.top` applies it to a term in a closed table with each callee's rewritten
body taken from a memo, which `Memo.build` fills with each function of the table once. The result
is the rewritten term, and the table of the rewritten program is the table with each body
rewritten, so the program stays in its table.

A program in a closed table of distinct names is a `TabProg`. Its step bounds and stack bound are
computed with each callee visited once, which is what the resource guard of `Pass.apply` compares.

## Theorem map

`Sweep.bu_eq` says that `Sweep.top` computes `Exp.bu` with each callee's body taken from the memo,
and `Sweep.inT_bu` and `Sweep.closed_mapDefs` that the rewritten program stays in the rewritten
table. `foldPass_run` gives `fold` as three sweeps.
-/

namespace Millipede.Opt

open Millipede

/-! ## Tables with rewritten bodies -/

/-- The table with every body rewritten by `g`. -/
def _root_.Millipede.FnTable.mapDefs (g : BodyMap) (T : FnTable) : FnTable := T.map (FnDef.map g)

theorem _root_.Millipede.FnTable.get?_mapDefs (g : BodyMap) (T : FnTable) (n : String) :
    (T.mapDefs g).get? n = (T.get? n).map (FnDef.map g) := by
  simp only [FnTable.mapDefs, FnTable.get?, List.find?_map]
  rfl

theorem _root_.Millipede.FnTable.distinct_mapDefs (g : BodyMap) (T : FnTable) :
    (T.mapDefs g).Distinct ↔ T.Distinct := by
  simp only [FnTable.Distinct, FnTable.mapDefs, List.pairwise_map, FnDef.map_name]

/-- A term in `T` whose call sites are rewritten by `g` is in the table rewritten by `g`. -/
theorem _root_.Millipede.Exp.inT_mapCalls {T : FnTable} (g : BodyMap) {varTypes : List Ty} {t : Ty} {x : Exp [] varTypes t}
    (hx : x.InT T) : (x.mapCalls g).InT (T.mapDefs g) := by
  intro f hf
  rw [Exp.calls_mapCalls, List.mem_map] at hf
  obtain ⟨f₀, h₀, rfl⟩ := hf
  rw [FnDef.map_name, FnTable.get?_mapDefs, hx f₀ h₀]
  rfl

/-! ## Sweeps -/

/-- A rule applied by one sweep, with a form `Rn w` that reads no callee body: it takes the purity
of a callee's rewritten body from `w` of its name. The two agree at a node whose call sites `w`
gets right. This is a mix: `R` and `Rn` are data and `keeps` and `comm` proofs. -/
structure Sweep where
  /-- the rule -/
  R : TermMap
  /-- the rule given the purity of each callee by name -/
  Rn : (String → Bool) → TermMap
  /-- `Rn` makes no call site that its input lacks -/
  keeps : ∀ w, KeepsCalls (Rn w)
  /-- applying `R` after rewriting the callees is applying `Rn w` before, when `w` gives the
  callees' purity -/
  comm : ∀ (w : String → Bool) {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t),
    (∀ f ∈ x.calls, w f.name = (f.body.bu R).pure) →
    R (x.mapCalls (·.bu R)) = (Rn w x).mapCalls (·.bu R)

namespace Sweep

variable (S : Sweep)

/-- The rewrite of a callee's body. -/
abbrev G : BodyMap := fun b => b.bu S.R

/-- What the memo of a sweep holds for a function: its rewritten function and whether the
rewritten body is pure. -/
def Rel (f : FnDef) (v : FnDef × Bool) : Prop := v.1 = f.map S.G ∧ v.2 = (S.G f.body).pure

/-- The purity of a callee's rewritten body, from a lookup. -/
def pureOf (look : String → Option (FnDef × Bool)) (n : String) : Bool :=
  ((look n).map (·.2)).getD false

/-- The rewritten body of a function of the table, from a sound lookup. -/
def site {T : FnTable} (look : String → Option (FnDef × Bool)) (hl : Memo.LookSound T S.Rel look)
    {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {x : Exp [] ps r // x = S.G b} :=
  Memo.body (·.1) S.G (fun _ _ h => h.1) look hl n b h

theorem bu_eq (w : String → Bool) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hw : ∀ f ∈ e.calls, w f.name = (f.body.bu S.R).pure) :
    e.bu S.R = (e.buNC (S.Rn w)).mapCalls S.G :=
  Exp.bu_eq_of S.R (S.Rn w) _ (S.keeps w) (S.comm w) e hw

/-- A term in the table rewritten by the sweep, and whether the result is pure, computed with the
callees' values from a sound lookup that has every callee of the term. -/
def topFast {T : FnTable} (look : String → Option (FnDef × Bool)) (hl : Memo.LookSound T S.Rel look)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.InT T)
    (hall : ∀ f ∈ e.calls, (look f.name).isSome = true) :
    {x : Exp [] varTypes t × Bool // x.1 = e.bu S.R ∧ x.2 = (e.bu S.R).pure} :=
  let w := pureOf look
  have hw : ∀ f ∈ e.calls, w f.name = (f.body.bu S.R).pure := fun f hf => by
    have hs := hall f hf
    cases hv : look f.name with
    | none => simp [hv] at hs
    | some v =>
      have := (hl _ v hv f (he f hf)).2
      simp only [w, pureOf, hv, Option.map_some, Option.getD_some, this]
  let x := e.buNC (S.Rn w)
  have hx : ∀ f ∈ x.calls, f ∈ e.calls := Exp.calls_buNC (S.keeps w) e
  let y := x.replCallsM [] (fun f => T.get? f.name = some f)
    (fun n b args => .callB n (S.G b) args) (fun n req b args k => .callRefB n req (S.G b) args k)
    (fun n b args h => let r := S.site look hl n b h; ⟨(.callB n r.1 args, false), by rw [r.2], nofun⟩)
    (fun n req b args h c => let r := S.site look hl n b h
      ⟨(.callRefB n req r.1 args c.1.1, false), by rw [r.2, c.2.1], nofun⟩)
    (fun f hf => he f (hx f hf))
  ⟨(y.1.1, x.pureN w), by
    have he' := S.bu_eq w e hw
    refine ⟨by rw [y.2.1, he', Exp.mapCalls_eq_repl], ?_⟩
    rw [he', Exp.pure_mapCalls S.G w x fun f hf => hw f (hx f hf)]⟩

/-- `topFast` when the lookup has every callee of the term, and the plain rewrite otherwise. -/
def top {T : FnTable} (look : String → Option (FnDef × Bool)) (hl : Memo.LookSound T S.Rel look)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.InT T) :
    {x : Exp [] varTypes t × Bool // x.1 = e.bu S.R ∧ x.2 = (e.bu S.R).pure} :=
  if hall : e.calls.all (fun f => (look f.name).isSome) then
    S.topFast look hl e he fun f hf => List.all_eq_true.1 hall f hf
  else ⟨(e.bu S.R, (e.bu S.R).pure), rfl, rfl⟩

/-- The value of a function of a closed table. -/
def maker {T : FnTable} (hC : T.Closed) : Memo.Maker T S.Rel := fun look hl f hf =>
  let x := S.top look hl f.body (hC _ _ hf)
  ⟨(⟨f.name, f.params, f.ret, x.1.1⟩, x.1.2), by
    refine ⟨?_, x.2.2⟩
    simp only [FnDef.map, x.2.1]⟩

/-- The rewritten table. -/
def table {T : FnTable} (hs : T.Distinct) (M : Memo T S.Rel) : {T' : FnTable // T' = T.mapDefs S.G} :=
  ⟨T.attach.map fun f => (S.site M.look M.look_sound f.1.name f.1.body
      (FnTable.get?_of_mem T hs f.1 f.2)).1 |> fun b => ⟨f.1.name, f.1.params, f.1.ret, b⟩, by
    simp only [FnTable.mapDefs]
    conv => rhs; rw [← List.attach_map_subtype_val T]
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, (S.site _ _ _ _ _).2]
    rfl⟩

theorem inT_bu {T : FnTable} {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t} (he : e.InT T) :
    (e.bu S.R).InT (T.mapDefs S.G) := by
  let w : String → Bool := fun n => ((T.get? n).map fun f => (f.body.bu S.R).pure).getD false
  have hw : ∀ f ∈ e.calls, w f.name = (f.body.bu S.R).pure := fun f hf => by
    simp only [w, he f hf, Option.map_some, Option.getD_some]
  rw [S.bu_eq w e hw]
  exact Exp.inT_mapCalls S.G fun f hf => he f (Exp.calls_buNC (S.keeps w) e f hf)

theorem closed_mapDefs {T : FnTable} (hC : T.Closed) : (T.mapDefs S.G).Closed := by
  intro n f hf
  rw [FnTable.get?_mapDefs, Option.map_eq_some_iff] at hf
  obtain ⟨f₀, h₀, rfl⟩ := hf
  exact S.inT_bu (hC n f₀ h₀)

end Sweep

/-! ## Programs in a table -/

/-- A program in a closed table of distinct names. This is a mix: `prog` and `table` are data and
the other fields proofs. -/
structure TabProg where
  /-- the program -/
  prog : Program
  /-- the table of its functions -/
  table : FnTable
  /-- the table's names are distinct -/
  distinct : table.Distinct
  /-- every call site in the table names a function of the table -/
  closed : table.Closed
  /-- `init`'s call sites name functions of the table -/
  initInT : prog.init.InT table
  /-- `step`'s call sites name functions of the table -/
  stepInT : prog.step.InT table

/-- The step bounds of `init` and `step` and the stack bound, which the resource guard
compares. -/
def _root_.Millipede.Program.bounds (costModel : CostModel) (frameModel : FrameModel) (q : Program) : Nat × Nat × Nat :=
  (q.init.cost costModel .nil .copy, q.step.cost costModel .nil q.stepHb, q.stackBytes frameModel)

namespace TabProg

theorem coh (tp : TabProg) : tp.prog.Coh tp.table :=
  ⟨FnTable.coh_of_closed tp.closed, Exp.coh_of_inT tp.initInT, Exp.coh_of_inT tp.stepInT⟩

/-- The bounds of the program, with each callee visited once. -/
def bounds (costModel : CostModel) (frameModel : FrameModel) (tp : TabProg) :
    {b : Nat × Nat × Nat // b = tp.prog.bounds costModel frameModel} :=
  ⟨(FM.run (tp.prog.init.costT costModel tp.table .copy), FM.run (tp.prog.step.costT costModel tp.table tp.prog.stepHb),
    tp.prog.stackBytesT tp.table frameModel), by
    simp only [Program.bounds,
      FM.run_eq (Exp.costT_spec costModel tp.table tp.coh.1 _ _ tp.coh.2.1),
      FM.run_eq (Exp.costT_spec costModel tp.table tp.coh.1 _ _ tp.coh.2.2),
      Program.stackBytesT_eq tp.coh frameModel]⟩

/-- The program rewritten by one sweep, in the rewritten table. -/
def sweep (S : Sweep) (tp : TabProg) :
    {tp' : TabProg // tp'.prog = { tp.prog with init := tp.prog.init.bu S.R, step := tp.prog.step.bu S.R }} :=
  let M := Memo.build tp.closed (S.maker tp.closed)
  let i := S.top M.look M.look_sound tp.prog.init tp.initInT
  let s := S.top M.look M.look_sound tp.prog.step tp.stepInT
  let T' := S.table tp.distinct M
  ⟨{ prog := { tp.prog with init := i.1.1, step := s.1.1 }
     table := T'.1
     distinct := by rw [T'.2, FnTable.distinct_mapDefs]; exact tp.distinct
     closed := by rw [T'.2]; exact S.closed_mapDefs tp.closed
     initInT := by rw [T'.2]; simp only [i.2.1]; exact S.inT_bu tp.initInT
     stepInT := by rw [T'.2]; simp only [s.2.1]; exact S.inT_bu tp.stepInT }, by
    simp only [i.2.1, s.2.1]⟩

end TabProg

end Millipede.Opt

namespace Millipede.Opt

open Millipede

/-! ## The sweeps of the passes -/

/-- The sweep of `fold`, of which `foldPass` makes three. -/
def foldSweep : Sweep :=
  ⟨foldRule, fun _ => foldRule, fun _ => foldRule_keeps, fun _ _ _ x _ => foldRule_mapCalls _ x⟩

/-- The sweep of `strength`. -/
def strengthSweep : Sweep :=
  ⟨strengthRule, fun _ => strengthRule, fun _ => strengthRule_keeps,
    fun _ _ _ x _ => strengthRule_mapCalls _ x⟩

/-- The sweep of `shortc`, of which `scPass` makes two. -/
def scSweep : Sweep :=
  ⟨scRule, fun _ => scRule, fun _ => scRule_keeps, fun _ _ _ x _ => scRule_mapCalls _ x⟩

/-- The sweep of `dce`. -/
def dceSweep : Sweep := ⟨dceRule, dceRuleN, dceRuleN_keeps, fun w _ _ x hw => dceRule_mapCalls _ w x hw⟩

/-- A term rewritten by a list of sweeps in order. -/
def Sweep.runs (l : List Sweep) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Exp [] varTypes t :=
  l.foldl (fun e S => e.bu S.R) e

theorem foldPass_run {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    foldPass.run e = Sweep.runs [foldSweep, foldSweep, foldSweep] e := rfl

namespace TabProg

/-- The program rewritten by a list of sweeps, in the rewritten table. -/
def sweeps : (l : List Sweep) → (tp : TabProg) →
    {tp' : TabProg // tp'.prog = { tp.prog with init := Sweep.runs l tp.prog.init, step := Sweep.runs l tp.prog.step }}
  | [], tp => ⟨tp, rfl⟩
  | S :: l, tp =>
    let a := tp.sweep S
    let b := sweeps l a.1
    ⟨b.1, b.2.trans (by rw [a.2]; rfl)⟩

end TabProg

end Millipede.Opt
