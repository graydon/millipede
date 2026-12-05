module

public import Millipede.Top.ExtrasTab

@[expose] public section

/-!
# The module split over a table of named functions

A program made by `mp program` carries at each call site the closed body of its callee, so a
callee reached along many paths is lowered once per path when the program is lowered by itself.
A table of the program's named functions that agrees with every call site (`Program.Coh`) lets the
frontend check, optimise and lower each function once, as `Compile.frontL` does for the whole
program. `Mod.ProgTab p` is such a table for program `p`, and `Mod.SplitTab p extras` one that
also agrees with the bodies of the functions `extras` that a module adds to its program.
`Mod.driverSplitRefL` is the split of `Mod.driverSplitRef` that lowers the program and checks the
added functions through the table when it has one.

The headline theorem is `Mod.driverSplitRefL_eq`: the split over a table is the split without it,
so a table changes the time the split takes and never its result. It follows from
`Mod.optimizedL_prog` and `Mod.optimizedL_lowered`, which say that the program and the lowering
that `Mod.optimizedL` gives are those of `Mod.optimized` and `Compile.lowerAt`; these rest on
`Compile.lowerAtT_eq`, `Compile.lowerAtSt_eq`, `Opt.Config.optimizeT_prog` and
`Opt.OptSt.progT_eq`, which reads a program after `inline` from its table. It also rests on
`Mod.OptLowered.extrasByRef_eq`, which says that the check that the program passes no reference to
an added function gives the same answer over the table, from `Exp.refOk_eq` for one term, and on
`Mod.checkExtrasL_eq` and `Mod.byValueCalleesL_eq` for the checks of the added functions.
-/

namespace Millipede

/-- Data with evidence: a table of the named functions of program `p`, in which `T` is the data
and the other two fields are proofs. -/
structure Mod.ProgTab (p : Program) where
  /-- the functions, each under its name with its closed body -/
  T : FnTable
  /-- every call site of `p` calls the function of `T` of its name with that function's body -/
  coh : p.Coh T
  /-- no two functions of `T` have one name -/
  distinct : T.Distinct

/-- Data with evidence: a table of the named functions of program `p` that also agrees with the body
of each function of `extras`, so that the checks of those functions read each callee once. `T` is
the data and the other fields are proofs. -/
structure Mod.SplitTab (p : Program) (extras : FnTable) extends Mod.ProgTab p where
  /-- the body of each function of `extras` calls the function of `T` of each name it calls -/
  extrasCoh : ∀ f ∈ extras, f.body.Coh T

/-- `Mod.checkExtras` over the table when there is one. -/
def Mod.checkExtrasL {p : Program} (extras : FnTable) : Option (Mod.SplitTab p extras) → Except String Unit
  | some tab => Mod.checkExtrasT tab.T extras
  | none => Mod.checkExtras extras

theorem Mod.checkExtrasL_eq {p : Program} (extras : FnTable) (tab : Option (Mod.SplitTab p extras)) :
    Mod.checkExtrasL extras tab = Mod.checkExtras extras := by
  cases tab with
  | none => rfl
  | some tab => exact Mod.checkExtrasT_eq tab.coh.1 tab.extrasCoh

/-- `Mod.byValueCallees` over the table when there is one. -/
def Mod.byValueCalleesL {p : Program} (extras : FnTable) (refs : List RefDef) :
    Option (Mod.SplitTab p extras) → List String
  | some tab => Mod.byValueCalleesT tab.T extras refs
  | none => Mod.byValueCallees extras refs

theorem Mod.byValueCalleesL_eq {p : Program} (extras : FnTable) (refs : List RefDef)
    (tab : Option (Mod.SplitTab p extras)) :
    Mod.byValueCalleesL extras refs tab = Mod.byValueCallees extras refs := by
  cases tab with
  | none => rfl
  | some tab => exact Mod.byValueCalleesT_eq tab.coh.1 tab.extrasCoh refs

/-- The table of the closed program of a library program. The compiler lowers the closed program
`l.lp.closed` rather than `p`, because the closed program shares the body of each callee among its
call sites in memory, while a program written out as a term may hold a copy of the body at each. -/
def Compile.Lib.progTab {p : Program} (l : Compile.Lib p) : Mod.ProgTab l.lp.closed :=
  ⟨l.T, l.coh, l.T_distinct⟩

/-- The program of an optimiser state, read from the table of bodies after `inline` when the state
waits for `fold` and has one, so that the program is not rebuilt with a copy of each inlined body
at every call path. -/
def Opt.OptSt.progT {costModel : CostModel} {frameModel : FrameModel} :
    Opt.OptSt costModel frameModel → Program
  | .inl ip => match ip.tab0 with
    | some tp => tp.1.prog
    | none => Opt.inlProg ip.nl ip.tp.prog
  | s => s.prog

theorem Opt.OptSt.progT_eq {costModel : CostModel} {frameModel : FrameModel}
    (s : Opt.OptSt costModel frameModel) : s.progT = s.prog := by
  cases s with
  | inl ip =>
    simp only [Opt.OptSt.progT, Opt.OptSt.prog]
    split
    · rename_i tp _; exact tp.2
    · rfl
  | _ => rfl

/-- Data with evidence: a program after the Core passes with its lowered form, and a table of its
named functions when the passes left it in the table of the source. -/
structure Mod.OptLowered where
  /-- the program after the Core passes -/
  prog : Program
  /-- its lowered form, or the refusal of the checks before lowering -/
  lowered : Except String Compile.Lowered
  /-- a table that agrees with every call site of `prog`, when there is one -/
  tab : Option {T : FnTable // prog.Coh T} := none

/-- `Mod.optimized` with its lowering, computed over the table `tab` when there is one. Over a
table, a program that fails the checks or runs no pass is lowered by `Compile.lowerAtT`, and one
that runs the passes with no imports is optimised and lowered with each function of the table
visited once (`Opt.Config.optimizeT`). The passes that keep imports have no table form, so a
program with imports is optimised and lowered as a whole. -/
def Mod.optimizedL (o : Compile.Options) (t : Target) (p : Program) (imports : List String) :
    Option (Mod.ProgTab p) → Mod.OptLowered
  | none => let q := Mod.optimized o t p imports; ⟨q, Compile.lowerAt q, none⟩
  | some tab =>
    if !Compile.checksT tab.T p || o.opt.passes.isEmpty then
      ⟨p, Compile.lowerAtT tab.T p, some ⟨tab.T, tab.coh⟩⟩
    else if imports.isEmpty then
      let st := o.opt.optimizeT t.costModel t.frameModel p tab.T tab.coh tab.distinct
      ⟨st.progT, Compile.lowerAtSt st, none⟩
    else let q := Mod.optimized o t p imports; ⟨q, Compile.lowerAt q, none⟩

/-- The program of `Mod.optimizedL` is that of `Mod.optimized`, with or without a table. -/
theorem Mod.optimizedL_prog (o : Compile.Options) (t : Target) (p : Program) (imports : List String)
    (tab : Option (Mod.ProgTab p)) :
    (Mod.optimizedL o t p imports tab).prog = Mod.optimized o t p imports := by
  cases tab with
  | none => rfl
  | some tab =>
    -- the table's checks are the program's, and the optimiser over a table optimises the program
    simp only [Mod.optimizedL, Compile.checksT_eq tab.coh, Mod.optimized]
    by_cases hc : Compile.checks p = true <;> by_cases hp : o.opt.passes.isEmpty = true
    all_goals first
      | simp [hc, hp, Opt.Config.optimize]; done
      | skip
    simp only [hc, hp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hi; simp only [List.isEmpty_iff] at hi; subst hi
      rw [Opt.OptSt.progT_eq, Opt.Config.optimizeT_prog]
    · simp [hc]

/-- The lowering of `Mod.optimizedL` is `Compile.lowerAt` of the program of `Mod.optimized`, with
or without a table. -/
theorem Mod.optimizedL_lowered (o : Compile.Options) (t : Target) (p : Program)
    (imports : List String) (tab : Option (Mod.ProgTab p)) :
    (Mod.optimizedL o t p imports tab).lowered = Compile.lowerAt (Mod.optimized o t p imports) := by
  rw [← Mod.optimizedL_prog o t p imports tab]
  cases tab with
  | none => rfl
  | some tab =>
    -- each branch lowers its program by a form equal to `Compile.lowerAt`
    simp only [Mod.optimizedL]
    split
    · exact Compile.lowerAtT_eq tab.coh
    · split
      · exact (Compile.lowerAtSt_eq _).trans (by rw [Opt.OptSt.progT_eq])
      · rfl

/-! ## The check of reference calls over a table -/

/-- Whether every name in `e.refCallees T` satisfies `P`, where the call of a function that `T`
does not hold takes the answer for its body from `look` when `look` has one, so that a callee
reached along many paths is read once. -/
def Exp.refOk (T : FnTable) (P : String → Bool) (look : String → Option Bool) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.refOk T P look && e₂.refOk T P look
  | _, _, .ite _ e₁ e₂ => e₁.refOk T P look && e₂.refOk T P look
  | _, _, .match_ _ eE eO => eE.refOk T P look && eO.refOk T P look
  | _, _, .extMut _ _ k => k.refOk T P look
  | _, _, .callB name body _ =>
    if (T.get? name).isSome then true
    else match look name with
      | some v => v
      | none => body.refOk T P look
  | _, _, .put _ _ _ k => k.refOk T P look
  | _, _, .take (dflt := _) _ _ k => k.refOk T P look
  | _, _, .borrowShr _ body k => body.refOk T P look && k.refOk T P look
  | _, _, .borrowMut _ body k => body.refOk T P look && k.refOk T P look
  | _, _, .borrowMut2 _ body k => body.refOk T P look && k.refOk T P look
  | _, _, .assign _ _ k => k.refOk T P look
  | _, _, .case _ _ eP eQ => eP.refOk T P look && eQ.refOk T P look
  | _, _, .callRefB name _ body _ k =>
    P name && (if (T.get? name).isSome then true
      else match look name with
        | some v => v
        | none => body.refOk T P look) && k.refOk T P look
  | _, _, .loop _ _ _ c body k => c.refOk T P look && body.refOk T P look && k.refOk T P look
  | _, _, _ => true

/-- What the memo of `Exp.refOk` holds for a function: whether every name its body calls with
reference arguments satisfies `P`. -/
def Mod.RefOkRel (T : FnTable) (P : String → Bool) (f : FnDef) (v : Bool) : Prop :=
  v = (f.body.refCallees T).all P

/-- `Exp.refOk` with a sound lookup is the check of `Exp.refCallees`, for a term in a closed table
`Tq`. The proof is by induction on the term; at a call, the lookup's answer is the body's by
soundness, and otherwise the body is in `Tq` because `Tq` is closed. -/
theorem Exp.refOk_eq {T Tq : FnTable} {P : String → Bool} {look : String → Option Bool}
    (hC : Tq.Closed) (hl : Memo.LookSound Tq (Mod.RefOkRel T P) look)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.InT Tq) :
    e.refOk T P look = (e.refCallees T).all P := by
  -- the answer at the call of a function of `Tq` with body `b`
  have site : ∀ (n : String) {ps : List Ty} {r : Ty} (b : Exp [] ps r),
      Tq.get? n = some ⟨n, ps, r, b⟩ → (b.InT Tq → b.refOk T P look = (b.refCallees T).all P) →
      (match look n with | some v => v | none => b.refOk T P look) = (b.refCallees T).all P := by
    intro n ps r b hn ih
    cases hv : look n with
    | some v => exact hl n v hv _ hn
    | none => exact ih (hC _ _ hn)
  induction e
  all_goals simp only [Exp.InT, Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, or_imp, forall_and, forall_eq] at he
  all_goals simp only [Exp.refOk, Exp.refCallees, List.all_append, List.all_cons, List.all_nil]
  all_goals first
    | exact nomatch ‹FMem _ []›
    | rfl
    | skip
  case callB n b args ih =>
    split
    · rfl
    · exact site n b he (ih ·)
  case callRefB n req b args k ihb ihk =>
    rw [ihk he.2]
    split
    · simp
    · rw [site n b he.1 (ihb ·), Bool.and_assoc]
  all_goals simp_all [Exp.InT]

/-- The value of `Exp.refOk` for each function of a closed table. -/
def Mod.refOkMaker (T Tq : FnTable) (P : String → Bool) (hC : Tq.Closed) :
    Memo.Maker Tq (Mod.RefOkRel T P) := fun look hl f hf =>
  ⟨f.body.refOk T P look, Exp.refOk_eq hC hl f.body (hC _ _ hf)⟩

/-- `Mod.extrasByRef` with each function of the table `Tq`, which agrees with every call site of
`q`, read once. When some call site of `q` or of a body of `Tq` names no function of `Tq`, it is
`Mod.extrasByRef` itself. -/
def Mod.extrasByRefT (extras : FnTable) (refs : List RefDef) (q : Program) (Tq : FnTable)
    (hq : q.Coh Tq) : Bool :=
  let P := fun n => (extras.get? n).isNone || (RefDef.find? refs n).isSome
  let ix := Tq.index
  if hc : (Tq.all fun f => f.body.allIn ix) = true then
    if q.init.allIn ix = true then
      if q.step.allIn ix = true then
        let hC : Tq.Closed := fun n f hf =>
          Exp.inT_of_allIn f.body (hq.1 n f hf) (List.all_eq_true.1 hc f (List.mem_of_find?_eq_some hf))
        let M := Memo.build hC (Mod.refOkMaker extras Tq P hC)
        q.init.refOk extras P M.look && q.step.refOk extras P M.look
      else Mod.extrasByRef extras refs q
    else Mod.extrasByRef extras refs q
  else Mod.extrasByRef extras refs q

theorem Mod.extrasByRefT_eq (extras : FnTable) (refs : List RefDef) (q : Program) (Tq : FnTable)
    (hq : q.Coh Tq) : Mod.extrasByRefT extras refs q Tq hq = Mod.extrasByRef extras refs q := by
  unfold Mod.extrasByRefT
  dsimp only
  split
  · split
    · split
      · rename_i hc hi hs
        have hC : Tq.Closed := fun n f hf =>
          Exp.inT_of_allIn f.body (hq.1 n f hf) (List.all_eq_true.1 hc f (List.mem_of_find?_eq_some hf))
        rw [Exp.refOk_eq hC (Memo.look_sound _) _ (Exp.inT_of_allIn _ hq.2.1 hi),
          Exp.refOk_eq hC (Memo.look_sound _) _ (Exp.inT_of_allIn _ hq.2.2 hs),
          Mod.extrasByRef, List.all_append]
      · rfl
    · rfl
  · rfl

/-- `Mod.extrasByRef` of the program of `ol`, over its table when it has one. -/
def Mod.OptLowered.extrasByRef (ol : Mod.OptLowered) (extras : FnTable) (refs : List RefDef) : Bool :=
  match ol.tab with
  | some Tq => Mod.extrasByRefT extras refs ol.prog Tq.1 Tq.2
  | none => Mod.extrasByRef extras refs ol.prog

theorem Mod.OptLowered.extrasByRef_eq (ol : Mod.OptLowered) (extras : FnTable) (refs : List RefDef) :
    ol.extrasByRef extras refs = Mod.extrasByRef extras refs ol.prog := by
  unfold Mod.OptLowered.extrasByRef
  split
  · exact Mod.extrasByRefT_eq ..
  · rfl

/-- Without added functions, the program passes references to none of them. -/
theorem Mod.extrasByRef_nil_extras (refs : List RefDef) (q : Program) : Mod.extrasByRef [] refs q = true := by
  simp [Mod.extrasByRef, FnTable.get?]

/-- `Mod.driverSplitRef` with the program optimised and lowered over the table `tab` when there is
one (`Mod.optimizedL`), so that each function of the table is lowered once. Without added
functions it skips `Mod.extrasByRef`, which holds then and whose walk reads the body of every call
site. -/
def Mod.driverSplitRefL (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (refs : List RefDef) (p : Program) (stab : Option (Mod.SplitTab p extras))
    (t : Target) : Except String (List Src) := do
  let ol := Mod.optimizedL o t p (extras.map (·.name)) (stab.map (·.toProgTab))
  let q := ol.prog
  let l ← ol.lowered
  Mod.checkExtrasL extras stab
  let cp := Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)
  let srcs ← Mod.split (cp.modOf modOf) top "program" ⟨"", "", [], []⟩ cp.lowered (extras ++ Mod.coreDefs q)
  unless Mod.foldCheck l (Mod.combined srcs).1 cp.origOf do
    throw "modules: the modules' functions do not renumber the program's"
  unless srcs.getLast?.any (·.top.isSome) do
    throw "modules: the last module does not hold the entry function"
  let tab := (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab
  let funs := (Lin.linearizeTab tab l.mainData).funs
  let idx := Mod.openIdx funs
  let rcs := Mod.byValueCalleesL extras refs stab
  unless Mod.keepsTab l tab && (extras.isEmpty || ol.extrasByRef extras refs) do
    throw "modules: the added functions move a function of the program, or the program passes references to one"
  unless srcs.all (fun s => Mod.openCheck funs tab.funs.length idx cp.origOf rcs s &&
      Mod.openEntryCheck funs tab.funs.length idx cp.origOf s) do
    throw "modules: a module's functions do not renumber the program's with the added functions"
  pure srcs

/-- The split over a table is the split without it, so the table changes only the time the split
takes. The program and the lowering it computes over the table are those of `Mod.optimized` and
`Compile.lowerAt`. -/
theorem Mod.driverSplitRefL_eq (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (refs : List RefDef) (p : Program) (stab : Option (Mod.SplitTab p extras))
    (t : Target) :
    Mod.driverSplitRefL o modOf top extras refs p stab t = Mod.driverSplitRef o modOf top extras refs p t := by
  have hx : (extras.isEmpty || Mod.extrasByRef extras refs (Mod.optimized o t p (extras.map (·.name)))) =
      Mod.extrasByRef extras refs (Mod.optimized o t p (extras.map (·.name))) := by
    cases extras <;> simp [Mod.extrasByRef_nil_extras]
  simp only [Mod.driverSplitRefL, Mod.driverSplitRef, Mod.OptLowered.extrasByRef_eq, Mod.optimizedL_prog,
    Mod.optimizedL_lowered, hx, Mod.checkExtrasL_eq, Mod.byValueCalleesL_eq]

end Millipede
