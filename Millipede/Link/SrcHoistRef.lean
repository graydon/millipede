module

public import Millipede.Link.SrcHoist
public import Millipede.Top.RefExtras
public import Millipede.Compile.RefEntryStatement
public import Millipede.Compile.LowerPadCanon

@[expose] public section

/-!
# The hoisted function of a reference export

`Mod.withRefExtras` adds a function with a reference view `d` to a module's table as the callee of
the key `refExportKey d`, the key of a reference call of `d` from its own parameters with, for one
of the module's own functions, the exit stores that zero the padding it leaves in its caller's
memory. The table lowering records that key, so the table holds a function of `d`'s name whose body
is the hoisted `refExportCode d`, or `refRootCode d` for an imported function, which
`Flat.padExit` and `Flat.lowerRefEntry` prove run `d`'s body with its referents in place.

Theorem map:
- `refKey_code`: the code of the self call's key around the lowered body is `refRootCode d`, and
  `refExportKey_code` adds the exit stores.
- `callM_keyed`: a call through the memo records its key with an entry that `KeyOk` vouches for,
  from `call_sim`.
- `refExportStep_keyed`: the step of `d` records `refExportKey d`, from `callM_keyed`.
- `refExtrasHoist`: the table that `Mod.withRefExtras` builds holds the hoisted code of `d`.
  The fold keeps the table lowering's invariant (`refExtrasFold_inv`), the step of `d` records its
  key, later steps only append functions, and `KeyOk.get` reads the function off the key's entry.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-- The code of `refKey d` around the lowered body of `d` is `refRootCode d`. -/
theorem refKey_code (d : RefDef) :
    (refKey d).code (lowerM d.body (refKey d).tm ⟨(refKey d).locs, (refKey d).n, (refKey d).d⟩) =
      refRootCode d := by
  unfold refKey callRefKey refRootCode
  split
  · simp [CallKey.code]
  · split <;> simp [CallKey.code]

/-- A call through the memo keeps the invariant and records its key `k`, whose callee the table
holds, with an entry that `KeyOk` vouches for: both branches of `callM` record the key, and the
invariant that `call_sim` keeps vouches for the entry. -/
theorem callM_keyed {T : FnTable} {k : CallKey} {own : Nat} {b : LM} {B : Flat.Stmt}
    (hb : Sim T b B) (hv : ∀ f, T.get? k.name = some f → f.body.ownData = own)
    (hB : ∀ f, T.get? k.name = some f → lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩ = B)
    (args : List Operand) (hw : k.words = args.length) (dst : Nat) {st : LSt} (h : Inv T st)
    {f : FnDef} (hf : T.get? k.name = some f) :
    Inv T (callM T k own b args dst st).2 ∧ ∃ g, KeyOk T k g (callM T k own b args dst st).2.t.fns.toList := by
  have hi := (call_sim hb hv hB args hw dst rfl st h).2.2
  -- both branches of `callM` record the key in the memo
  have hmemo : ∃ g, (callM T k own b args dst st).2.memo[k]? = some g := by
    simp only [callM, hf]
    split
    · rename_i g hg; exact ⟨g, hg⟩
    · exact ⟨(addKeyM k (k.n + own) (k.codeM b) st).1, by simp⟩
  obtain ⟨g, hg⟩ := hmemo
  exact ⟨hi, g, hi.2 k g hg⟩

/-- A key recorded before a statement stays recorded after it, because the statement only appends
functions. -/
theorem seqM_keyed {T : FnTable} {k : CallKey} {a b : LM} {B : Flat.Stmt} (hb : Sim T b B) (st : LSt)
    (ha : Inv T (a st).2 ∧ ∃ g, KeyOk T k g (a st).2.t.fns.toList) :
    Inv T (seqM a b st).2 ∧ ∃ g, KeyOk T k g (seqM a b st).2.t.fns.toList := by
  obtain ⟨-, h2, h3⟩ := hb _ ha.1
  obtain ⟨g, hg⟩ := ha.2
  exact ⟨h3, g, hg.mono (by show _ <+: (b (a st).2).2.t.fns.toList; rw [h2]; exact hoistS_prefix _ _)⟩

/-- The key of `d`'s self call carries `d`'s name. -/
theorem refKey_name (d : RefDef) : (refKey d).name = d.name := by
  unfold refKey callRefKey; split
  · rfl
  · split <;> rfl

/-- The reference call of `d` from its own parameters, which `Mod.refExtrasStep` lowers. -/
abbrev refSelfCall (d : RefDef) : Exp [] d.params d.ret :=
  .callRefB d.name d.req d.body d.selfArgs (.atom (.var .here))

/-- The self call of `d` is coherent with a table that gives `d`'s name the function `d` is. -/
theorem refSelfCall_coh {T : FnTable} {d : RefDef} (hd : T.get? d.name = some d.toFnDef) :
    (refSelfCall d).Coh T := by
  simp only [Exp.Coh, hd, and_true]; rfl

/-- The key of `d`'s self call has no exit stores. -/
theorem refKey_exit (d : RefDef) : (refKey d).exit = [] := by
  unfold refKey callRefKey; split
  · rfl
  · split <;> rfl

/-- Every call of `d`'s self call passes the words of `callOpsR`. -/
theorem refKey_words (d : RefDef) : (refKey d).words = (callOpsR d.ret d.params).length := by
  unfold refKey callRefKey; split
  · rfl
  · split <;> rfl

/-- The code of an added function with reference view `d`: `refExportCode d`, with the exit stores,
when `exits` holds, and `refRootCode d` otherwise. -/
def refAddedCode (d : RefDef) (exits : Bool) : Flat.Stmt := if exits then refExportCode d else refRootCode d

/-- A key without exit stores given the exit stores `e` has the code of the key followed by them. -/
theorem CallKey.code_exit {k : CallKey} (hk : k.exit = []) (e : List Flat.Stmt) (B : Flat.Stmt) :
    { k with exit := e }.code B = if e.isEmpty then k.code B else .seq (k.code B) (seqAll e) := by
  simp only [CallKey.code, hk, List.isEmpty_nil, ite_true]; rfl

/-- The code of `refExportKey d exits` around the lowered body of `d` is `refExportCode d`, the
code with the exit stores, when `exits` holds, and `refRootCode d` otherwise. -/
theorem refExportKey_code (d : RefDef) (exits : Bool) :
    (refExportKey d exits).code (lowerM d.body (refExportKey d exits).tm
        ⟨(refExportKey d exits).locs, (refExportKey d exits).n, (refExportKey d exits).d⟩) =
      refAddedCode d exits := by
  unfold refExportKey refAddedCode
  rw [CallKey.code_exit (refKey_exit d)]
  dsimp only
  rw [refKey_code]
  cases exits <;> rfl

/-- The step of `Mod.withRefExtras` for a reference view `d` of a coherent table, the call through
the memo of the key `refExportKey d exits`, keeps the invariant, only appends functions and records
the key (`callM_keyed`). -/
theorem refExportStep_keyed {T : FnTable} (hT : T.Coh) {d : RefDef} (hd : T.get? d.name = some d.toFnDef)
    (exits : Bool) {st : LSt} (h : Inv T st) :
    let k := refExportKey d exits
    let st' := (callM T k d.body.ownData (lowerTA T d.body d.body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (slotsIn k.locs))
      (callOpsR d.ret d.params) 0 st).2
    Inv T st' ∧ st.t.fns.toList <+: st'.t.fns.toList ∧ ∃ g, KeyOk T k g st'.t.fns.toList := by
  intro k st'
  obtain ⟨hcb, hfe⟩ := coh_body hT (refSelfCall_coh hd).1
  have hn : k.name = d.name := refKey_name d
  have hB : ∀ f', T.get? k.name = some f' →
      lowerM f'.body k.tm ⟨k.locs, k.n, k.d⟩ = lowerMA d.body d.body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (slotsIn k.locs) := by
    intro f' hf'; rw [hn] at hf'; rw [hfe f' hf']; exact (lowerMA_eq _ _ _ _ _).symm
  have hsim := lowerTA_sim T hT _ hcb d.body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (slotsIn k.locs)
  have hw : k.words = (callOpsR d.ret d.params).length := refKey_words d
  have hv : ∀ f, T.get? k.name = some f → f.body.ownData = d.body.ownData := by
    rw [hn]; exact coh_val hfe
  obtain ⟨-, h2, h3⟩ := call_sim hsim hv hB _ hw 0 rfl st h
  obtain ⟨-, g, hg⟩ := callM_keyed hsim hv hB _ hw 0 h (hn ▸ hd)
  exact ⟨h3, h2 ▸ hoistS_prefix _ _, g, hg⟩

/-- What the fold of `Mod.withRefExtras` needs of the functions `xs` it adds against the table `T`
(proof-only evidence): each is the table's function of its name, and the table gives the name of
each one with a reference view in `refs` the function that view is. -/
structure RefExtrasOk (T : FnTable) (refs : List RefDef) (xs : List FnDef) : Prop where
  /-- each added function is the table's function of its name -/
  named : ∀ f ∈ xs, T.get? f.name = some f
  /-- the table gives each reference view's name the function the view is -/
  views : ∀ f ∈ xs, ∀ d, RefDef.find? refs f.name = some d → T.get? d.name = some d.toFnDef

/-- A step of the fold keeps the table lowering's invariant and only appends functions. -/
theorem refExtrasStep_inv {T : FnTable} (hT : T.Coh) {refs : List RefDef} {own : String → Bool} {f : FnDef}
    (hf : T.get? f.name = some f)
    (hv : ∀ d, RefDef.find? refs f.name = some d → T.get? d.name = some d.toFnDef)
    {st : LSt} (h : Inv T st) :
    Inv T (Mod.refExtrasStep T refs own st f) ∧
      st.t.fns.toList <+: (Mod.refExtrasStep T refs own st f).t.fns.toList := by
  unfold Mod.refExtrasStep
  split
  · rename_i d hd
    split
    · exact (refExportStep_keyed hT (hv d hd) _ h).imp_right And.left
    · exact ⟨h, List.prefix_refl _⟩
  · exact extrasStep_inv hT hf h

/-- The fold of `Mod.withRefExtras` keeps the invariant and only appends functions. -/
theorem refExtrasFold_inv {T : FnTable} (hT : T.Coh) {refs : List RefDef} {own : String → Bool} :
    ∀ (xs : List FnDef), RefExtrasOk T refs xs → ∀ (st : LSt), Inv T st →
      Inv T (xs.foldl (Mod.refExtrasStep T refs own) st) ∧
        st.t.fns.toList <+: (xs.foldl (Mod.refExtrasStep T refs own) st).t.fns.toList
  | [], _, st, h => ⟨h, List.prefix_refl _⟩
  | f :: xs, hx, st, h => by
    obtain ⟨h1, p1⟩ := refExtrasStep_inv hT (hx.named f (by simp)) (hx.views f (by simp)) h
    obtain ⟨h2, p2⟩ := refExtrasFold_inv hT xs
      ⟨fun g hg => hx.named g (by simp [hg]), fun g hg => hx.views g (by simp [hg])⟩ _ h1
    exact ⟨h2, p1.trans p2⟩

/-- Every function `f` with a reference view `d` whose body passes `memOk` that
`Mod.withRefExtras` adds to a lowered program is in the resulting table, before naming, as the
hoisted code of `d`'s self call: a function of `d`'s name with the frame, return operands, argument
words and block of `d`'s self call, whose code is `refExportCode d`, with the exit stores, when
`own` marks `d` as one of the module's own, and `refRootCode d` otherwise, and hoisting the code adds
none of the table's functions. This holds when the table with the extras is coherent and gives each
added function and each reference view its function. The fold keeps the table lowering's invariant
(`refExtrasFold_inv`); the step of `f` records `refExportKey d` (`refExportStep_keyed`); later steps
only append functions, and `KeyOk.get` reads the function off the key's entry, whose code
`refExportKey_code` gives. -/
theorem refExtrasHoist (T extras : FnTable) (refs : List RefDef) (own : String → Bool) (l : Compile.Lowered)
    {f : FnDef} {d : RefDef} (hT : FnTable.Coh (T ++ extras)) (hx : RefExtrasOk (T ++ extras) refs extras)
    (hf : f ∈ extras) (hd : RefDef.find? refs f.name = some d) (hmem : d.body.memOk = true) :
    let code := refAddedCode d (own d.name)
    ∃ (g : Nat) (fs : List Tab.Fn),
      Tab.nameFns fs = (Mod.withRefExtras T extras refs own l).tab.funs ∧
      fs[g]? = some ⟨d.name, (refKey d).fr, (hoistS code fs).1, (refKey d).ret,
        (refKey d).words, (refKey d).n + d.body.ownData⟩ ∧
      (hoistS code fs).2 = fs := by
  intro code
  -- the fold of `Mod.withRefExtras`, from its start state
  let st0 : LSt := ⟨l.tab.funs.foldl (fun t f =>
    (addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅⟩
  have h0 : Inv (T ++ extras) st0 :=
    ⟨addFnT_fold_good _ _ fun fn => by simp [findFn], fun k g hk => by simp [st0] at hk⟩
  have heq : (Mod.withRefExtras T extras refs own l).tab.funs =
      Tab.nameFns (extras.foldl (Mod.refExtrasStep (T ++ extras) refs own) st0).t.fns.toList := rfl
  rw [heq]
  generalize T ++ extras = T' at hT hx h0 ⊢
  -- the step of `f` records `refExportKey d`, and the steps after it keep the entry right
  obtain ⟨pre, post, he⟩ := List.append_of_mem hf
  have hsub : ∀ ys, (∀ g ∈ ys, g ∈ extras) → RefExtrasOk T' refs ys := fun ys hy =>
    ⟨fun g hg => hx.named g (hy g hg), fun g hg => hx.views g (hy g hg)⟩
  have hpre := refExtrasFold_inv (own := own) hT pre (hsub pre fun g hg => by simp [he, hg]) st0 h0
  have hdv := hx.views f hf d hd
  have hstep : Inv T' (Mod.refExtrasStep T' refs own (pre.foldl (Mod.refExtrasStep T' refs own) st0) f) ∧
      ∃ g, KeyOk T' (refExportKey d (own d.name)) g
        (Mod.refExtrasStep T' refs own (pre.foldl (Mod.refExtrasStep T' refs own) st0) f).t.fns.toList := by
    simp only [Mod.refExtrasStep, hd, hmem, ite_true]
    obtain ⟨h1, -, h3⟩ := refExportStep_keyed hT hdv (own d.name) hpre.1
    exact ⟨h1, h3⟩
  have hpost := refExtrasFold_inv (own := own) hT post (hsub post fun g hg => by simp [he, hg]) _ hstep.1
  obtain ⟨g, hk⟩ := hstep.2
  obtain ⟨hget, hfix⟩ := KeyOk.get (hk.mono hpost.2) (by rw [show (refExportKey d (own d.name)).name = d.name from refKey_name d]; exact hdv)
  dsimp only [RefDef.toFnDef] at hget hfix
  rw [refExportKey_code] at hget hfix
  rw [show (refExportKey d (own d.name)).name = d.name from refKey_name d] at hget
  rw [he, List.foldl_append, List.foldl_cons]
  exact ⟨g, _, rfl, hget, hfix⟩

end Millipede.Comp.X64
