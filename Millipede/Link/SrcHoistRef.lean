module

public import Millipede.Link.SrcHoist
public import Millipede.Top.RefExtras
public import Millipede.Compile.RefEntryStatement

@[expose] public section

/-!
# The hoisted function of a reference export

`Mod.withRefExtras` adds a function with a reference view `d` to a module's table as the callee of
a reference call of `d` from its own parameters. The table lowering records that call's key, so the
table holds a function of `d`'s name whose body is the hoisted `refRootCode d`, the code that
`Flat.lowerRefEntry` proves runs `d`'s body with its referents in place.

Theorem map:
- `refKey_code`: the code of the self call's key around the lowered body is `refRootCode d`.
- `callM_keyed`: a call through the memo records its key with an entry that `KeyOk` vouches for,
  from `call_sim`.
- `refExtrasStep_keyed`: the step of `d` records `refKey d`, from `callM_keyed`.
- `refExtrasHoist`: the table that `Mod.withRefExtras` builds holds the hoisted `refRootCode d`.
  The fold keeps the table lowering's invariant (`refExtrasFold_inv`), the step of `d` records its
  key, later steps only append functions, and `KeyOk.get` reads the function off the key's entry.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-- The key that the table lowering builds for a reference call of `name` with body `body` and
arguments `args`, as `lowerTA` builds it for `.callRefB`: the callee's name, tail mode and parameter
locations, the watermark past the parameters and the result, the frame, return operands and
argument words of a reference call, and the code around the body for a result through a pointer,
in words, or neither. This is data. -/
def callRefKey {varTypes ps os : List Ty} {r : Ty} (name : String) (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : CallKey :=
  let callee : CalleeFrame := callRefFrame body args
  let P := callee.paramBytes
  let ops := callOpsR r ps
  if resPtr r then
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
      max ops.length (callee.firstFree + body.slotNeed), [.slot RA], ops.length, true,
      ops.length - FR - 1, none⟩
  else if refWordRet r then
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
      max ops.length (callee.firstFree + body.slotNeed), retSlots RX r.slotN, ops.length, false, 0,
      some (RX, r.slotN)⟩
  else
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
      max ops.length (callee.firstFree + body.slotNeed), [], ops.length, false, 0, none⟩

/-- The key of the call of the reference function `d` from its own parameters. -/
abbrev refKey (d : RefDef) : CallKey := callRefKey d.name d.body d.selfArgs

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

/-- The table lowering of a coherent reference call of a function of the table keeps the
invariant, only appends functions and records the call's key `callRefKey`. Its code is two pieces
of straight-line code, then for each way of returning the result the call through the memo
(`callM_keyed`) between pieces that only append functions. -/
theorem callRefB_keyed {T : FnTable} (hT : T.Coh) {varTypes ps os : List Ty} {r u : Ty}
    {name : String} {req : Env ps → Prop} {body : Exp [] ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {k : Exp [] (r :: varTypes) u}
    (hc : (Exp.callRefB name req body args k).Coh T) {f : FnDef} (hf : T.get? name = some f)
    (an : SBT) (tm : Tl) (pos : CodePos) (sρ : Nat) {st : LSt} (h : Inv T st) :
    Inv T (lowerTA T (.callRefB name req body args k) an tm pos sρ st).2 ∧
      ∃ g, KeyOk T (callRefKey name body args) g
        (lowerTA T (.callRefB name req body args k) an tm pos sρ st).2.t.fns.toList := by
  obtain ⟨locs, n, d⟩ := pos
  obtain ⟨hcb, hfe⟩ := coh_body hT hc.1
  have hB : ∀ f', T.get? name = some f' → ∀ tm locs n dd,
      lowerM f'.body tm ⟨locs, n, dd⟩ = lowerMA body body.sbt tm ⟨locs, n, dd⟩ (slotsIn locs) := by
    intro f' hf' tm locs n dd
    rw [hfe f' hf']; exact (lowerMA_eq _ _ _ _ _).symm
  have hsim := lowerTA_sim T hT _ hcb
  have hk := lowerTA_sim T hT _ hc.2
  simp only [lowerTA]
  refine seqM_after (P := fun s => Inv T s ∧ ∃ g, KeyOk T (callRefKey name body args) g s.t.fns.toList)
    (emit_sim _ _) ?_ st h
  intro st1 h1
  refine seqM_after (P := fun s => Inv T s ∧ ∃ g, KeyOk T (callRefKey name body args) g s.t.fns.toList)
    (emit_sim _ _) ?_ st1 h1
  intro st2 h2
  -- for each way of returning the result, the call's key is `callRefKey`
  by_cases hp : resPtr r
  · simp only [hp, ite_true, callRefKey]
    refine seqM_after (P := fun s => Inv T s ∧ ∃ g, KeyOk T _ g s.t.fns.toList) (emit_sim _ _) ?_ st2 h2
    intro st3 h3
    exact seqM_keyed (hk _ _ _ _) _
      (callM_keyed (hsim _ _ _ _) (coh_val hfe) (fun f hf => hB f hf _ _ _ _) _ rfl _ h3 hf)
  · by_cases hw : refWordRet r
    · simp only [hp, hw, ite_true, ite_false, Bool.false_eq_true, callRefKey]
      exact seqM_keyed (seq_sim (emit_sim _ _) (hk _ _ _ _)) _
        (callM_keyed (hsim _ _ _ _) (coh_val hfe) (fun f hf => hB f hf _ _ _ _) _ rfl _ h2 hf)
    · simp only [hp, hw, ite_false, Bool.false_eq_true, callRefKey]
      exact seqM_keyed (hk _ _ _ _) _
        (callM_keyed (hsim _ _ _ _) (coh_val hfe) (fun f hf => hB f hf _ _ _ _) _ rfl _ h2 hf)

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

/-- What the fold of `Mod.withRefExtras` needs of the functions `xs` it adds against the table `T`
(proof-only evidence): each is the table's function of its name, and the table gives the name of
each one with a reference view in `refs` the function that view is. -/
structure RefExtrasOk (T : FnTable) (refs : List RefDef) (xs : List FnDef) : Prop where
  /-- each added function is the table's function of its name -/
  named : ∀ f ∈ xs, T.get? f.name = some f
  /-- the table gives each reference view's name the function the view is -/
  views : ∀ f ∈ xs, ∀ d, RefDef.find? refs f.name = some d → T.get? d.name = some d.toFnDef

/-- A step of the fold keeps the table lowering's invariant and only appends functions. -/
theorem refExtrasStep_inv {T : FnTable} (hT : T.Coh) {refs : List RefDef} {f : FnDef}
    (hf : T.get? f.name = some f)
    (hv : ∀ d, RefDef.find? refs f.name = some d → T.get? d.name = some d.toFnDef)
    {st : LSt} (h : Inv T st) :
    Inv T (Mod.refExtrasStep T refs st f) ∧
      st.t.fns.toList <+: (Mod.refExtrasStep T refs st f).t.fns.toList := by
  unfold Mod.refExtrasStep
  split
  · rename_i d hd
    split
    · obtain ⟨-, h2, h3⟩ := lowerT_sim T hT _ (refSelfCall_coh (hv d hd)) _ _ st h
      exact ⟨h3, h2 ▸ hoistS_prefix _ _⟩
    · exact ⟨h, List.prefix_refl _⟩
  · exact extrasStep_inv hT hf h

/-- The fold of `Mod.withRefExtras` keeps the invariant and only appends functions. -/
theorem refExtrasFold_inv {T : FnTable} (hT : T.Coh) {refs : List RefDef} :
    ∀ (xs : List FnDef), RefExtrasOk T refs xs → ∀ (st : LSt), Inv T st →
      Inv T (xs.foldl (Mod.refExtrasStep T refs) st) ∧
        st.t.fns.toList <+: (xs.foldl (Mod.refExtrasStep T refs) st).t.fns.toList
  | [], _, st, h => ⟨h, List.prefix_refl _⟩
  | f :: xs, hx, st, h => by
    obtain ⟨h1, p1⟩ := refExtrasStep_inv hT (hx.named f (by simp)) (hx.views f (by simp)) h
    obtain ⟨h2, p2⟩ := refExtrasFold_inv hT xs
      ⟨fun g hg => hx.named g (by simp [hg]), fun g hg => hx.views g (by simp [hg])⟩ _ h1
    exact ⟨h2, p1.trans p2⟩

/-- Every function `f` with a reference view `d` whose body passes `memOk` that
`Mod.withRefExtras` adds to a lowered program is in the resulting table, before naming, as the
hoisted `refRootCode d`: a function of `d`'s name with the frame, return operands, argument words
and block of `d`'s self call, and hoisting `refRootCode d` adds none of the table's functions. This
holds when the table with the extras is coherent and gives each added function and each reference
view its function. The fold keeps the table lowering's invariant (`refExtrasFold_inv`); the step of
`f` records `refKey d` (`callRefB_keyed`); later steps only append functions, and `KeyOk.get` reads
the function off the key's entry, whose code is `refRootCode d` (`refKey_code`). -/
theorem refExtrasHoist (T extras : FnTable) (refs : List RefDef) (l : Compile.Lowered)
    {f : FnDef} {d : RefDef} (hT : FnTable.Coh (T ++ extras)) (hx : RefExtrasOk (T ++ extras) refs extras)
    (hf : f ∈ extras) (hd : RefDef.find? refs f.name = some d) (hmem : d.body.memOk = true) :
    ∃ (g : Nat) (fs : List Tab.Fn),
      Tab.nameFns fs = (Mod.withRefExtras T extras refs l).tab.funs ∧
      fs[g]? = some ⟨d.name, (refKey d).fr, (hoistS (refRootCode d) fs).1, (refKey d).ret,
        (refKey d).words, (refKey d).n + d.body.ownData⟩ ∧
      (hoistS (refRootCode d) fs).2 = fs := by
  -- the fold of `Mod.withRefExtras`, from its start state
  let st0 : LSt := ⟨l.tab.funs.foldl (fun t f =>
    (addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅⟩
  have h0 : Inv (T ++ extras) st0 :=
    ⟨addFnT_fold_good _ _ fun fn => by simp [findFn], fun k g hk => by simp [st0] at hk⟩
  have heq : (Mod.withRefExtras T extras refs l).tab.funs =
      Tab.nameFns (extras.foldl (Mod.refExtrasStep (T ++ extras) refs) st0).t.fns.toList := rfl
  rw [heq]
  generalize T ++ extras = T' at hT hx h0 ⊢
  -- the step of `f` records `refKey d`, and the steps after it keep the entry right
  obtain ⟨pre, post, he⟩ := List.append_of_mem hf
  have hsub : ∀ ys, (∀ g ∈ ys, g ∈ extras) → RefExtrasOk T' refs ys := fun ys hy =>
    ⟨fun g hg => hx.named g (hy g hg), fun g hg => hx.views g (hy g hg)⟩
  have hpre := refExtrasFold_inv hT pre (hsub pre fun g hg => by simp [he, hg]) st0 h0
  have hdv := hx.views f hf d hd
  have hstep : Inv T' (Mod.refExtrasStep T' refs (pre.foldl (Mod.refExtrasStep T' refs) st0) f) ∧
      ∃ g, KeyOk T' (refKey d) g
        (Mod.refExtrasStep T' refs (pre.foldl (Mod.refExtrasStep T' refs) st0) f).t.fns.toList := by
    simp only [Mod.refExtrasStep, hd, hmem, ite_true, lowerT]
    exact callRefB_keyed hT (refSelfCall_coh hdv) hdv _ _ _ _ hpre.1
  have hpost := refExtrasFold_inv hT post (hsub post fun g hg => by simp [he, hg]) _ hstep.1
  obtain ⟨g, hk⟩ := hstep.2
  obtain ⟨hget, hfix⟩ := KeyOk.get (hk.mono hpost.2) (by rw [refKey_name]; exact hdv)
  dsimp only [RefDef.toFnDef] at hget hfix
  rw [refKey_code] at hget hfix
  rw [refKey_name] at hget
  rw [he, List.foldl_append, List.foldl_cons]
  exact ⟨g, _, rfl, hget, hfix⟩

end Millipede.Comp.X64
