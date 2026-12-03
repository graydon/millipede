module

public import Millipede.Link.SrcPre
public import Millipede.Compile.LowerTabProof

@[expose] public section

/-!
# The hoisted function of an export

A module compiles each callee once into its table of functions. The table lowering keeps a memo
from a call's key, which names the callee and fixes its tail mode and parameter locations, to the
index of the function it made, so a call of the export names a table function whose body is the
hoisted code of the key around the inline lowering `lowerM` of the export's body. A function a
module exports is lowered as the callee of a plain call `callB`, which passes every parameter by
value, and when it returns words that function is the callee `calleeOf` builds, which a C caller
enters at its own block.

Theorem map:
- `KeyOk.get`: a memo entry that `KeyOk` vouches for names the table function whose body is the
  hoisted code of the key around `lowerM` of the callee.
- `callM_hoisted`: a call through the memo records its key, so the functions hold the callee
  (`HoistedIn`), from `call_sim`.
- `extrasHoist`: the table `Mod.withExtras` builds holds, for every function it adds that returns
  words, the hoisted callee `calleeOf`, whose calls pass the words of `callOpsB`. The fold keeps
  the table lowering's invariant (`extrasFold_inv`, from `extrasStep_inv`), the step of the
  function records its key (`extrasStep_hoisted`, from `callM_hoisted`), and later steps only
  append functions (`HoistedIn.mono`).
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-! ## The table a module builds -/

/-- A memo entry `g` of key `k` that `KeyOk` vouches for against the functions `fs` names the
function of `fs` that carries the key's name, frame, return operands and word count, a block of
the key's position plus the body's own data, and as body the hoisted code of the key around
`lowerM` of the callee `f`; hoisting that code adds no function to `fs`. -/
theorem KeyOk.get {T : FnTable} {k : CallKey} {g : Nat} {fs : List Tab.Fn} {f : FnDef}
    (h : KeyOk T k g fs) (hf : T.get? k.name = some f) :
    fs[g]? = some ⟨k.name, k.fr, (hoistS (k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩)) fs).1,
      k.ret, k.words, k.n + f.body.ownData⟩ ∧
    (hoistS (k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩)) fs).2 = fs :=
  ⟨findFn_get _ _ _ (h f hf).2, (h f hf).1⟩

/-- The functions `fs` hold the callee `f` of a plain call as `calleeOf` builds it: some key with
`f`'s name, whose code around `f`'s lowered body is the callee's body, whose block, return operands
and frame are the callee's and whose word count is that of a call's `callOpsB`, has a memo index
that `KeyOk` vouches for against `fs`. This is proof-only evidence. -/
def HoistedIn (T : FnTable) (f : FnDef) (fs : List Tab.Fn) : Prop :=
  ∃ k g, k.name = f.name ∧ k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩) = (calleeOf f.name f.body).body ∧
    k.n + f.body.ownData = (callFrame f.body).data ∧ k.ret = (calleeOf f.name f.body).ret ∧
    k.words = (callOpsB false f.params).length ∧ k.fr = (calleeOf f.name f.body).frame ∧ KeyOk T k g fs

theorem HoistedIn.mono {T : FnTable} {f : FnDef} {fs fs' : List Tab.Fn} (h : HoistedIn T f fs)
    (hp : fs <+: fs') : HoistedIn T f fs' := by
  obtain ⟨k, g, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨k, g, h1, h2, h3, h4, h5, h6, h7.mono hp⟩

/-- One step of the fold of `Mod.withExtras`: a function `f` whose body passes `memOk` is lowered
as the callee of a plain call of it from its own parameters. This is data. -/
def extrasStep (T : FnTable) (st : LSt) (f : FnDef) : LSt :=
  if f.body.memOk then
    (lowerT T (.callB f.name f.body (varArgs f.params f.params id)) .none
      ⟨paramLocs f.body.wordParam f.params 0 0, ctxSize f.params, 0⟩ st).2
  else st

/-- A plain call of a function `f` of a coherent table is coherent. -/
theorem callB_coh {T : FnTable} {f : FnDef} (hf : T.get? f.name = some f) {varTypes : List Ty}
    (args : Args varTypes f.params) : (Exp.callB f.name f.body args).Coh T := by
  simp only [Exp.Coh, hf]

/-- A step of the fold keeps the table lowering's invariant and only appends functions. -/
theorem extrasStep_inv {T : FnTable} (hT : T.Coh) {f : FnDef} (hf : T.get? f.name = some f)
    {st : LSt} (h : Inv T st) :
    Inv T (extrasStep T st f) ∧ st.t.fns.toList <+: (extrasStep T st f).t.fns.toList := by
  unfold extrasStep; split
  · obtain ⟨-, h2, h3⟩ := lowerT_sim T hT _ (callB_coh hf _) _ _ st h
    exact ⟨h3, h2 ▸ hoistS_prefix _ _⟩
  · exact ⟨h, List.prefix_refl _⟩

/-- The fold over functions of the table keeps the invariant and only appends functions. -/
theorem extrasFold_inv {T : FnTable} (hT : T.Coh) :
    ∀ (xs : List FnDef), (∀ f ∈ xs, T.get? f.name = some f) → ∀ (st : LSt), Inv T st →
      Inv T (xs.foldl (extrasStep T) st) ∧ st.t.fns.toList <+: (xs.foldl (extrasStep T) st).t.fns.toList
  | [], _, st, h => ⟨h, List.prefix_refl _⟩
  | f :: xs, hx, st, h => by
    obtain ⟨h1, p1⟩ := extrasStep_inv hT (hx f (by simp)) h
    obtain ⟨h2, p2⟩ := extrasFold_inv hT xs (fun g hg => hx g (by simp [hg])) _ h1
    exact ⟨h2, p1.trans p2⟩

/-- A statement after a step that already holds the hoisted callee keeps holding it. -/
theorem seqM_hoisted {T : FnTable} {f : FnDef} {a b : LM} {B : Flat.Stmt} (hb : Sim T b B) (st : LSt)
    (ha : Inv T (a st).2 ∧ HoistedIn T f (a st).2.t.fns.toList) :
    Inv T (seqM a b st).2 ∧ HoistedIn T f (seqM a b st).2.t.fns.toList := by
  obtain ⟨-, h2, h3⟩ := hb _ ha.1
  exact ⟨h3, ha.2.mono (by show _ <+: (b (a st).2).2.t.fns.toList; rw [h2]; exact hoistS_prefix _ _)⟩

/-- A call through the memo of the callee `f` of a plain call, with a key that builds the callee
`calleeOf` gives, keeps the invariant and leaves the hoisted callee in the functions: both branches
of `callM` record the key in the memo, and the invariant that `call_sim` keeps vouches for the
entry. -/
theorem callM_hoisted {T : FnTable} {k : CallKey} {own : Nat} {b : LM} {B : Flat.Stmt}
    (hb : Sim T b B) (hv : ∀ f, T.get? k.name = some f → f.body.ownData = own)
    (hB : ∀ f, T.get? k.name = some f → lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩ = B)
    (args : List Operand) (hw : k.words = args.length) (dst : Nat) {st : LSt} (h : Inv T st)
    {f : FnDef} (hf : T.get? k.name = some f) (hn : k.name = f.name)
    (hcode : k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩) = (calleeOf f.name f.body).body)
    (hmem : k.n + f.body.ownData = (callFrame f.body).data)
    (hret : k.ret = (calleeOf f.name f.body).ret) (hwd : args = callOpsB false f.params)
    (hfr : k.fr = (calleeOf f.name f.body).frame) :
    Inv T (callM T k own b args dst st).2 ∧ HoistedIn T f (callM T k own b args dst st).2.t.fns.toList := by
  have hi := (call_sim hb hv hB args hw dst rfl st h).2.2
  -- both branches of `callM` record the key in the memo
  have hmemo : ∃ g, (callM T k own b args dst st).2.memo[k]? = some g := by
    simp only [callM, hf]
    split
    · rename_i g hg; exact ⟨g, hg⟩
    · exact ⟨(addKeyM k (k.n + own) (k.codeM b) st).1, by simp⟩
  obtain ⟨g, hg⟩ := hmemo
  exact ⟨hi, k, g, hn, hcode, hmem, hret, hw.trans (congrArg List.length hwd), hfr, hi.2 k g hg⟩

/-- A property of the state after a statement that holds after its second part from every state
with the invariant holds after the statement. -/
theorem seqM_after {T : FnTable} {P : LSt → Prop} {a b : LM} {A : Flat.Stmt} (ha : Sim T a A)
    (hb : ∀ st, Inv T st → P (b st).2) : ∀ st, Inv T st → P (seqM a b st).2 :=
  fun st h => hb _ ((ha st h).2.2)

/-- A step `f` whose body passes `memOk` and returns words leaves its hoisted callee in the
functions. The step's code is two pieces of straight-line code, the call through the memo, and one
more piece; the call records its key (`callM_hoisted`), and the code after it only appends
functions. -/
theorem extrasStep_hoisted {T : FnTable} (hT : T.Coh) {f : FnDef} (hf : T.get? f.name = some f)
    (hm : f.body.memOk = true) (hwr : f.body.wordRet = true) {st : LSt} (h : Inv T st) :
    HoistedIn T f (extrasStep T st f).t.fns.toList := by
  -- the facts `call_sim` needs, as `lowerTA_sim` derives them for a coherent call
  obtain ⟨hc, hfe⟩ := coh_body hT (callB_coh hf (varArgs f.params f.params id))
  have hB : ∀ tm' locs' n' d', ∀ f', T.get? f.name = some f' →
      lowerM f'.body tm' ⟨locs', n', d'⟩ = lowerMA f.body f.body.sbt tm' ⟨locs', n', d'⟩ (slotsIn locs') := by
    intro tm' locs' n' d' f' hf'
    rw [hfe f' hf']; exact (lowerMA_eq _ _ _ _ _).symm
  -- the two emits keep the invariant, and the call of a word-returning callee comes next
  simp only [extrasStep, hm, ite_true, lowerT, lowerTA]
  refine seqM_after (P := fun s => HoistedIn T f s.t.fns.toList) (emit_sim _ _) ?_ st h
  intro st1 h1
  refine seqM_after (P := fun s => HoistedIn T f s.t.fns.toList) (emit_sim _ _) ?_ st1 h1
  intro st2 h2
  simp only [hwr, ↓reduceIte]
  refine (seqM_hoisted (emit_sim _ _) _ ?_).2
  exact callM_hoisted (lowerTA_sim T hT _ hc _ _ _ _) (coh_val hfe) (hB _ _ _ _) _ rfl _ h2 hf rfl
    (by simp [CallKey.code, calleeOf, hwr, calleeCode]) (by simp [hwr])
    (by simp [calleeOf, hwr]) rfl (by simp [calleeOf, hwr])

/-- The table index that `Mod.withExtras` starts from, of the program's functions renamed, is
right: adding functions one by one keeps an index right. -/
theorem addFnT_fold_good : ∀ (fs : List Tab.Fn) (t : FnTab), t.Good →
    (fs.foldl (fun t f => (addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) t).Good
  | [], _, h => h
  | _ :: fs, t, h => addFnT_fold_good fs _ (addFnT_spec _ t h).2.2

/-- Every function `f` that `Mod.withExtras` adds to a lowered program, whose body passes `memOk`
and returns words, is in the resulting table as the callee `calleeOf` builds for it, hoisted
against the table before naming: its name, body, block, return operands and frame are the callee's,
hoisting its body adds none of its functions, and every call of it passes the words of `callOpsB`.
This holds when the table with the extras is coherent and every function of `extras` is the
table's function of its name, so that names in `extras` are not shadowed. The fold keeps the table
lowering's invariant (`extrasFold_inv`); the step of `f` records `f`'s key (`extrasStep_hoisted`);
later steps only append functions, and `KeyOk.get` reads the function off the key's entry. -/
theorem extrasHoist (T extras : FnTable) (l : Compile.Lowered) (f : FnDef) (hT : FnTable.Coh (T ++ extras))
    (hx : ∀ f' ∈ extras, (T ++ extras).get? f'.name = some f') (hf : f ∈ extras)
    (hmem : f.body.memOk = true) (hwr : f.body.wordRet = true) :
    ∃ (g : Nat) (fn : Tab.Fn) (fs : List Tab.Fn),
      Tab.nameFns fs = (Mod.withExtras T extras l).tab.funs ∧ fs[g]? = some fn ∧
      (hoistS (calleeOf f.name f.body).body fs).2 = fs ∧
      fn.body = (hoistS (calleeOf f.name f.body).body fs).1 ∧
      fn.name = f.name ∧ fn.ret = (calleeOf f.name f.body).ret ∧
      fn.words = (callOpsB false f.params).length ∧ fn.frame = (calleeOf f.name f.body).frame ∧
      fn.data = (callFrame f.body).data := by
  -- the fold of `Mod.withExtras`, from its start state
  let st0 : LSt := ⟨l.tab.funs.foldl (fun t f =>
    (addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅⟩
  have h0 : Inv (T ++ extras) st0 :=
    ⟨addFnT_fold_good _ _ fun fn => by simp [findFn], fun k g hk => by simp [st0] at hk⟩
  have heq : (Mod.withExtras T extras l).tab.funs =
      Tab.nameFns (extras.foldl (extrasStep (T ++ extras)) st0).t.fns.toList := rfl
  rw [heq]
  generalize T ++ extras = T' at hT hx h0 ⊢
  -- the step of `f` records its key, and the steps after it keep the entry right
  obtain ⟨pre, post, he⟩ := List.append_of_mem hf
  have hpre := extrasFold_inv hT pre (fun g hg => hx g (by simp [he, hg])) st0 h0
  have hhf := hx f hf
  have hstep := extrasStep_hoisted hT hhf hmem hwr hpre.1
  have hpost := extrasFold_inv hT post (fun g hg => hx g (by simp [he, hg])) _
    (extrasStep_inv hT hhf hpre.1).1
  obtain ⟨k, g, hn, hcode, hmm, hret, hwd, hfr, hk⟩ := hstep.mono hpost.2
  obtain ⟨hget, hfix⟩ := KeyOk.get hk (hn ▸ hhf)
  rw [he, List.foldl_append, List.foldl_cons]
  refine ⟨g, _, _, rfl, hget, ?_, ?_, hn, hret, hwd, hfr, hmm⟩
  · rw [← hcode]; exact hfix
  · rw [← hcode]

end Millipede.Comp.X64
