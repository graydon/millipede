module

public import Millipede.Link.SrcEntry
public import Millipede.Compile.LowerTabProof

@[expose] public section

/-!
# The hoisted function of an export

A module compiles each callee once into its table of functions. The table lowering keeps a memo
from a call's key, which names the callee and fixes its tail mode and parameter locations, to the
index of the function it made, so a call of the export names a table function whose body is the
hoisted inline lowering `lowerM` of the export's body at the key's position. A function a module
exports is lowered as the callee of a plain call `callB`, which passes every parameter by value,
so its parameters all have kind `word`, and the key's position is then the code position of the
export's entry shape `exportShape` that `SrcPre.entry_msim` is about.

Theorem map:
- `KeyOk.get`: a memo entry that `KeyOk` vouches for names the table function whose body is the
  hoisted `lowerM` of the callee at the key's position.
- `callM_fn`: a call of a callee of the table names a function, recorded in the memo, whose body
  is that hoisted lowering; from `call_sim` and `KeyOk.get`.
- `slotW_wordKinds`, `kindFrame_wordKinds` and `exportShape_code_callFrame`: with every parameter
  of kind `word`, the export's entry shape places the parameters, the result and the free memory
  where `callFrame` does.
- `callTm_vars`, `callTm_dsz`, `callTm_conf` and `callTm_tmOk` (from `callTm_ok`): the tail mode
  a plain call lowers its callee in meets the tail-mode facts of `ExportStatic`.
- `extrasHoist`: the table `Mod.withExtras` builds holds, for every function it adds, a function of
  that name whose body is the hoisted `lowerM` at the export's entry shape and whose word count is
  that of `callOps`. The fold keeps the table
  lowering's invariant (`extrasFold_inv`, from `extrasStep_inv`), the step of the function records
  its key (`extrasStep_hoisted`, from `callM_hoisted`, which uses `callM_fn`), and later steps only
  append functions (`HoistedIn.mono`).
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-! ## The function at a key -/

/-- A memo entry `g` of key `k` that `KeyOk` vouches for against the functions `fs` names the
function of `fs` that carries the key's name, frame, return operands and word count, the memory need
of the key's position plus the body's, and as body the hoisted `lowerM` of the callee `f` at the
key's tail mode and position; hoisting that body adds no function to `fs`. -/
theorem KeyOk.get {T : FnTable} {k : CallKey} {g : Nat} {fs : List Tab.Fn} {f : FnDef}
    (h : KeyOk T k g fs) (hf : T.get? k.name = some f) :
    fs[g]? = some ⟨k.name, k.fr, k.n + f.body.memNeed,
      (hoistS (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩) fs).1, k.ret, k.words⟩ ∧
    (hoistS (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩) fs).2 = fs :=
  ⟨findFn_get _ _ _ (h f hf).2, (h f hf).1⟩

/-- A call through the memo of a callee `f` of the table, under the hypotheses of `call_sim`, is a
call of a function `g` that the resulting state's memo records for the key, and that function's
body is the hoisted `lowerM` of `f`'s body at the key's tail mode and position, against the
resulting state's functions. The proof reads `g` off the call statement, finds it in the memo of
either branch of `callM`, and applies `KeyOk.get` to the invariant that `call_sim` keeps. -/
theorem callM_fn {T : FnTable} {k : CallKey} {mb : FM String Nat} {v : Nat} {b : LM}
    {B : Flat.Stmt} (hb : Sim T b B)
    (hm : FM.Spec (FM.NameR T fun f => f.body.memNeed) (FM.callee T k.name k.name mb) v)
    (hv : ∀ f, T.get? k.name = some f → f.body.memNeed = v)
    (hB : ∀ f, T.get? k.name = some f → lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩ = B)
    (args : List Operand) (hw : k.words = args.length) (dst : Nat) {st : LSt} (h : Inv T st)
    {f : FnDef} (hf : T.get? k.name = some f) :
    ∃ g, (callM T k mb b args dst st).1 = .call g args dst ∧
      (callM T k mb b args dst st).2.memo[k]? = some g ∧
      (callM T k mb b args dst st).2.t.fns.toList[g]? = some ⟨k.name, k.fr, k.n + f.body.memNeed,
        (hoistS (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩)
          (callM T k mb b args dst st).2.t.fns.toList).1, k.ret, k.words⟩ := by
  have hinv := (call_sim hb hm hv hB args hw dst st h).2.2
  -- both branches of `callM` record the key in the memo
  have hmemo : ∃ g, (callM T k mb b args dst st).1 = .call g args dst ∧
      (callM T k mb b args dst st).2.memo[k]? = some g := by
    simp only [callM, hf]
    split
    · rename_i g hg; exact ⟨g, rfl, hg⟩
    · exact ⟨_, rfl, by simp⟩
  obtain ⟨g, hc, hg⟩ := hmemo
  exact ⟨g, hc, hg, (KeyOk.get (hinv.2.1 k g hg) hf).1⟩

/-! ## The export's position -/

/-- With every parameter passed by value, the export's parameter locations with the marked ones
moved to frame slots are the locations `paramLocs` gives a plain call's callee. -/
theorem slotW_wordKinds (wp : Nat → Bool) :
    ∀ (ps : List Ty) (o j : Nat), slotW wp (kindLocs ps (wordKinds ps) o) j = paramLocs wp ps o j
  | [], _, _ => rfl
  | t :: ts, o, j => by
    have ih := slotW_wordKinds wp ts (o + t.size) (j + 1)
    simp only [wordKinds, List.map_cons, kindLocs, ParamKind.loc, ParamKind.bytes, slotW,
      paramLocs] at ih ⊢
    rw [ih]; rfl

/-- With every parameter passed by value, the parameters take their types' sizes in the callee's
region. -/
theorem kindFrame_wordKinds : ∀ ps : List Ty, kindFrame ps (wordKinds ps) = ctxSize ps
  | [] => rfl
  | t :: ts => by
    simp only [wordKinds, List.map_cons, kindFrame, ParamKind.bytes, ctxSize] at *
    rw [show kindFrame ts (List.map (fun _ => ParamKind.word) ts) = ctxSize ts from
      kindFrame_wordKinds ts]

/-- The code position of an export's entry shape, with every parameter passed by value and the
parameters that `body.wordParam` marks in frame slots, is the position at which a plain call
lowers its callee `body`: the parameters where `callFrame` puts them, the result just above them,
and free memory above the result. -/
theorem exportShape_code_callFrame {ps : List Ty} {r : Ty} (body : Exp [] ps r) (ws : List UInt64)
    (bp : Nat) :
    (exportShape ps r (wordKinds ps) body.wordParam ws bp).code (kindFrame ps (wordKinds ps)) =
      ⟨(callFrame body).paramLocs, (callFrame body).paramBytes + r.size,
        (callFrame body).paramBytes⟩ := by
  simp only [FrameShape.code, exportShape, slotW_wordKinds, kindFrame_wordKinds]

/-! ## The tail mode -/

/-- The tail mode in which a plain call lowers its callee `body`: the result in frame slots from
`firstFree` when the body can produce it there, and in memory otherwise. This is data. -/
def callTm {ps : List Ty} {r : Ty} (body : Exp [] ps r) : Tl :=
  if body.Conf (.word (callFrame body).firstFree) then .word (callFrame body).firstFree else .none

/-- The callee's tail mode writes no variable in place. -/
theorem callTm_vars {ps : List Ty} {r : Ty} (body : Exp [] ps r) : (callTm body).vars = [] := by
  unfold callTm; split <;> rfl

/-- The callee's tail mode puts at most the result's size at the result's destination. -/
theorem callTm_dsz {ps : List Ty} {r : Ty} (body : Exp [] ps r) : (callTm body).dsz r ≤ r.size := by
  unfold callTm; split <;> simp [Tl.dsz]

/-- The callee can produce its result in its tail mode. -/
theorem callTm_conf {ps : List Ty} {r : Ty} (body : Exp [] ps r) : body.Conf (callTm body) = true := by
  unfold callTm; split
  · assumption
  · cases body <;> rfl

/-- The callee's tail mode fits the parameters a plain call passes, whatever their writable flags:
a word result goes to the first slot above the parameters' slots. -/
theorem callTm_ok {ps : List Ty} {r : Ty} (body : Exp [] ps r) (W : List Bool) :
    (callTm body).Ok W (paramLocs body.wordParam ps 0 0) := by
  unfold callTm; split
  · exact Tl.Ok.word_top _ (SlotsOk.paramLocs _ ps 0 0)
  · trivial

/-- The tail mode fact `ExportStatic.tmOk` for the callee's tail mode, with every parameter passed
by value: the export's parameter locations are those of a plain call's callee (`slotW_wordKinds`),
and `callTm_ok` holds for every writable flag. -/
theorem callTm_tmOk {ps : List Ty} {r : Ty} (body : Exp [] ps r) :
    (callTm body).Ok (kindW (wordKinds ps)) (slotW body.wordParam (kindLocs ps (wordKinds ps) 0) 0) := by
  rw [slotW_wordKinds]; exact callTm_ok body _

/-! ## The table a module builds -/

/-- The code position at which a plain call lowers its callee `f`: the parameters where `callFrame`
puts them, the result above them, and free memory above the result. This is data. -/
def calleePos (f : FnDef) : CodePos :=
  ⟨(callFrame f.body).paramLocs, (callFrame f.body).paramBytes + f.ret.size,
    (callFrame f.body).paramBytes⟩

/-- The return operands of the function that a plain call of `f` hoists: the result's slots from
the callee's first free slot when the body can produce its result in word mode, which is the tail
mode `callTm` picks, and none otherwise, when the result stays in memory above the parameters. This
is data. -/
def calleeRet (f : FnDef) : List Flat.Operand :=
  if f.body.Conf (.word (callFrame f.body).firstFree) then
    Flat.retSlots (callFrame f.body).firstFree f.ret.slotN else []

/-- The functions `fs` hold the hoisted callee `f` of a plain call: some key with `f`'s name, the
tail mode `callTm`, the position `calleePos`, the return operands `calleeRet` and the word count of
a call of `f` has a memo index that `KeyOk` vouches for against `fs`. This is proof-only evidence. -/
def HoistedIn (T : FnTable) (f : FnDef) (fs : List Tab.Fn) : Prop :=
  ∃ k g, k.name = f.name ∧ k.tm = callTm f.body ∧ (⟨k.locs, k.n, k.d⟩ : CodePos) = calleePos f ∧
    k.ret = calleeRet f ∧ k.words = (callOps f.body.wordParam f.params).length ∧ KeyOk T k g fs

theorem HoistedIn.mono {T : FnTable} {f : FnDef} {fs fs' : List Tab.Fn} (h : HoistedIn T f fs)
    (hp : fs <+: fs') : HoistedIn T f fs' := by
  obtain ⟨k, g, h1, h2, h3, h6, h5, h4⟩ := h
  exact ⟨k, g, h1, h2, h3, h6, h5, h4.mono hp⟩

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

/-- A call through the memo of the callee `f` of a plain call, with the key of `f`'s name, the tail
mode `callTm` and the position `calleePos`, keeps the invariant and leaves the hoisted callee in the
functions: the call records its key (`callM_fn`), and the invariant vouches for the entry. -/
theorem callM_hoisted {T : FnTable} {k : CallKey} {mb : FM String Nat} {v : Nat} {b : LM}
    {B : Flat.Stmt} (hb : Sim T b B)
    (hm : FM.Spec (FM.NameR T fun f => f.body.memNeed) (FM.callee T k.name k.name mb) v)
    (hv : ∀ f, T.get? k.name = some f → f.body.memNeed = v)
    (hB : ∀ f, T.get? k.name = some f → lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩ = B)
    (args : List Operand) (hw : k.words = args.length) (dst : Nat) {st : LSt} (h : Inv T st)
    {f : FnDef} (hf : T.get? k.name = some f) (hn : k.name = f.name) (htm : k.tm = callTm f.body)
    (hpos : (⟨k.locs, k.n, k.d⟩ : CodePos) = calleePos f) (hret : k.ret = calleeRet f)
    (hwd : args = callOps f.body.wordParam f.params) :
    Inv T (callM T k mb b args dst st).2 ∧ HoistedIn T f (callM T k mb b args dst st).2.t.fns.toList := by
  obtain ⟨g, -, hg, -⟩ := callM_fn hb hm hv hB args hw dst h hf
  have hi := (call_sim hb hm hv hB args hw dst st h).2.2
  exact ⟨hi, k, g, hn, htm, hpos, hret, hw.trans (congrArg List.length hwd), hi.2.1 k g hg⟩

/-- A property of the state after a statement that holds after its second part from every state
with the invariant holds after the statement. -/
theorem seqM_after {T : FnTable} {P : LSt → Prop} {a b : LM} {A : Flat.Stmt} (ha : Sim T a A)
    (hb : ∀ st, Inv T st → P (b st).2) : ∀ st, Inv T st → P (seqM a b st).2 :=
  fun st h => hb _ ((ha st h).2.2)

/-- A step `f` whose body passes `memOk` leaves its hoisted callee in the functions. The step's
code is three pieces of straight-line code, the call through the memo, and one more piece; the
call records its key in the memo (`callM_fn`), whose entry the invariant vouches for, and the code
after it only appends functions. -/
theorem extrasStep_hoisted {T : FnTable} (hT : T.Coh) {f : FnDef} (hf : T.get? f.name = some f)
    (hm : f.body.memOk = true) {st : LSt} (h : Inv T st) :
    HoistedIn T f (extrasStep T st f).t.fns.toList := by
  -- the facts `call_sim` needs, as `lowerTA_sim` derives them for a coherent call
  obtain ⟨hc, hfe⟩ := coh_body hT (callB_coh hf (varArgs f.params f.params id))
  have hmn := FM.callee_name_spec f.name (memNeedT_spec T hT f.body hc) (coh_val hfe)
  have hB : ∀ tm' locs' n' d', ∀ f', T.get? f.name = some f' →
      lowerM f'.body tm' ⟨locs', n', d'⟩ = lowerMA f.body f.body.sbt tm' ⟨locs', n', d'⟩ (slotsIn locs') := by
    intro tm' locs' n' d' f' hf'
    rw [hfe f' hf']; exact (lowerMA_eq _ _ _ _ _).symm
  -- the three emits keep the invariant
  simp only [extrasStep, hm, ite_true, lowerT, lowerTA]
  refine seqM_after (P := fun s => HoistedIn T f s.t.fns.toList) (emit_sim _ _) ?_ st h
  intro st1 h1
  refine seqM_after (P := fun s => HoistedIn T f s.t.fns.toList) (emit_sim _ _) ?_ st1 h1
  intro st2 h2
  refine seqM_after (P := fun s => HoistedIn T f s.t.fns.toList) (emit_sim _ _) ?_ st2 h2
  intro st3 h3
  split
  · rename_i hconf
    refine (seqM_hoisted (emit_sim _ _) _ ?_).2
    exact callM_hoisted (lowerTA_sim T hT _ hc _ _ _ _) hmn (coh_val hfe) (hB _ _ _ _) _ rfl _ h3 hf rfl
      (by simp [callTm, hconf]) rfl (by simp [calleeRet, hconf]) rfl
  · rename_i hconf
    refine (seqM_hoisted (emit_sim _ _) _ ?_).2
    exact callM_hoisted (lowerTA_sim T hT _ hc _ _ _ _) hmn (coh_val hfe) (hB _ _ _ _) _ rfl _ h3 hf rfl
      (by simp [callTm, hconf]) rfl (by simp [calleeRet, hconf]) rfl

/-- The table index that `Mod.withExtras` starts from, of the program's functions renamed, is
right: adding functions one by one keeps an index right. -/
theorem addFnT_fold_good : ∀ (fs : List Tab.Fn) (t : FnTab), t.Good →
    (fs.foldl (fun t f => (addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) t).Good
  | [], _, h => h
  | _ :: fs, t, h => addFnT_fold_good fs _ (addFnT_spec _ t h).2.2

/-- Every function `f` that `Mod.withExtras` adds to a lowered program is in the resulting table as
a function named `f.name` whose body is the hoisted `lowerM` of `f`'s body in the tail mode
`callTm`, at the code position of the export's entry shape with every parameter passed by value;
it is hoisted against the table before naming, hoisting the body adds none of its functions, and
every call of it passes the words of `callOps`.
This holds when the table with the extras is coherent, every function of `extras` is the table's
function of its name, so that names in `extras` are not shadowed, and `f`'s body passes `memOk`.
The fold keeps the table lowering's invariant (`extrasFold_inv`); the step of `f` records `f`'s key
(`extrasStep_hoisted`); later steps only append functions, and `KeyOk.get` reads the function off
the key's entry. -/
theorem extrasHoist (T extras : FnTable) (l : Compile.Lowered) (f : FnDef) (ws : List UInt64)
    (bp : Nat) (hT : FnTable.Coh (T ++ extras))
    (hx : ∀ f' ∈ extras, (T ++ extras).get? f'.name = some f') (hf : f ∈ extras)
    (hmem : f.body.memOk = true) :
    ∃ (g : Nat) (fn : Tab.Fn) (fs : List Tab.Fn),
      Tab.nameFns fs = (Mod.withExtras T extras l).tab.funs ∧ fs[g]? = some fn ∧
      (hoistS (lowerM f.body (callTm f.body)
        ((exportShape f.params f.ret (wordKinds f.params) f.body.wordParam ws bp).code
          (kindFrame f.params (wordKinds f.params)))) fs).2 = fs ∧
      fn.body = (hoistS (lowerM f.body (callTm f.body)
        ((exportShape f.params f.ret (wordKinds f.params) f.body.wordParam ws bp).code
          (kindFrame f.params (wordKinds f.params)))) fs).1 ∧
      fn.name = f.name ∧ fn.ret = calleeRet f ∧ fn.words = (callOps f.body.wordParam f.params).length := by
  rw [exportShape_code_callFrame]
  -- the fold of `Mod.withExtras`, from its start state
  let st0 : LSt := ⟨l.tab.funs.foldl (fun t f =>
    (addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅, ∅⟩
  have h0 : Inv (T ++ extras) st0 :=
    ⟨addFnT_fold_good _ _ fun fn => by simp [findFn], fun k g hk => by simp [st0] at hk,
      fun n v hn => by simp [st0] at hn⟩
  have heq : (Mod.withExtras T extras l).tab.funs =
      Tab.nameFns (extras.foldl (extrasStep (T ++ extras)) st0).t.fns.toList := rfl
  rw [heq]
  generalize T ++ extras = T' at hT hx h0 ⊢
  -- the step of `f` records its key, and the steps after it keep the entry right
  obtain ⟨pre, post, he⟩ := List.append_of_mem hf
  have hpre := extrasFold_inv hT pre (fun g hg => hx g (by simp [he, hg])) st0 h0
  have hhf := hx f hf
  have hstep := extrasStep_hoisted hT hhf hmem hpre.1
  have hpost := extrasFold_inv hT post (fun g hg => hx g (by simp [he, hg])) _
    (extrasStep_inv hT hhf hpre.1).1
  obtain ⟨k, g, hn, htm, hpos, hret, hwd, hk⟩ := hstep.mono hpost.2
  obtain ⟨hget, hfix⟩ := KeyOk.get hk (hn ▸ hhf)
  rw [he, List.foldl_append, List.foldl_cons]
  refine ⟨g, _, _, rfl, hget, ?_, ?_, hn, hret, hwd⟩
  · rw [← htm]; simp only [calleePos] at hpos; rw [← hpos]; exact hfix
  · rw [← htm]; simp only [calleePos] at hpos; rw [← hpos]

end Millipede.Comp.X64
