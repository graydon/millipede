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
- `callTm_vars`, `callTm_dsz` and `callTm_conf`: the tail mode a plain call lowers its callee in
  meets the tail-mode facts of `ExportStatic`.

`ExtrasHoist.Statement` is the open claim that the table `Mod.withExtras` builds holds such a
function for every function it adds, which needs `callM_fn` carried through the fold over the extras.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Flat.Tab Millipede.Flat.LT

/-- The kinds of parameters `ps` all passed by value: every one is `word`. This is data. -/
def wordKinds (ps : List Ty) : List ParamKind := ps.map fun _ => .word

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

/-! ## The table a module builds -/

/-- Every function `f` that `Mod.withExtras` adds to a lowered program, under the coherence of the
table and the body that the table lowering needs, is in the resulting table as a function with the
callee's frame and as body the hoisted `lowerM` of `f`'s body in the tail mode `callTm` at the code
position of the export's entry shape with every parameter passed by value. The functions it hoists
against are the table before naming, and hoisting the body adds none of them. Open: it needs
`callM_fn` carried through the fold of `Mod.withExtras` from a state whose memo is empty. -/
def ExtrasHoist.Statement : Prop :=
  ∀ (T extras : FnTable) (l : Compile.Lowered) (f : FnDef) (ws : List UInt64) (bp : Nat),
    FnTable.Coh (T ++ extras) → (T ++ extras).get? f.name = some f → f ∈ extras →
    f.body.memOk = true →
    ∃ (g : Nat) (fn : Tab.Fn) (fs : List Tab.Fn),
      Tab.nameFns fs = (Mod.withExtras T extras l).tab.funs ∧ fs[g]? = some fn ∧
      (hoistS (lowerM f.body (callTm f.body)
        ((exportShape f.params f.ret (wordKinds f.params) f.body.wordParam ws bp).code
          (kindFrame f.params (wordKinds f.params)))) fs).2 = fs ∧
      fn.body = (hoistS (lowerM f.body (callTm f.body)
        ((exportShape f.params f.ret (wordKinds f.params) f.body.wordParam ws bp).code
          (kindFrame f.params (wordKinds f.params)))) fs).1 ∧
      fn.name = f.name

end Millipede.Comp.X64
