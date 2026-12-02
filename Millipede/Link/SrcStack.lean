module

public import Millipede.Link.SrcBound

@[expose] public section

/-!
# The stack bound of an export

A compiled export declares as its stack its open bound `needsOpen`, in which each call of an import
counts the import's declared stack. `exportStack` proves `ExportStack.Statement`: this bound is
within the stack that a Core call of the export's function charges, when every import's declared
stack is within the charge of its own Core function.

The proof runs from the source to the module's code:
- `Flat.lowerM_callBytesH`: the lowering keeps the Flat call measure in which a call of an import's
  name counts the import's stack (`Stmt.callBytesH`) within Core's stack measure, when each hook is
  within its Core charge (`Exp.StackHooks`, from `Exp.stackHooks_of`).
- `hoist_needsOpen_le` and `needsOpen_le_of_code`: a module function that renumbers into the hoisted
  code of a Flat statement has an open bound within its frame plus that statement's hooked measure.
- `viewPre_needsOpen_le`: the export's bound before the passes is within its Core charge, from the
  export's whole code in the program of added functions (`OpenProgFacts.whole`).
- `needsOpen_le_of_shrinks` with `idOpsFn_shrinks`, `branch_shrinks`, `insert_shrinks` and
  `alloc_shrinks`: each pass keeps every function's bound, so `viewP_needsOpen_le` bounds the
  bound after the passes by the bound before them.
-/

namespace Millipede.Flat

open Lin (Stmt.callBytes)

/-- The Flat call measure in which a call of a callee whose name `hooks` maps to a number counts
that number instead of its frame and body: the stack of an import that the call runs. -/
def Stmt.callBytesH (frameModel : FrameModel) (hooks : String → Option Nat) : Stmt → Nat
  | .seq a b => max (a.callBytesH frameModel hooks) (b.callBytesH frameModel hooks)
  | .ite _ t e => max (t.callBytesH frameModel hooks) (e.callBytesH frameModel hooks)
  | .while pre _ body => max (pre.callBytesH frameModel hooks) (body.callBytesH frameModel hooks)
  | .call name fr _ body _ _ _ =>
    match hooks name with
    | some s => s
    | none => frameModel.frame fr + body.callBytesH frameModel hooks
  | .ext _ _ _ _ c => cCallStack c
  | _ => 0

/-- A statement whose call measure is zero under every frame model makes no call, so its hooked
measure is zero too. -/
theorem Stmt.callBytesH_of_cb {frameModel : FrameModel} {hooks : String → Option Nat} :
    ∀ {s : Stmt}, (∀ fm : FrameModel, Stmt.callBytes fm s = 0) → s.callBytesH frameModel hooks = 0
  | .seq a b, h | .ite _ a b, h | .while a _ b, h => by
    have ha : ∀ fm : FrameModel, Stmt.callBytes fm a = 0 := fun fm => by
      have := h fm; simp only [Stmt.callBytes] at this; omega
    have hb : ∀ fm : FrameModel, Stmt.callBytes fm b = 0 := fun fm => by
      have := h fm; simp only [Stmt.callBytes] at this; omega
    simp only [Stmt.callBytesH, Stmt.callBytesH_of_cb ha, Stmt.callBytesH_of_cb hb]; rfl
  | .call .., h => by
    have := h ⟨fun w => w + 1, fun hab => by omega⟩
    simp only [Stmt.callBytes] at this; omega
  | .ext .., h => by
    have := h frameModel
    simpa [Stmt.callBytes, Stmt.callBytesH] using this
  | .skip, _ | .mov .., _ | .bin .., _ | .load .., _ | .store .., _ | .tick _, _ | .base _, _ => rfl

/-- Every call of a term whose callee's name `hooks` maps to a number charges at least that number
in Core: a by-value call `callB name body` charges its callee's frame and body, and a call with
reference arguments calls no hooked callee. This is proof-only evidence. -/
def _root_.Millipede.Exp.StackHooks (frameModel : FrameModel) (hooks : String → Option Nat) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.StackHooks frameModel hooks ∧ e₂.StackHooks frameModel hooks
  | _, _, .ite _ e₁ e₂ => e₁.StackHooks frameModel hooks ∧ e₂.StackHooks frameModel hooks
  | _, _, .match_ _ eE eO => eE.StackHooks frameModel hooks ∧ eO.StackHooks frameModel hooks
  | _, _, .extMut _ _ kont => kont.StackHooks frameModel hooks
  | _, _, .callB name body _ =>
    match hooks name with
    | some s => s ≤ frameModel.frame (frameWords (calleeWords body)) + body.stackBytes frameModel
    | none => body.StackHooks frameModel hooks
  | _, _, .put _ _ _ kont => kont.StackHooks frameModel hooks
  | _, _, .take (dflt := _) _ _ kont => kont.StackHooks frameModel hooks
  | _, _, .borrowShr _ body kont => body.StackHooks frameModel hooks ∧ kont.StackHooks frameModel hooks
  | _, _, .borrowMut _ body kont => body.StackHooks frameModel hooks ∧ kont.StackHooks frameModel hooks
  | _, _, .assign _ _ kont => kont.StackHooks frameModel hooks
  | _, _, .case _ _ eP eQ => eP.StackHooks frameModel hooks ∧ eQ.StackHooks frameModel hooks
  | _, _, .callRefB name _ body _ kont =>
    hooks name = none ∧ body.StackHooks frameModel hooks ∧ kont.StackHooks frameModel hooks
  | _, _, .loop _ _ _ c body kont =>
    c.StackHooks frameModel hooks ∧ body.StackHooks frameModel hooks ∧ kont.StackHooks frameModel hooks
  | _, _, _ => True

/-- The hooked Flat call measure of lowered code is within Core's stack measure, when every hooked
call charges at least its hook in Core (`Exp.StackHooks`). The proof follows `lowerM_callBytes`; a
hooked call counts its hook, which its Core charge covers. -/
theorem lowerM_callBytesH (frameModel : FrameModel) (hooks : String → Option Nat)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (hS : e.StackHooks frameModel hooks) :
    ∀ (tm : Tl) (locs : List Loc) (n d : Nat),
      (lowerM e tm ⟨locs, n, d⟩).callBytesH frameModel hooks ≤ e.stackBytes frameModel := by
  induction e <;> intro tm locs n d
  case call => exact nomatch ‹FMem _ []›
  case callRef => exact nomatch ‹FMem _ []›
  case callB ps r name body _ ih =>
    have := callee_frame_le' frameModel body
    simp only [Exp.StackHooks] at hS
    simp only [lowerM, Exp.stackBytes]
    cases hh : hooks name with
    | some s =>
      rw [hh] at hS
      split <;> cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] <;> omega
    | none =>
      rw [hh] at hS
      have := ih hS .none (paramLocs body.wordParam ps 0 0) (ctxSize ps + r.size) (ctxSize ps)
      have := ih hS (.word (FR + slotsIn (paramLocs body.wordParam ps 0 0)))
        (paramLocs body.wordParam ps 0 0) (ctxSize ps + r.size) (ctxSize ps)
      split
      · rename_i hw
        have := callee_frame_le_word frameModel body hw
        cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] <;> omega
      · cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] <;> omega
  case let_ s _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.StackHooks] at hS
    have h1 := ih₁ hS.1 .none locs (n + s.size) n
    have h1' := ih₁ hS.1 (.word (FR + slotsIn locs)) locs (n + s.size) n
    simp only [lowerM, Exp.stackBytes]
    split
    · have h2 := ih₂ hS.2 tm.up (.slot n (FR + slotsIn locs) s.slotN :: locs) (n + s.size) d
      split <;> simp only [Stmt.callBytesH, Stmt.callBytesH_of_cb, ldSlots_cb, implies_true] <;> omega
    · have := ih₂ hS.2 tm.up (.own n :: locs) (n + s.size) d
      simp only [Stmt.callBytesH]; omega
  case callRefB ps os r u name _ body args k ihb ihk =>
    simp only [Exp.StackHooks] at hS
    have := callee_frame_le_r frameModel body args
    have := ihb hS.2.1 (callTl r args) (rlocs body args)
      (args.frame (callConv body args) + r.size) (args.frame (callConv body args))
    have := ihk hS.2.2 tm.up (.own (n + args.frame (callConv body args)) :: locs)
      (n + args.frame (callConv body args) + r.size) d
    simp [lowerM, Stmt.callBytesH, Stmt.callBytesH_of_cb, Exp.stackBytes, hS.1]
    omega
  case mk c args =>
    simp only [lowerM]
    split
    · rename_i hfc
      rw [Stmt.callBytesH_of_cb fun fm => mkCode?_callBytes fm hfc]; omega
    · (repeat' split) <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb]
  all_goals (try simp only [Exp.StackHooks] at hS)
  all_goals (try simp [lowerM, memArm, slotArm, restArm, Stmt.callBytesH, Stmt.callBytesH_of_cb, Exp.stackBytes])
  all_goals first | grind | (repeat' split) <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb] <;> grind

end Millipede.Flat

namespace Millipede.Comp.X64

open Millipede.Flat (Stmt.callBytesH)
open Millipede.Mod

/-- The declared stack of the import that the name-keyed callee map `openCalleeImps funs J` gives
the callees named `name`, if any. This is data. -/
def hookStacks (funs : List Lin.Fn) (J : ImpMap) (name : String) : Option Nat :=
  (openCalleeImps funs J ⟨name, 0, 0, .skip, []⟩).map (·.stack)

/-- The name-keyed callee map reads only the callee's name. -/
theorem openCalleeImps_name (funs : List Lin.Fn) (J : ImpMap) (c : Flat.Callee) :
    openCalleeImps funs J c = openCalleeImps funs J ⟨c.name, 0, 0, .skip, []⟩ := rfl

/-- The needs before a function, which `needsOpen` reads at it, are within the whole list's. -/
theorem getD_take_le (l : List Nat) (n i : Nat) : (l.take n).getD i 0 ≤ l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> simp

/-- A kept function `g` of a program `V` that renumbers into `Q`, whose renumbered code is the
hoisted code of a Flat statement followed by `ret`, has an open bound within its frame plus any
bound `B` on the open bounds of the functions that code calls and on its C calls' stacks. -/
theorem needsOpen_le_of_code {V Q : Lin.Prog} {I : List Imp} {J : ImpMap} {renumbering : Nat → Nat}
    {keep : Nat → Bool} (R : OpenRenum V Q (Imp.ofList I) J renumbering keep) (frameModel : FrameModel)
    {code : List Lin.Instr} {B : Nat}
    (hb : (∀ ins ∈ code, ins.cStack ≤ B) ∧
      ∀ g a d, Lin.Instr.call (renumbering g) a d ∈ code →
        J (renumbering g) = I[g]? → (I[g]? = none → keep g = true) →
        (needsOpen frameModel I V).getD g 0 ≤ B)
    {g : Nat} {vfn : Lin.Fn} {n : String} (hkg : keep g = true) (hv : V.funs[g]? = some vfn)
    (hI : I.length ≤ g) (hcode : (vfn.renN renumbering n).code = code ++ [.ret]) :
    (needsOpen frameModel I V).getD g 0 ≤ frameModel.frame vfn.frame + B := by
  have hmax : Lin.callMax (needsOpen frameModel I V) vfn.code ≤ B := by
    refine RegAlloc.callMax_le _ _ _ (fun g' x' d' hm' => ?_) fun ins hm' => ?_
    · have hm'' : Lin.Instr.call (renumbering g') x' d' ∈ code := by
        have : Lin.Instr.call (renumbering g') x' d' ∈ vfn.code.map (Lin.Instr.ren renumbering) :=
          List.mem_map.2 ⟨_, hm', rfl⟩
        simp only [Lin.Fn.renN] at hcode
        rw [hcode] at this
        simpa using this
      obtain ⟨c1, c2⟩ := R.calls g vfn hkg hv g' x' d' hm'
      simp only [Imp.ofList_apply] at c1 c2
      exact hb.2 g' x' d' hm'' c1 c2
    · have hm'' : ins.ren renumbering ∈ code ++ [.ret] := by
        simp only [Lin.Fn.renN] at hcode
        rw [← hcode]; exact List.mem_map.2 ⟨_, hm', rfl⟩
      have hc : (ins.ren renumbering).cStack = ins.cStack := by cases ins <;> rfl
      rw [← hc]
      rcases List.mem_append.1 hm'' with hm'' | hm''
      · exact hb.1 _ hm''
      · simp at hm''; rw [hm'']; simp [Lin.Instr.cStack]
  have := callMax_mono (getD_take_le (needsOpen frameModel I V) g) vfn.code
  simp only [List.getD_eq_getElem?_getD, needsOpen_get frameModel hI hv, Option.getD_some, Lin.fnNeed]
  omega

/-- A program `V` that renumbers into `Q` (`OpenRenum`), whose imports `I` sit at functions with
names no other function shares (`ImpsNamed`), calls from the hoisted code of a Flat statement `s`
in `Q` only functions whose open bound in `V` is within the hooked call measure of `s`, in which a
call of an import's name counts its declared stack (`hookStacks`).

The proof is by induction on `s`. A call of `s` goes to a hoisted function of `Q`; when it is an
import the measure counts the import's stack, which is its bound, and otherwise it is a kept
function of `V` whose code renumbers to the hoisted callee's, so its bound is its frame plus its
callees' bounds, which the induction bounds by the callee's measure. -/
theorem hoist_needsOpen_le {V Q : Lin.Prog} {I : List Imp} {J : ImpMap} {renumbering : Nat → Nat}
    {keep : Nat → Bool} (R : OpenRenum V Q (Imp.ofList I) J renumbering keep)
    (hJ : ImpsNamed Q.funs J) (frameModel : FrameModel) :
    ∀ (s : Flat.Stmt) (fs : List Flat.Tab.Fn) (pc : Nat), Lin.Agrees (Flat.Tab.hoistS s fs).2 Q →
      (∀ ins ∈ Lin.linT (Flat.Tab.hoistS s fs).1 pc,
        ins.cStack ≤ s.callBytesH frameModel (hookStacks Q.funs J)) ∧
      ∀ g a d, Lin.Instr.call (renumbering g) a d ∈ Lin.linT (Flat.Tab.hoistS s fs).1 pc →
        J (renumbering g) = I[g]? → (I[g]? = none → keep g = true) →
        (needsOpen frameModel I V).getD g 0 ≤ s.callBytesH frameModel (hookStacks Q.funs J) := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro fs pc h
    simp only [Flat.Tab.hoistS, Lin.linT, List.mem_append, Stmt.callBytesH] at h ⊢
    have ha := iha fs pc (h.mono (Flat.Tab.hoistS_prefix b _))
    have hb := fun pc' => ihb _ pc' h
    refine ⟨fun ins hm => ?_, fun g x d hm h1 h2 => ?_⟩
    · rcases hm with hm | hm
      · have := ha.1 ins hm; omega
      · have := (hb _).1 ins hm; omega
    · rcases hm with hm | hm
      · have := ha.2 g x d hm h1 h2; omega
      · have := (hb _).2 g x d hm h1 h2; omega
  | ite c t e iht ihe =>
    intro fs pc h
    simp only [Flat.Tab.hoistS, Lin.linT, List.mem_append, List.mem_singleton, Stmt.callBytesH] at h ⊢
    have ht := iht fs (pc + 1) (h.mono (Flat.Tab.hoistS_prefix e _))
    have he := fun pc' => ihe _ pc' h
    refine ⟨fun ins hm => ?_, fun g x d hm h1 h2 => ?_⟩
    · rcases hm with ((hm | hm) | hm) | hm
      · subst hm; simp [Lin.Instr.cStack]
      · have := ht.1 ins hm; omega
      · subst hm; simp [Lin.Instr.cStack]
      · have := (he _).1 ins hm; omega
    · rcases hm with ((hm | hm) | hm) | hm
      · cases hm
      · have := ht.2 g x d hm h1 h2; omega
      · cases hm
      · have := (he _).2 g x d hm h1 h2; omega
  | «while» pre c body ihp ihb =>
    intro fs pc h
    simp only [Flat.Tab.hoistS, Lin.linT, List.mem_append, List.mem_singleton, Stmt.callBytesH] at h ⊢
    have hp := ihp fs pc (h.mono (Flat.Tab.hoistS_prefix body _))
    have hb := fun pc' => ihb _ pc' h
    refine ⟨fun ins hm => ?_, fun g x d hm h1 h2 => ?_⟩
    · rcases hm with ((hm | hm) | hm) | hm
      · have := hp.1 ins hm; omega
      · subst hm; simp [Lin.Instr.cStack]
      · have := (hb _).1 ins hm; omega
      · subst hm; simp [Lin.Instr.cStack]
    · rcases hm with ((hm | hm) | hm) | hm
      · have := hp.2 g x d hm h1 h2; omega
      · cases hm
      · have := (hb _).2 g x d hm h1 h2; omega
      · cases hm
  | call name fr mem body ret args dst ih =>
    intro fs pc h
    simp only [Flat.Tab.hoistS, Lin.linT, List.mem_singleton] at h ⊢
    -- the hoisted callee is a function of `Q` with the call's frame and the hoisted body's code
    obtain ⟨qfn, hq, hfr, hcode, -, hname⟩ := h _ _ (Flat.Tab.addFn_get
      ⟨name, fr, mem, (Flat.Tab.hoistS body fs).1, ret, args.length⟩ (Flat.Tab.hoistS body fs).2)
    have hb := ih fs 0 (h.mono (Flat.Tab.addFn_prefix _ _))
    have hk : hookStacks Q.funs J name = (J (Flat.Tab.addFn
        ⟨name, fr, mem, (Flat.Tab.hoistS body fs).1, ret, args.length⟩
        (Flat.Tab.hoistS body fs).2).1).map (·.stack) := by
      rw [openCalleeImps_named (c := ⟨name, 0, 0, .skip, []⟩) hJ hq hname]; rfl
    refine ⟨fun ins hm => by subst hm; simp [Lin.Instr.cStack], fun g x d hm h1 h2 => ?_⟩
    obtain ⟨hgq, -, -⟩ := Lin.Instr.call.inj hm
    rw [← hgq] at hk hq
    cases hI : I[g]? with
    | some im =>
      -- an import: the measure counts its declared stack, which is its bound
      rw [hI] at h1
      rw [h1] at hk
      simp only [Stmt.callBytesH, hk, Option.map_some]
      rw [needsOpen_imp frameModel V hI]
      simp
    | none =>
      -- a kept function of `V`, whose code renumbers to the hoisted callee's
      rw [hI] at h1
      rw [h1] at hk
      have hkg := h2 hI
      obtain ⟨vfn, hv⟩ := Option.isSome_iff_exists.1 (R.exists_fn g hkg)
      obtain ⟨n, hq'⟩ := R.funs g vfn hkg hv
      rw [hq] at hq'; cases hq'
      have hle : I.length ≤ g := by
        rcases Nat.lt_or_ge g I.length with hl | hl
        · simp [List.getElem?_eq_getElem hl] at hI
        · exact hl
      have hfr' : vfn.frame = fr := by simpa [Lin.Fn.renN] using hfr
      have := needsOpen_le_of_code R frameModel hb hkg hv hle hcode
      simp only [Stmt.callBytesH, hk, Option.map_none]
      rw [← hfr']
      omega
  | ext sym nr x args c =>
    intro fs pc h
    simp [Flat.Tab.hoistS, Lin.linT, Stmt.callBytesH, Lin.Instr.cStack]
  | _ =>
    intro fs pc h
    simp [Flat.Tab.hoistS, Lin.linT, Lin.Instr.cStack]

/-- The calls of a coherent term charge at least their hooks in Core (`Exp.StackHooks`) when every
name that `hooks` maps is the name of an added function of `extras` whose Core charge is at least
the hook, and no callee named by a call with reference arguments, in the term or in an added
function's body, is hooked. A hooked call's function is the added function of its name, by
coherence (`Exp.Coh`); an unhooked call's body is the term's own or an added function's, and fits
by induction. -/
theorem Exp.stackHooks_of {frameModel : FrameModel} {hooks : String → Option Nat} {extras : FnTable}
    (hcoh : extras.Coh)
    (hooked : ∀ (name : String) (st : Nat), hooks name = some st →
      ∃ f, extras.get? name = some f ∧ st ≤ f.coreStack frameModel)
    (refs : ∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras, hooks name = none)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.Coh extras)
    (hr : ∀ name ∈ e.refCallees extras, hooks name = none) :
    e.StackHooks frameModel hooks := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.StackHooks]
    cases hc : hooks name with
    | some st =>
      -- a hooked call: its function is the added function of its name
      obtain ⟨f, hget, hle⟩ := hooked _ _ hc
      simp only [Exp.Coh, hget] at he
      subst he
      exact hle
    | none =>
      -- an unhooked call: its body is the term's own or an added function's
      simp only
      cases hg : extras.get? name with
      | none =>
        simp only [Exp.Coh, hg] at he
        exact ih he (fun nm hm => hr nm (by simpa [Exp.refCallees, hg] using hm))
      | some f =>
        simp only [Exp.Coh, hg] at he
        subst he
        exact ih (hcoh _ _ hg) (refs _ (List.mem_of_find?_eq_some hg))
  | callRefB name _ body _ kont ihb ihk =>
    simp only [Exp.StackHooks]
    simp only [Exp.Coh] at he
    simp only [Exp.refCallees, List.mem_cons, List.mem_append] at hr
    refine ⟨hr name (Or.inl rfl), ?_, ihk he.2 fun nm hm => hr nm (Or.inr (Or.inr hm))⟩
    cases hg : extras.get? name with
    | none =>
      simp only [hg] at he
      exact ihb he.1 fun nm hm => hr nm (Or.inr (Or.inl (by simpa [hg] using hm)))
    | some f =>
      simp only [hg] at he
      obtain ⟨he1, -⟩ := he
      subst he1
      exact ihb (hcoh _ _ hg) (refs _ (List.mem_of_find?_eq_some hg))
  | _ =>
    simp only [Exp.StackHooks, Exp.Coh, Exp.refCallees, List.mem_append] at he hr ⊢
    all_goals first | trivial | (and_intros <;> apply_assumption <;> first | exact he | exact he.1 | exact he.2 | exact he.2.1 | exact he.2.2 | (intro n hn; apply hr; simp [hn]))

/-- The frame of the callee that a call of `body` lowers to is within the frame that Core charges
the call. -/
theorem calleeOf_frame_le (frameModel : FrameModel) {ps : List Ty} {r : Ty} (name : String)
    (body : Exp [] ps r) :
    frameModel.frame (Flat.calleeOf name body).frame ≤ frameModel.frame (frameWords (calleeWords body)) := by
  unfold Flat.calleeOf
  split
  · rename_i hw
    exact Flat.callee_frame_le_word frameModel body hw
  · exact Flat.callee_frame_le' frameModel body

/-- The open bound, before the passes, of a compiled export of a module of the driver's split that
is an added function `src.fn` is within the stack that a Core call of `src.fn` charges, when each of
the module's imports `I` declares a stack within its Core function's charge (`ImpsStack`).

The export's function renumbers into `openProg`, where it is the hoisted body of `src.fn` with the
frame of `calleeOf` (`OpenProgFacts.whole`). Its bound is its frame plus the hooked call measure of
that body (`hoist_needsOpen_le`), in which a call of an import counts the import's stack. The
lowering keeps the hooked measure within the Core measure (`Flat.lowerM_callBytesH`), because every
hooked callee is an import, whose stack is within its Core function's charge. -/
theorem viewPre_needsOpen_le {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {sg : Mod.Sig} {I : List Imp} (M : Nat)
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts)) (hP : P ∈ parts)
    (hC : P.Compiled) (hx : extras.get? src.fn.name = some src.fn) (hcoh : extras.Coh)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = src.fn.name) (hlen : I.length = P.base)
    (hS : ImpsStack extras P.out.imports I) :
    (needsOpen x64Linux.frameModel (impsBefore P.passes.maps I) (P.viewPre M)).getD (P.base + j) 0 ≤
      src.fn.coreStack x64Linux.frameModel := by
  -- the driver's check of the module, and the export's function in `openProg`
  obtain ⟨l, hl, hall⟩ := driverSplit_open hsplit
  have hck := hall P.s (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hP)
  have F := openLower_prog (M := M) (I := I) hsplit hP hC hx hcoh hexp hsrc hl hlen
  have hJ : ImpsNamed (openProg extras l M).funs (openImps (openRenOf modOf top o extras l P.s)
      P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) := Mod.openCheck_named hck _
  obtain ⟨lfn, fs, hq, hA, hfr, hcode⟩ := F.whole
  obtain ⟨vfn, hv⟩ := Option.isSome_iff_exists.1 (F.renum.exists_fn _ F.kept)
  obtain ⟨n, hq'⟩ := F.renum.funs _ vfn F.kept hv
  rw [hq] at hq'; cases hq'
  have hle : (impsBefore P.passes.maps I).length ≤ P.base + j := by simp [impsBefore, hlen]
  -- the bound is the frame plus the hooked measure of the export's body
  have H := needsOpen_le_of_code F.renum x64Linux.frameModel
    (hoist_needsOpen_le F.renum hJ x64Linux.frameModel (exportBody src.fn) fs 0 hA) F.kept hv hle hcode
  -- every hooked callee is an import, whose stack is within its Core function's charge
  have hooked : ∀ (name : String) (st : Nat),
      hookStacks (openProg extras l M).funs (openImps (openRenOf modOf top o extras l P.s)
        P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) name = some st →
      ∃ f, extras.get? name = some f ∧ st ≤ f.coreStack x64Linux.frameModel := by
    intro name st hst
    simp only [hookStacks, Option.map_eq_some_iff] at hst
    obtain ⟨im', hc, rfl⟩ := hst
    obtain ⟨g, fn, hg, hIg, hfn, hname⟩ := openCalleeImps_some hc
    simp only at hname
    obtain ⟨fn', hfn', hnm', -⟩ := Mod.openCheck_import hck hg
    unfold openRenOf at hfn; change (openFuns extras l)[_]? = some fn at hfn
    rw [hfn] at hfn'; cases hfn'
    have hb : g < P.out.imports.length := by rw [hC.run.base]; exact hg
    obtain ⟨sg', hsg⟩ : ∃ sg', P.out.imports[g]? = some sg' := ⟨_, List.getElem?_eq_getElem hb⟩
    have hsn : sg'.name = P.s.imports.getD g "" := by
      rw [← hC.run.names, List.getD_eq_getElem?_getD, List.getElem?_map, hsg]; rfl
    simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hIg
    obtain ⟨im, hig, rfl⟩ := hIg
    obtain ⟨f, hf, hst⟩ := hS g im sg' hig hsg
    refine ⟨f, by rw [← hname, hnm', ← hsn]; exact hf, ?_⟩
    simpa [Imp.before, ImpStack] using hst
  -- no callee of a call with reference arguments is hooked, by the check
  have refs : ∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras,
      hookStacks (openProg extras l M).funs (openImps (openRenOf modOf top o extras l P.s)
        P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) name = none := by
    intro f hf name hn
    cases hc : hookStacks (openProg extras l M).funs (openImps (openRenOf modOf top o extras l P.s)
        P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) name with
    | none => rfl
    | some st =>
      exfalso
      simp only [hookStacks, Option.map_eq_some_iff] at hc
      obtain ⟨im', hc, -⟩ := hc
      obtain ⟨g, fn, hg, -, hfn, hname⟩ := openCalleeImps_some hc
      simp only at hname
      obtain ⟨fn', hfn', -, hnr⟩ := Mod.openCheck_import hck hg
      unfold openRenOf at hfn; change (openFuns extras l)[_]? = some fn at hfn
      rw [hfn] at hfn'; cases hfn'
      exact hnr (by rw [hname]; exact List.mem_flatMap.2 ⟨f, hf, hn⟩)
  have hhook := Exp.stackHooks_of hcoh hooked refs src.fn.body (hcoh _ _ hx)
    (refs src.fn (List.mem_of_find?_eq_some hx))
  have hfm := calleeOf_frame_le x64Linux.frameModel src.fn.name src.fn.body
  simp only [Lin.Fn.renN] at hfr
  rw [hfr] at H
  simp only [exportBody] at H
  generalize calleePos src.fn = pos at H
  obtain ⟨locs, nb, dst⟩ := pos
  have hlow := Flat.lowerM_callBytesH x64Linux.frameModel _ src.fn.body hhook (Flat.calleeTm src.fn.body)
    locs nb dst
  unfold FnDef.coreStack
  omega

/-! ## The passes keep the open bound -/

/-- A pass that rewrites function `fn` into `fn'` makes its frame cost no more under `frameModel'`
than `fn`'s under `frameModel`, calls only functions that `fn` calls, and makes C calls with no
more stack than some C call of `fn`. This is proof-only evidence. -/
def FnShrinks (frameModel frameModel' : FrameModel) (fn fn' : Lin.Fn) : Prop :=
  frameModel'.frame fn'.frame ≤ frameModel.frame fn.frame ∧
    (∀ g args' d', Lin.Instr.call g args' d' ∈ fn'.code → ∃ args d, Lin.Instr.call g args d ∈ fn.code) ∧
    ∀ ins' ∈ fn'.code, 0 < ins'.cStack → ∃ ins ∈ fn.code, ins'.cStack ≤ ins.cStack

/-- Rewriting the functions of a program, each of them no larger (`FnShrinks`), makes the open
bound of every function no larger, with the same imports. The proof is by induction on the
function's number: a function's bound is its frame plus the bounds of the functions before it that
it calls, each of which the rewritten function's callees bound. -/
theorem needsOpen_le_of_shrinks {frameModel frameModel' : FrameModel} {I : List Imp} {P P' : Lin.Prog}
    (hlen : P'.funs.length = P.funs.length)
    (hfn : ∀ i fn fn', I.length ≤ i → P.funs[i]? = some fn → P'.funs[i]? = some fn' →
      FnShrinks frameModel frameModel' fn fn') :
    ∀ i, (needsOpen frameModel' I P').getD i 0 ≤ (needsOpen frameModel I P).getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  by_cases hi : i < I.length
  · -- an import: both bounds are its declared stack
    have him : I[i]? = some I[i] := List.getElem?_eq_getElem hi
    rw [needsOpen_imp frameModel' P' him, needsOpen_imp frameModel P him]
    exact Nat.le_refl _
  · cases hf : P.funs[i]? with
    | none =>
      -- past the functions: no bound on either side
      have hlt : P.funs.length ≤ i := by
        rcases Nat.lt_or_ge i P.funs.length with h | h
        · simp [List.getElem?_eq_getElem h] at hf
        · exact h
      have h0 : (needsOpen frameModel' I P').getD i 0 = 0 := by
        simp only [needsOpen, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by rw [Lin.needsFrom_length]; simp; omega)]; rfl
      omega
    | some fn =>
      obtain ⟨fn', hf'⟩ : ∃ fn', P'.funs[i]? = some fn' :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hf).1)⟩
      obtain ⟨h1, hc, hx⟩ := hfn i fn fn' (by omega) hf hf'
      have hle : I.length ≤ i := by omega
      -- each callee of the rewritten function is a callee of `fn`, before it or with no bound
      have h2 : Lin.callMax ((needsOpen frameModel' I P').take i) fn'.code ≤
          Lin.callMax ((needsOpen frameModel I P).take i) fn.code := by
        refine RegAlloc.callMax_le _ _ _ (fun g args' d' hm => ?_) fun ins' hm => ?_
        · obtain ⟨args, d, hm'⟩ := hc g args' d' hm
          refine Nat.le_trans ?_ (Lin.callMax_ge _ _ g args d hm')
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
          split
          · simpa [List.getD_eq_getElem?_getD] using ih g (by omega)
          · simp
        · rcases Nat.eq_zero_or_pos ins'.cStack with h0 | hpos
          · omega
          · obtain ⟨ins, hm', hle'⟩ := hx ins' hm hpos
            exact Nat.le_trans hle' (Lin.cStack_le_callMax _ _ _ hm')
      simp only [List.getD_eq_getElem?_getD, needsOpen_get frameModel' hle hf',
        needsOpen_get frameModel hle hf, Option.getD_some, Lin.fnNeed]
      omega

/-- Making identity operations moves keeps every function no larger. -/
theorem idOpsFn_shrinks (frameModel : FrameModel) (fn : Lin.Fn) :
    FnShrinks frameModel frameModel fn (RegAlloc.idOpsFn fn) := by
  refine ⟨Nat.le_refl _, fun g a d hm => ⟨a, d, ?_⟩, fun ins' hm _ => ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
    unfold RegAlloc.idOp at he
    split at he <;> (try split at he) <;> cases he <;> exact hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    refine ⟨i, hi, ?_⟩
    unfold RegAlloc.idOp; split <;> (try split) <;> simp_all [Lin.Instr.cStack]

/-- The entry copies keep every function no larger: the copies make no call. -/
theorem insert_shrinks (frameModel : FrameModel) (cp : Nat → List Nat) (zs : List (List Nat))
    (P : Lin.Prog) {i : Nat} {fn fn' : Lin.Fn} (hf : P.funs[i]? = some fn)
    (hf' : (RegAlloc.EntryCopy.insert cp zs P).funs[i]? = some fn') :
    FnShrinks frameModel frameModel fn fn' := by
  rw [RegAlloc.EntryCopy.funs_insert, hf] at hf'; cases hf'
  refine ⟨Nat.le_refl _, fun g args d hm => ?_, fun ins' hm hpos => ?_⟩
  · simp only [RegAlloc.EntryCopy.fnWith, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨ins, hm, h⟩
    · obtain ⟨y, -, h | ⟨-, -, h⟩⟩ := RegAlloc.EntryCopy.mem_preOf hm <;> cases h
    · cases ins <;> simp only [RegAlloc.EntryCopy.shift, reduceCtorEq] at h
      cases h; exact ⟨_, _, hm⟩
  · simp only [RegAlloc.EntryCopy.fnWith, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨ins, hm, rfl⟩
    · obtain ⟨y, -, h | ⟨-, -, h⟩⟩ := RegAlloc.EntryCopy.mem_preOf hm <;> subst h <;>
        simp [Lin.Instr.cStack, RegAlloc.EntryCopy.copyIns, RegAlloc.EntryCopy.zeroIns] at hpos
    · exact ⟨ins, hm, by cases ins <;> simp [RegAlloc.EntryCopy.shift, Lin.Instr.cStack]⟩

/-- A function that the branch checker accepts is no larger. -/
theorem branch_shrinks (frameModel : FrameModel) {P P' : Lin.Prog}
    {FS : Array (Array (List RegAlloc.Branch.Fact))} (h : RegAlloc.Branch.check P P' FS = true)
    {i : Nat} {fn fn' : Lin.Fn} (hf : P.funs[i]? = some fn) (hf' : P'.funs[i]? = some fn') :
    FnShrinks frameModel frameModel fn fn' := by
  obtain ⟨fn'', hf'', hok⟩ := (RegAlloc.passed_of (F := RegAlloc.Branch.fnOk FS) h).fn i fn hf
  rw [hf'] at hf''; cases hf''
  exact ⟨(RegAlloc.Branch.fnOk_spec hok).1 ▸ Nat.le_refl _,
    fun _ _ _ hm => ⟨_, _, RegAlloc.Branch.call_of_rw hok hm⟩,
    fun _ hm hpos => RegAlloc.Branch.cStack_of_rw hok hm hpos⟩

/-- A function that the allocation checker accepts, with a frame of at most as many words, is no
larger when its frame is counted in the words of `(k, c)`. -/
theorem alloc_shrinks (frameModel : FrameModel) {P P' : Lin.Prog}
    {maps : Array (Array RegAlloc.LocMap)} (h : RegAlloc.check P P' maps = true) {k c : Nat}
    {i : Nat} {fn fn' : Lin.Fn} (hf : P.funs[i]? = some fn) (hf' : P'.funs[i]? = some fn')
    (hfr : Sel.frameW k c fn'.frame ≤ fn.frame) :
    FnShrinks frameModel (frameModel.words k c) fn fn' := by
  obtain ⟨fn'', hf'', hok⟩ := (RegAlloc.checked_of h).fn i fn hf
  rw [hf'] at hf''; cases hf''
  exact ⟨frameModel.mono hfr, fun _ _ _ hm => RegAlloc.call_of_target hok hm,
    fun _ hm _ => RegAlloc.cStack_of_target hok hm⟩

/-- Rewriting the own functions of a module's view, each of them no larger, makes the open bound of
every function no larger, with the imports `I`, one per stub. -/
theorem needsOpen_view_le {frameModel frameModel' : FrameModel} {I : List Imp} {base : Nat}
    {stub stub' : Nat → Lin.Fn} {own own' : List Lin.Fn} {V V' : Lin.Prog}
    (hV : V.funs = (Mod.view base stub own).funs) (hV' : V'.funs = (Mod.view base stub' own').funs)
    (hI : I.length = base) (hl : own'.length = own.length)
    (h : ∀ (j : Nat) (a b : Lin.Fn), own[j]? = some a → own'[j]? = some b →
      FnShrinks frameModel frameModel' a b) :
    ∀ i, (needsOpen frameModel' I V').getD i 0 ≤ (needsOpen frameModel I V).getD i 0 :=
  needsOpen_le_of_shrinks (by rw [hV, hV']; simp [Mod.view, hl]) fun i fn fn' hi hf hf' => by
    rw [hV, view_get] at hf
    rw [hV', view_get] at hf'
    have hn : ¬ i < base := by omega
    simp only [hn, ite_false] at hf hf'
    exact h _ _ _ hf hf'

/-- The open bound depends on the imports only through their declared stacks, which moving an
import's arguments keeps. -/
theorem needsOpen_impsBefore (frameModel : FrameModel) (maps : Array (Array RegAlloc.LocMap))
    (I : List Imp) (V : Lin.Prog) :
    needsOpen frameModel (impsBefore maps I) V = needsOpen frameModel I V := by
  have hs : (impsBefore maps I).map (·.stack) = I.map (·.stack) := by
    apply List.ext_getElem (by simp [impsBefore])
    intro n h1 h2
    simp [impsBefore, Imp.before]
  simp only [needsOpen, hs]
  rw [show (impsBefore maps I).length = I.length by simp [impsBefore]]

/-- The open bound of a compiled export of a module of the driver's split, after the passes, is at
most its bound before them counted in whole frames: identity operations, the branch pass and the
entry copies keep every function no larger, and allocation keeps it no larger once its frame is
counted in the words of the preserved and caller-saved locations. -/
theorem viewP_needsOpen_le {P : Part} (hC : P.Compiled) {I : List Imp} (hI : I.length = P.base)
    {j : Nat} {fn : Lin.Fn} (hfn : P.passes.p[j]? = some fn) (M : Nat) :
    (needsOpen P.frameModel I (viewP P.out P.passes)).getD (P.base + j) 0 ≤
      (needsOpen x64Linux.frameModel I (P.viewPre M)).getD (P.base + j) 0 := by
  have F := hC.facts
  obtain ⟨h1, hq, hp, -, hqb⟩ := F.lengths
  have hne : P.passes.p ≠ [] := by intro h; simp [h] at hfn
  have hne' : P.s.lin ≠ [] := by intro h; apply hne; rw [← List.length_eq_zero_iff, hp, h]; rfl
  -- allocation, which counts frames in words
  have hA := Part.alloc_check hC hne M
  have s1 := needsOpen_view_le (I := I) (V := P.viewAt M P.passes.q) (V' := viewP P.out P.passes)
    (frameModel := x64Linux.frameModel) (frameModel' := P.frameModel) rfl rfl hI (by rw [hq, hp])
    (fun j' a b ha hb => by
      have h := all2_get F.alloc j' a b ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at h
      have hfa : (P.viewAt M P.passes.q).funs[P.base + j']? = some a := by
        simp only [Part.viewAt]; rw [view_get]
        split
        · exact absurd ‹_› (Nat.not_lt.2 (Nat.le_add_right _ _))
        · simpa using ha
      have hfb : (P.viewM M).funs[P.base + j']? = some b := by
        simp only [viewP]; rw [view_get]
        split
        · exact absurd ‹_› (Nat.not_lt.2 (Nat.le_add_right _ _))
        · simpa using hb
      exact alloc_shrinks x64Linux.frameModel hA hfa hfb (by
        exact h.1.1.1.1.2))
    (P.base + j)
  -- the entry copies
  have s2 : (needsOpen x64Linux.frameModel I (P.viewAt M P.passes.q)).getD (P.base + j) 0 ≤
      (needsOpen x64Linux.frameModel I (P.viewAt M P.passes.qb)).getD (P.base + j) 0 := by
    rw [Part.viewAt_q hC M]
    exact needsOpen_le_of_shrinks (by simp [RegAlloc.EntryCopy.insert])
      (fun i fn fn' _ hf hf' => insert_shrinks x64Linux.frameModel _ _ _ hf hf') _
  -- the branch pass, or none
  have s3 : (needsOpen x64Linux.frameModel I (P.viewAt M P.passes.qb)).getD (P.base + j) 0 ≤
      (needsOpen x64Linux.frameModel I (P.viewAt M P.passes.f1)).getD (P.base + j) 0 := by
    cases hb : branchesOn P.o with
    | true =>
      exact needsOpen_le_of_shrinks (by simp [Part.viewAt, Mod.view, hqb, h1])
        (fun i fn fn' _ hf hf' => branch_shrinks x64Linux.frameModel
          (Part.branch_check hC hb hne' M) hf hf') _
    | false =>
      have hq' := congrArg Prod.fst F.qf
      simp only [branchStep, hb] at hq'
      rw [hq']
      exact Nat.le_refl _
  -- the identity operations, or none
  have s4 : (needsOpen x64Linux.frameModel I (P.viewAt M P.passes.f1)).getD (P.base + j) 0 ≤
      (needsOpen x64Linux.frameModel I (P.viewPre M)).getD (P.base + j) 0 := by
    rw [Part.viewAt_f1 hC M, Part.viewPre_eq]
    split
    · exact needsOpen_le_of_shrinks (by simp [RegAlloc.idOps])
        (fun i fn fn' _ hf hf' => by
          simp only [RegAlloc.idOps, List.getElem?_map, hf, Option.map_some, Option.some.injEq] at hf'
          subst hf'; exact idOpsFn_shrinks x64Linux.frameModel fn) _
    · exact Nat.le_refl _
  omega

/-- Every compiled export with a slot-word source, whose module's imports declare stacks within
their Core functions' charges, declares a stack within its own Core function's charge
(`ExportStack.Statement`). The declared stack is the export's open bound after the passes, a whole
number of words (`needsOpen_words`), which is at most its bound before them (`viewP_needsOpen_le`),
which is within the Core charge (`viewPre_needsOpen_le`). -/
theorem exportStack : ExportStack.Statement := by
  intro x k src entry D M imps fn hx _ hlen hS hfn
  have hC := hx.compiled
  have hI : (imps.map (Export.imp x.part.k)).length = x.part.base := by simp [hlen]
  -- the declared stack is the open bound after the passes, a whole number of words
  have hI8 : ∀ im ∈ imps.map (Export.imp x.part.k), 8 ∣ im.stack := by
    simp only [List.mem_map]
    rintro _ ⟨e, -, rfl⟩
    exact Export.imp_stack_dvd _ e
  have hfv : (viewP x.part.out x.part.passes).funs[x.part.base + x.j]? = some fn := by
    simp only [viewP]; rw [view_get]
    split
    · exact absurd ‹_› (Nat.not_lt.2 (Nat.le_add_right _ _))
    · simpa using hfn
  obtain ⟨w, hw⟩ := needsOpen_words (Compile.x64K x.part.o) (Compile.x64C x.part.o) hI8
    (by rw [hI]; exact Nat.le_add_right _ _) hfv
  -- after the passes within before them, which is within the Core charge
  have h1 := viewP_needsOpen_le hC hI hfn M
  have h2 := viewPre_needsOpen_le (I := imps.map (Export.imp x.part.k)) M hx.split hx.mem hC hx.get
    hx.coh hx.exp hx.name hI hS
  rw [needsOpen_impsBefore] at h2
  have hw' : (needsOpen x.part.frameModel (imps.map (Export.imp x.part.k))
      (viewP x.part.out x.part.passes)).getD (x.part.base + x.j) 0 = 8 * (w + 1) := hw
  unfold ImpStack
  simp only [Export.imp, Part.exp, Part.sig]
  rw [hw']
  rw [hw'] at h1
  omega

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), every
module's imports declare stacks within the Core charges of the functions they compile, so the
stack bound of each module's source covers its calls of imports.

The proof is by induction over link order. An import resolves to an earlier module's export, whose
own imports meet the bound by the induction, so `exportStack` bounds the export's declared stack. -/
theorem SrcLink.impsStack {D : UInt64} {M : Nat} {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink D M ms extrasOf) :
    ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
      ImpsStack (extrasOf m) P.out.imports (imps.map (Export.imp P.k)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro P imps hm g im sg him hsg
  simp only [List.getElem?_map, Option.map_eq_some_iff] at him
  obtain ⟨e, he, rfl⟩ := him
  obtain ⟨l, ok⟩ := L.resolves m P imps hm g e sg he hsg
  -- the exporter's imports meet the bound, earlier in link order
  have hS := IH l.m ok.before l.site.part l.imps ok.get
  rw [← ok.extras] at hS
  refine ⟨l.src.fn, ok.named, ?_⟩
  rw [ok.exp]
  exact exportStack l.site P.k l.src sg.entry D M l.imps l.fn ok.site ok.slot (L.len l.m _ _ ok.get) hS ok.fn

end Millipede.Comp.X64
