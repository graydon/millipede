module

public import Millipede.Compile.LowerTab
public import Millipede.Compile.FoldMemo
public import Millipede.Core.CohSig

@[expose] public section

/-!
# The table lowering is `hoist` of the inline lowering

`Sim T m s` says that the table lowering step `m` does what hoisting the Flat statement `s` does,
from every state whose memo is right. A memo entry for key `k` is right for a list of functions `fs`
when hoisting the lowering of `k`'s callee against `fs` adds nothing and finds its function at the
entry's index. Hoisting only extends `fs`, and an entry stays right when `fs` grows, so every
combinator of the table lowering keeps the memo right. `lowerTA_simS` proves by induction on a term
over callee signatures that `lowerTA` simulates `lowerMA` at the same call targets when the term
satisfies `Exp.CohS` and the table `FnTable.Coh`. A call site that carries a table function has a
closed body, whose lowering reads no call target (`lowerM_closed`, `carries_lower`).
`lowerTA_sim` is its case of a closed term that satisfies `Exp.Coh`, `lowerT_sim` gives the same of `lowerT` and `lowerM`, and `hoistTab_eq` concludes that
`hoistTab T p` is `hoist (lowerProg p)`.
-/

namespace Millipede.Flat.LT

variable {fnSigs : List FSig}

open Tab

/-- The memo entry of key `k` at index `g` is right for the functions `fs`. -/
def KeyOk (T : FnTable) (k : CallKey) (g : Nat) (fs : List Tab.Fn) : Prop :=
  ∀ f, T.get? k.name = some f →
    (hoistS (k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩)) fs).2 = fs ∧
    findFn ⟨k.name, k.fr, (hoistS (k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩)) fs).1,
      k.ret, k.words, k.n + f.body.ownData⟩ fs = some g

theorem KeyOk.mono {T : FnTable} {k : CallKey} {g : Nat} {fs fs' : List Tab.Fn} (h : KeyOk T k g fs)
    (hp : fs <+: fs') : KeyOk T k g fs' := by
  intro f hf
  obtain ⟨h1, h2⟩ := h f hf
  have hq : (hoistS (k.code (lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩)) fs).2 <+: fs' := by rw [h1]; exact hp
  rw [hoistS_ext _ hp hq]
  exact ⟨rfl, findFn_prefix _ h2 hp⟩

/-- The state's index of functions is right, and so is every entry of the memo. -/
def Inv (T : FnTable) (st : LSt) : Prop :=
  st.t.Good ∧ ∀ k g, st.memo[k]? = some g → KeyOk T k g st.t.fns.toList

theorem Inv.grow {T : FnTable} {st : LSt} {t : FnTab} (h : Inv T st) (hg : t.Good)
    (hp : st.t.fns.toList <+: t.fns.toList) : Inv T { st with t := t } :=
  ⟨hg, fun k g hk => (h.2 k g hk).mono hp⟩

/-- The table lowering step `m` hoists the Flat statement `s`. -/
def Sim (T : FnTable) (m : LM) (s : Flat.Stmt) : Prop :=
  ∀ st, Inv T st → (m st).1 = (hoistS s st.t.fns.toList).1 ∧
    (m st).2.t.fns.toList = (hoistS s st.t.fns.toList).2 ∧ Inv T (m st).2

theorem emit_sim (T : FnTable) (s : Flat.Stmt) : Sim T (emitM s) s := by
  intro st h
  obtain ⟨h1, h2, h3⟩ := hoistT_spec s st.t h.1
  refine ⟨h1, h2, h.grow h3 ?_⟩
  rw [h2]; exact hoistS_prefix _ _

theorem seq_sim {T : FnTable} {a b : LM} {A B : Flat.Stmt} (ha : Sim T a A) (hb : Sim T b B) :
    Sim T (seqM a b) (.seq A B) := by
  intro st h
  obtain ⟨a1, a2, a3⟩ := ha st h
  obtain ⟨b1, b2, b3⟩ := hb _ a3
  simp only [seqM, hoistS]
  rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩

theorem ite_sim {T : FnTable} {c : Operand} {a b : LM} {A B : Flat.Stmt} (ha : Sim T a A)
    (hb : Sim T b B) : Sim T (iteM c a b) (.ite c A B) := by
  intro st h
  obtain ⟨a1, a2, a3⟩ := ha st h
  obtain ⟨b1, b2, b3⟩ := hb _ a3
  simp only [iteM, hoistS]
  rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩

theorem while_sim {T : FnTable} {c : Operand} {a b : LM} {A B : Flat.Stmt} (ha : Sim T a A)
    (hb : Sim T b B) : Sim T (whileM a c b) (.while A c B) := by
  intro st h
  obtain ⟨a1, a2, a3⟩ := ha st h
  obtain ⟨b1, b2, b3⟩ := hb _ a3
  simp only [whileM, hoistS]
  rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩

theorem sretM_sim {T : FnTable} {b : LM} {B : Flat.Stmt} (hb : Sim T b B) (q save res size : Nat) :
    Sim T (sretM q save res size b) (sretBody q save res size B) :=
  seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim hb (seq_sim (emit_sim _ _) (emit_sim _ _))))

theorem if_sim {T : FnTable} {c : Prop} [Decidable c] {a b : LM} {A B : Flat.Stmt}
    (ha : c → Sim T a A) (hb : ¬c → Sim T b B) :
    Sim T (if c then a else b) (if c then A else B) := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact ha hc
  · simp only [hc, ite_false]; exact hb hc

theorem codeM_sim {T : FnTable} {b : LM} {B : Flat.Stmt} (hb : Sim T b B) (k : CallKey) :
    Sim T (k.codeM b) (k.code B) := by
  unfold CallKey.codeM CallKey.code
  have hi : Sim T (match k.loadRet with
        | none => b
        | some (K, nw) => seqM b (emitM (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw)))
      (match k.loadRet with
        | none => B
        | some (K, nw) => .seq B (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw)) := by
    rcases k.loadRet with _ | ⟨K, nw⟩ <;> simp only
    · exact hb
    · exact seq_sim hb (emit_sim _ _)
  -- the exit stores, when there are any, follow the code without them
  refine if_sim (fun _ => ?_) (fun _ => seq_sim ?_ (emit_sim _ _)) <;>
    refine seq_sim (emit_sim _ _) ?_ <;>
    cases k.sret <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact hi | exact sretM_sim hi _ _ _ _

theorem memArm_sim {T : FnTable} (sb : Bool) (p : Ty) (K b o n' : Nat) {rest : Loc → LM}
    {restF : Loc → Flat.Stmt} (h : ∀ l, Sim T (rest l) (restF l)) :
    Sim T (memArmM sb p K b o n' rest) (memArm sb p K b o n' restF) := by
  unfold memArmM memArm
  exact if_sim (fun _ => seq_sim (emit_sim _ _) (h _)) (fun _ => seq_sim (emit_sim _ _) (h _))

theorem restArm_sim {T : FnTable} (mode : RestMode) (sb : Bool) (q : Ty) (K tag ls po n' : Nat)
    {rest : Loc → LM} {restF : Loc → Flat.Stmt} (h : ∀ l, Sim T (rest l) (restF l)) :
    Sim T (restArmM mode sb q K tag ls po n' rest) (restArm mode sb q K tag ls po n' restF) := by
  cases mode
  · exact memArm_sim _ _ _ _ _ _ h
  · exact seq_sim (emit_sim _ _) (h _)
  · exact memArm_sim _ _ _ _ _ _ h

theorem slotArm_sim {T : FnTable} (sb : Bool) (p : Ty) (K src cnt n' : Nat) {rest : Loc → LM}
    {restF : Loc → Flat.Stmt} (h : ∀ l, Sim T (rest l) (restF l)) :
    Sim T (slotArmM sb p K src cnt n' rest) (slotArm sb p K src cnt n' restF) := by
  unfold slotArmM slotArm
  exact if_sim (fun _ => seq_sim (emit_sim _ _) (h _)) (fun _ => seq_sim (emit_sim _ _) (h _))

/-- `addKeyM` adds the function of key `k` as `addFn` does after hoisting its body. -/
theorem addKey_spec {T : FnTable} {k : CallKey} {mem : Nat} {b : LM} {B : Flat.Stmt}
    (hb : Sim T b B) {st : LSt} (h : Inv T st) :
    let rb := hoistS B st.t.fns.toList
    let r := addFn ⟨k.name, k.fr, rb.1, k.ret, k.words, mem⟩ rb.2
    (addKeyM k mem b st).1 = r.1 ∧ (addKeyM k mem b st).2.t.fns.toList = r.2 ∧
      (addKeyM k mem b st).2.memo = (b st).2.memo ∧ Inv T (addKeyM k mem b st).2 := by
  obtain ⟨b1, b2, b3⟩ := hb st h
  obtain ⟨c1, c2, c3⟩ := addFnT_spec ⟨k.name, k.fr, (b st).1, k.ret, k.words, mem⟩ (b st).2.t b3.1
  refine ⟨?_, ?_, rfl, b3.grow c3 ?_⟩
  · show (addFnT _ _).1 = _; rw [c1, b1, b2]
  · show (addFnT _ _).2.fns.toList = _; rw [c2, b1, b2]
  · show _ <+: (addFnT _ _).2.fns.toList; rw [c2]; exact addFn_prefix _ _

/-- A call through the memo hoists the inline call, when the body of the callee of key `k` lowers
to `B` and has `own` bytes of own data. -/
theorem call_sim {T : FnTable} {k : CallKey} {own : Nat} {b : LM}
    {B : Flat.Stmt} (hb : Sim T b B)
    (hv : ∀ f, T.get? k.name = some f → f.body.ownData = own)
    (hB : ∀ f, T.get? k.name = some f → lowerM f.body k.tm ⟨k.locs, k.n, k.d⟩ = B)
    (args : List Operand) (hw : k.words = args.length) (dst : Nat) {S : Flat.Stmt}
    (hS : .call k.name k.fr (k.code B) k.ret args dst (k.n + own) = S) :
    Sim T (callM T k own b args dst) S := by
  subst hS
  intro st h
  obtain ⟨a1, a2, a3, a4⟩ := addKey_spec (k := k) (mem := k.n + own) (codeM_sim hb k) h
  simp only [callM, hoistS]
  rw [← hw]
  split
  · exact ⟨by rw [a1], a2, a4⟩
  · rename_i f hf
    split
    · rename_i g hg
      obtain ⟨k1, k2⟩ := h.2 k g hg f hf
      rw [hB f hf] at k1 k2
      rw [hv f hf] at k2
      rw [k1, addFn_of_findFn k2]
      exact ⟨rfl, rfl, h⟩
    · refine ⟨by rw [a1], a2, a4.1, fun k' g hk => ?_⟩
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hk
      split at hk
      · rename_i he
        cases hk; subst he
        intro f' hf'
        rw [hf] at hf'; cases hf'
        rw [hB f hf, hv f hf, a2, a1]
        have hp := addFn_prefix ⟨k.name, k.fr, (hoistS (k.code B) st.t.fns.toList).1, k.ret,
          k.words, k.n + own⟩ (hoistS (k.code B) st.t.fns.toList).2
        rw [hoistS_ext (k.code B) ((hoistS_prefix _ _).trans hp) hp]
        exact ⟨rfl, findFn_addFn _ _⟩
      · exact (a4.2 k' g (a3 ▸ hk)).mono (List.prefix_refl _)

/-- The memory lowering of a closed term does not read the call targets, since a closed term
makes no call by signature. -/
theorem lowerM_closed {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (targets : List CallTarget) :
    ∀ tm pos, lowerM e tm pos targets = lowerM e tm pos := by
  induction e <;> intro tm pos
  all_goals first
    | exact nomatch ‹FMem _ []›
    | (obtain ⟨locs, n, d⟩ := pos; simp only [lowerM, *])

/-- A call site that satisfies `Exp.CohS` has a body that satisfies it, and every table function
of its name is the one it carries, when the table satisfies `FnTable.Coh`. -/
theorem cohS_body {T : FnTable} (hT : T.Coh) {name : String} {ps : List Ty} {r : Ty}
    {body : Exp fnSigs ps r}
    (h : match T.get? name with | some f => f.Carries name body | none => body.CohS T) :
    body.CohS T ∧ ∀ f, T.get? name = some f → f.Carries name body := by
  split at h
  · rename_i f hf
    cases fnSigs with
    | cons => exact h.elim
    | nil =>
      have hf' := hf
      rw [FnDef.carries_iff] at h; subst h
      exact ⟨Exp.cohS_of_coh _ (hT _ _ hf'), fun f' hf'' => by rw [hf'] at hf''; cases hf''; exact rfl⟩
  · rename_i hf; exact ⟨h, fun f' hf' => by rw [hf] at hf'; cases hf'⟩

/-- The table function that a call site carries has the call site's own data and lowers as the
call site's body does at any call targets. -/
theorem carries_lower {f : FnDef} {name : String} {ps : List Ty} {r : Ty} {body : Exp fnSigs ps r}
    (h : f.Carries name body) (targets : List CallTarget) :
    f.body.ownData = body.ownData ∧ ∀ tm' locs' n' d',
      lowerM f.body tm' ⟨locs', n', d'⟩ = lowerMA body body.sbt tm' ⟨locs', n', d'⟩ (slotsIn locs') targets := by
  cases fnSigs with
  | cons => exact h.elim
  | nil =>
    rw [FnDef.carries_iff] at h; subst h
    exact ⟨rfl, fun tm' locs' n' d' => by rw [lowerMA_eq]; exact (lowerM_closed _ _ _ _).symm⟩

/-- The table lowering of a term over callee signatures hoists its inline lowering at the same
call targets. -/
theorem lowerTA_simS (T : FnTable) (hT : T.Coh) (targets : List CallTarget) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t),
    e.CohS T → ∀ (an : SBT) (tm : Tl) (pos : CodePos) (sρ : Nat),
      Sim T (lowerTA T e an tm pos sρ targets) (lowerMA e an tm pos sρ targets) := by
  intro varTypes t e
  induction e with
  | atom | call | callRef | prim | ok | err | ext | mk | read | guard =>
    intro _ an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA]; exact emit_sim _ _
  | let_ e₁ e₂ ih₁ ih₂ =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact if_sim (fun _ => seq_sim (emit_sim _ _) (seq_sim (if_sim (fun _ => ih₁ h.1 _ _ _ _)
        (fun _ => seq_sim (ih₁ h.1 _ _ _ _) (emit_sim _ _))) (ih₂ h.2 _ _ _ _)))
      (fun _ => seq_sim (emit_sim _ _) (seq_sim (ih₁ h.1 _ _ _ _) (ih₂ h.2 _ _ _ _)))
  | ite c e₁ e₂ ih₁ ih₂ =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ite_sim (ih₁ h.1 _ _ _ _) (ih₂ h.2 _ _ _ _)))
  | callB name body args ih =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    obtain ⟨hc, hf'⟩ := cohS_body hT h
    have hB : ∀ tm' locs' n' d', ∀ f, T.get? name = some f →
        lowerM f.body tm' ⟨locs', n', d'⟩ = lowerMA body body.sbt tm' ⟨locs', n', d'⟩ (slotsIn locs') targets := by
      intro tm' locs' n' d' f hf
      exact (carries_lower (hf' f hf) targets).2 _ _ _ _
    refine seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (if_sim (fun _ => seq_sim ?_ (emit_sim _ _))
        (fun _ => seq_sim (emit_sim _ _) (seq_sim ?_ (emit_sim _ _)))))
    · exact call_sim (ih hc _ _ _ _) (fun f hf => (carries_lower (hf' f hf) targets).1) (hB _ _ _ _) _ (by rfl) _ (by simp [CallKey.code] <;> cases tm <;> rfl)
    · exact call_sim (ih hc _ _ _ _) (fun f hf => (carries_lower (hf' f hf) targets).1) (hB _ _ _ _) _ (by rfl) _ (by simp [CallKey.code] <;> cases tm <;> rfl)
  | match_ s eE eO ihE ihO =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    split <;> rename_i hk <;> simp only [hk]
    · exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ite_sim
        (slotArm_sim _ _ _ _ _ _ fun _ => ihO h.2 _ _ _ _) (slotArm_sim _ _ _ _ _ _ fun _ => ihE h.1 _ _ _ _)))
    · exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ite_sim
        (memArm_sim _ _ _ _ _ _ fun _ => ihO h.2 _ _ _ _) (memArm_sim _ _ _ _ _ _ fun _ => ihE h.1 _ _ _ _))))
  | extMut sig args k ih =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (if_sim
      (fun _ => seq_sim (emit_sim _ _) (ih h _ _ _ _))
      (fun _ => seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ih h _ _ _ _)))))
  | assign p a k ih =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    split <;> rename_i hk <;> simp only [hk]
    · exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ih h _ _ _ _))
    · split <;> rename_i hk <;> simp only [hk]
      all_goals exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ih h _ _ _ _))
  | case s sp eP eQ ihP ihQ =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    split <;> rename_i hk <;> simp only [hk]
    · exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ite_sim
        (slotArm_sim _ _ _ _ _ _ fun _ => ihP h.1 _ _ _ _) (slotArm_sim _ _ _ _ _ _ fun _ => ihQ h.2 _ _ _ _))))
    · exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
        (seq_sim (emit_sim _ _) (ite_sim (memArm_sim _ _ _ _ _ _ fun _ => ihP h.1 _ _ _ _)
          (restArm_sim _ _ _ _ _ _ _ _ fun _ => ihQ h.2 _ _ _ _)))))
  | put p i a k ih =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (ih h _ _ _ _)))))
  | take p i k ih =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (memArm_sim _ _ _ _ _ _ fun _ => ih h _ _ _ _)))
  | borrowShr p body k ihb ihk =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (seq_sim (ihb h.1 _ _ _ _) (ihk h.2 _ _ _ _)))
  | borrowMut p body k ihb ihk =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (seq_sim (ihb h.1 _ _ _ _) (ihk h.2 _ _ _ _)))
  | borrowMut2 p body k ihb ihk =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (seq_sim (ihb h.1 _ _ _ _) (ihk h.2 _ _ _ _))))
  | callRefB name req body args k ihb ihk =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    obtain ⟨hc, hf'⟩ := cohS_body hT h.1
    have hB : ∀ tm' locs' n' d', ∀ f, T.get? name = some f →
        lowerM f.body tm' ⟨locs', n', d'⟩ = lowerMA body body.sbt tm' ⟨locs', n', d'⟩ (slotsIn locs') targets := by
      intro tm' locs' n' d' f hf
      exact (carries_lower (hf' f hf) targets).2 _ _ _ _
    refine seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _)
      (if_sim (fun _ => seq_sim (emit_sim _ _) (seq_sim ?_ (ihk h.2 _ _ _ _)))
        (fun _ => if_sim (fun _ => seq_sim ?_ (seq_sim (emit_sim _ _) (ihk h.2 _ _ _ _)))
          (fun _ => seq_sim ?_ (ihk h.2 _ _ _ _)))))
    · exact call_sim (ihb hc _ _ _ _) (fun f hf => (carries_lower (hf' f hf) targets).1) (hB _ _ _ _) _ (by rfl) _ (by simp [CallKey.code] <;> cases tm <;> rfl)
    · exact call_sim (ihb hc _ _ _ _) (fun f hf => (carries_lower (hf' f hf) targets).1) (hB _ _ _ _) _ (by rfl) _ (by simp [CallKey.code] <;> cases tm <;> rfl)
    · exact call_sim (ihb hc _ _ _ _) (fun f hf => (carries_lower (hf' f hf) targets).1) (hB _ _ _ _) _ (by rfl) _ (by simp [CallKey.code] <;> cases tm <;> rfl)
  | loop N cs init c body k ihc ihb ihk =>
    intro h an tm ⟨locs, n, d⟩ sρ; simp only [lowerTA, lowerMA]
    exact seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim (emit_sim _ _) (seq_sim
      (while_sim (seq_sim (emit_sim _ _) (ite_sim (seq_sim (emit_sim _ _) (seq_sim (ihc h.1 _ _ _ _)
        (seq_sim (emit_sim _ _) (emit_sim _ _)))) (emit_sim _ _)))
        (seq_sim (emit_sim _ _) (seq_sim (ihb h.2.1 _ _ _ _) (emit_sim _ _))))
      (ihk h.2.2 _ _ _ _))))

/-- The table lowering of a closed term hoists its inline lowering. -/
theorem lowerTA_sim (T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (h : e.Coh T) (an : SBT) (tm : Tl) (pos : CodePos) (sρ : Nat) :
    Sim T (lowerTA T e an tm pos sρ) (lowerMA e an tm pos sρ) :=
  lowerTA_simS T hT [] e (e.cohS_of_coh h) an tm pos sρ

/-- The table lowering of a term, with the answers of `slotBind` computed for it, hoists its inline
lowering. -/
theorem lowerT_sim (T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (h : e.Coh T)
    (tm : Tl) (pos : CodePos) : Sim T (lowerT T e tm pos) (lowerM e tm pos) := by
  obtain ⟨locs, n, d⟩ := pos
  rw [← lowerMA_eq]; exact lowerTA_sim T hT e h _ _ _ _

end LT

open Tab _root_.Millipede.Flat.LT

/-- The table lowering of a program whose terms and table satisfy `Exp.Coh` and `FnTable.Coh` is
`hoist` of its inline lowering, names included. -/
theorem hoistTab_eq (T : FnTable) (p : Program) (h : p.Coh T) :
    hoistTab T p = hoist (lowerProg p) := by
  obtain ⟨hT, hi, hs⟩ := h
  have hstep : Sim T (stepCodeT T p) (stepCode p) := by
    unfold stepCodeT stepCode
    exact if_sim (fun _ => lowerT_sim T hT _ hs _ _)
      (fun _ => seq_sim (lowerT_sim T hT _ hs _ _) (emit_sim _ _))
  have hm : Sim T (mainT T p) (lowerProg p).main :=
    seq_sim (emit_sim _ _) (seq_sim (lowerT_sim T hT _ hi _ _) (while_sim (emit_sim _ _) hstep))
  have h0 : Inv T ⟨⟨#[], ∅⟩, ∅⟩ :=
    ⟨fun fn => by simp [findFn], fun k g hk => by simp at hk⟩
  obtain ⟨m1, m2, -⟩ := hm _ h0
  simp only [hoistTab, hoist]
  rw [m1, m2]; rfl

end Millipede.Flat
