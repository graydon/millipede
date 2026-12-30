module

public import Millipede.Compile.LabelSoundState
public import Millipede.Compile.BorrowSoundCall

/-!
# One run of a term the label check accepts

A run of a term that Core's label check accepts keeps what `Holds` says of its store and gives
back values without references. Under a secret program counter it also changes no public cell,
no cell holding a reference or slice, and no event, and it leaves its block early only where the
check's outcome says that it may. `runMode` proves this by structural induction over the term, with
one lemma per constructor.

Each constructor's lemma reads what the check gave the term's parts from an inversion lemma such
as `checkMode_letIn`. `Holds.set` and `Holds.writeBack` cover the writes of assignments and calls,
`refBound_run` covers the reference or slice a `let` binds, and `call_run` covers calls, whose
callees meet `EnvLabelled`. `checkMode_bounded` proves that the check gives a value at least the
program counter's label, which `assign_run` uses, and `exit_result` proves that the check allows an
early exit under a secret program counter only when the function's result is secret.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (bind_eq_ok refFree pointsBelow allPointBelow allPointBelow_iff
  get_refFree held_set_sublist held_of_refFree pointsBelow_of_held mapM_getElem? passArgs_getElem?
  callExtern_refFree)

/-! ## What the check gives

Each lemma below reads, from a check of a term that succeeded, the checks of its parts and the
outcome built from them. -/

/-- Unwrapping `unbind` on an `.ok` result recovers the underlying `.ok` result. -/
private theorem unbind_ok {α : Type} {r : Result α} {a : α} (h : unbind r = .ok a) : r = .ok a := by
  unfold unbind at h
  split at h <;> simp_all [refuse]

/-- `checkMode` checks an expression in plain mode or fixed-length-tracking mode. -/
@[expose]
public def checkMode (scope : Scope) (cells : List Cell) :
    Option (List Bool) → Bool → Exp → Result Out
  | none, pc, e => check scope cells pc e
  | some lens, pc, e => checkLens scope cells lens pc e

/-- `checkArmsMode` checks an arm list in plain mode or fixed-length-tracking mode. -/
@[expose]
public def checkArmsMode (scope : Scope) (cells : List Cell) :
    Option (List Bool) → Bool → ExpList → Result Out
  | none, pc, arms => checkArms scope cells pc arms
  | some lens, pc, arms => checkArmsLens scope cells lens pc arms

/-- `pushMode` adds one fixed-length flag onto the checking mode when tracking is active. -/
@[expose]
public def pushMode : Option (List Bool) → Bool → Option (List Bool)
  | none, _ => none
  | some lens, b => some (b :: lens)

/-- `refBoundMode` computes the fixed-length flag for a reference-binding expression in the active
mode. -/
@[expose]
public def refBoundMode (cells : List Cell) : Option (List Bool) → Exp → Bool
  | none, _ => false
  | some lens, bound => refBoundFixedLen cells lens bound

/-- The checking environment for `checkMode` and `checkArmsMode`. This is data. -/
public structure CheckEnv where
  /-- the function scope of labels and result tree -/
  scope : Scope
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the optional fixed-length flags, innermost first -/
  mode : Option (List Bool)
  /-- the current program counter secrecy flag -/
  pc : Bool

/-- `CheckEnv.check` evaluates `checkMode` in checking environment `ce`. -/
public abbrev CheckEnv.check (ce : CheckEnv) (e : Exp) : Result Out :=
  checkMode ce.scope ce.cells ce.mode ce.pc e

/-- `CheckEnv.checkArms` evaluates `checkArmsMode` in checking environment `ce`. -/
public abbrev CheckEnv.checkArms (ce : CheckEnv) (arms : ExpList) : Result Out :=
  checkArmsMode ce.scope ce.cells ce.mode ce.pc arms

/-- `CheckEnv.raise` raises the program counter in `ce` by `flag`. -/
public abbrev CheckEnv.raise (ce : CheckEnv) (flag : Bool) : CheckEnv :=
  { ce with pc := ce.pc || flag }

/-- `CheckEnv.push` adds one cell and fixed-length flag onto `ce`. -/
public abbrev CheckEnv.push (ce : CheckEnv) (c : Cell) (b : Bool) : CheckEnv :=
  { ce with
    cells := c :: ce.cells, mode := pushMode ce.mode b }

/-- `CheckEnv.enter` builds the nested checking environment at program counter `innerPc` with a
fresh value cell. -/
public abbrev CheckEnv.enter (ce : CheckEnv) (innerPc : Bool) : CheckEnv :=
  ⟨ce.scope, ⟨.leaf innerPc, false⟩ :: ce.cells, pushMode ce.mode false, innerPc⟩

/-- Sub-outcomes unpacked from a checked sequence `.seq first second`. This is data. -/
public structure SeqChecked where
  /-- the outcome of checking `first` -/
  firstOut : Out
  /-- the outcome of checking `second` -/
  secondOut : Out

/-- Evidence linking `SeqChecked` to `ce.check (.seq first second) = .ok out`. This is proof-only
evidence. -/
public structure SeqCheckedOk (ce : CheckEnv) (first second : Exp) (out : Out) (res : SeqChecked) :
    Prop where
  /-- `first` checks to `res.firstOut` -/
  firstOk : ce.check first = .ok res.firstOut
  /-- `second` checks to `res.secondOut` under the raised program counter -/
  secondOk : (ce.raise res.firstOut.exit).check second = .ok res.secondOut
  /-- the whole sequence outcome equals the combined outcome -/
  outEq : out = .at ce.pc res.secondOut.tree (res.firstOut.exit || res.secondOut.exit)

/-- Inversion lemma for `checkMode` on `.seq`. -/
public theorem checkMode_seq {ce : CheckEnv} {first second : Exp} {out : Out}
    (h : ce.check (.seq first second) = .ok out) :
    ∃ res : SeqChecked, SeqCheckedOk ce first second out res := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    exact
      ⟨⟨a, b⟩,
        ⟨by simp [CheckEnv.check, hmode, checkMode, ha], by
          simp [CheckEnv.check, hmode, checkMode, hb], (Except.ok.inj h).symm⟩⟩
  · obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    exact
      ⟨⟨a, b⟩,
        ⟨by simp [CheckEnv.check, hmode, checkMode, ha], by
          simp [CheckEnv.check, hmode, checkMode, hb], (Except.ok.inj h).symm⟩⟩

/-- Unpacking `retryBody` for a `let` body yields a raised label tree accepting the body. -/
private theorem checkMode_letIn_retry {ce : CheckEnv} {body : Exp} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody
            (fun t =>
              (ce.push ⟨t, false⟩ false).scope |> fun _ =>
                checkMode ce.scope (⟨t, false⟩ :: ce.cells) ce.mode ce.pc body)
            n t =
          .ok o →
        ∃ t',
          (∀ v₁ v₂, Noninterference.ValAgree t v₁ v₂ → Noninterference.ValAgree t' v₁ v₂) ∧
            checkMode ce.scope (⟨t', false⟩ :: ce.cells) ce.mode ce.pc body = .ok o
  | 0, t, o, h => by
    simp only [retryBody] at h
    exact ⟨t, fun _ _ h => h, unbind_ok h⟩
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    rcases hbody : checkMode ce.scope (⟨t, false⟩ :: ce.cells) ce.mode ce.pc body with err |
        out' <;>
      simp only [hbody] at h
    · cases err with
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only at h
          split at h
          · cases h
          · obtain ⟨t', hmono, hres⟩ := checkMode_letIn_retry h
            exact
              ⟨t', fun v₁ v₂ hv => hmono v₁ v₂ (ValAgree.mono (LabelTree.le_raiseAt t sel need) hv),
                hres⟩
        | succ _ => simp [unbind] at h
      | refuse _ => simp [unbind] at h
    · cases h
      exact ⟨t, fun _ _ h => h, hbody⟩

/-- Unpacked reference-binding branch of a checked `.letIn`. This is data. -/
public structure LetInRefInfo where
  /-- the cell label assigned to the bound reference or slice -/
  cell : Cell
  /-- the optional direct source path recorded for retry propagation -/
  direct : Option (Nat × List Nat)

/-- Evidence for the reference-binding branch of a checked `.letIn`. This is proof-only
evidence. -/
public structure LetInRefOk (ce : CheckEnv) (bound body : Exp) (out : Out) (info : LetInRefInfo) :
    Prop where
  /-- `refBound` recognises `bound` with `info` -/
  refOk : refBound ce.cells bound = some (.ok (info.cell, info.direct))
  /-- `body` checks to `out` with `info.cell` pushed -/
  bodyOk : (ce.push info.cell (refBoundMode ce.cells ce.mode bound)).check body = .ok out

/-- Unpacked value-binding branch of a checked `.letIn`. This is data. -/
public structure LetInValInfo where
  /-- the outcome of checking `bound` -/
  boundOut : Out
  /-- the possibly raised label tree for the local cell -/
  cellTree : LabelTree
  /-- the outcome of checking `body` -/
  bodyOut : Out

/-- Evidence for the value-binding branch of a checked `.letIn`. This is proof-only evidence. -/
public structure LetInValOk (ce : CheckEnv) (ty : Ty) (bound body : Exp) (out : Out)
    (info : LetInValInfo) : Prop where
  /-- `bound` is not a reference-binding form -/
  notRef : refBound ce.cells bound = none
  /-- `bound` checks to `info.boundOut` -/
  boundOk : ce.check bound = .ok info.boundOut
  /-- agreement at `info.boundOut.tree` implies agreement at `info.cellTree` -/
  raised :
    ∀ v₁ v₂,
      Noninterference.ValAgree info.boundOut.tree v₁ v₂ →
        Noninterference.ValAgree info.cellTree v₁ v₂
  /-- `body` checks to `info.bodyOut` with `info.cellTree` pushed -/
  bodyOk :
    ((ce.raise info.boundOut.exit).push ⟨info.cellTree, false⟩ ty.isArr).check body =
      .ok info.bodyOut
  /-- the whole `letIn` outcome combines `info.boundOut` and `info.bodyOut` -/
  outEq : out = .at ce.pc info.bodyOut.tree (info.boundOut.exit || info.bodyOut.exit)

/-- Inversion lemma for `checkMode` on `.letIn`. -/
public theorem checkMode_letIn {ce : CheckEnv} {ty : Ty} {bound body : Exp} {out : Out}
    (h : ce.check (.letIn ty bound body) = .ok out) :
    (∃ info : LetInRefInfo, LetInRefOk ce bound body out info) ∨
      (∃ info : LetInValInfo, LetInValOk ce ty bound body out info) := by
  cases hmode : ce.mode with
  | none =>
    simp only [CheckEnv.check, hmode, checkMode, check] at h
    split at h
    · rename_i label hl
      obtain ⟨cd, hlabel, h⟩ := bind_eq_ok h
      refine .inl ⟨⟨cd.1, cd.2⟩, ⟨by rw [hl, hlabel], ?_⟩⟩
      simp only [CheckEnv.check, hmode, pushMode, checkMode]
      split at h <;>
        first
        | cases h
        | exact unbind_ok h
    · rename_i hl
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨t, hmono, hbody⟩ :=
        checkMode_letIn_retry (ce := ⟨ce.scope, ce.cells, none, ce.pc || b.exit⟩) ho
      exact
        .inr
          ⟨⟨b, t, o⟩,
            ⟨hl, by simp [CheckEnv.check, hmode, checkMode, hb], hmono, by
              simpa [CheckEnv.check, CheckEnv.raise, CheckEnv.push, hmode, pushMode,
                checkMode] using hbody,
              (Except.ok.inj h).symm⟩⟩
  | some lens =>
    simp only [CheckEnv.check, hmode, checkMode, checkLens] at h
    split at h
    · rename_i label hl
      obtain ⟨cd, hlabel, h⟩ := bind_eq_ok h
      refine .inl ⟨⟨cd.1, cd.2⟩, ⟨by rw [hl, hlabel], ?_⟩⟩
      simp only [CheckEnv.check, hmode, pushMode, refBoundMode, checkMode]
      split at h <;>
        first
        | cases h
        | exact unbind_ok h
    · rename_i hl
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨t, hmono, hbody⟩ :=
        checkMode_letIn_retry (ce := ⟨ce.scope, ce.cells, some (ty.isArr :: lens), ce.pc || b.exit⟩)
          ho
      exact
        .inr
          ⟨⟨b, t, o⟩,
            ⟨hl, by simp [CheckEnv.check, hmode, checkMode, hb], hmono, by
              simpa [CheckEnv.check, CheckEnv.raise, CheckEnv.push, hmode, pushMode,
                checkMode] using hbody,
              (Except.ok.inj h).symm⟩⟩

/-- Unpacked components of a checked assignment `.assign p rhs`. This is data. -/
public structure AssignChecked where
  /-- the outcome of checking `rhs` -/
  rhsOut : Out
  /-- the label of the target place `p` -/
  place : PlaceLabel

/-- Evidence linking `AssignChecked` to `ce.check (.assign p rhs) = .ok out`. This is proof-only
evidence. -/
public structure AssignCheckedOk (ce : CheckEnv) (p : Place) (rhs : Exp) (out : Out)
    (res : AssignChecked) : Prop where
  /-- `rhs` checks to `res.rhsOut` -/
  rhsOk : ce.check rhs = .ok res.rhsOut
  /-- `placeLabel` accepts `p` with `res.place` -/
  placeOk : placeLabel ce.cells p = .ok res.place
  /-- the raised right-hand-side label flows into `res.place.tree` -/
  flows : LabelTree.le (res.rhsOut.tree.raise res.place.index) res.place.tree = true
  /-- the assignment outcome has public unit tree and `rhs`'s exit flag -/
  outEq : out = .at ce.pc (.leaf false) res.rhsOut.exit

/-- Inversion lemma for `checkMode` on `.assign`. -/
public theorem checkMode_assign {ce : CheckEnv} {p : Place} {rhs : Exp} {out : Out}
    (h : ce.check (.assign p rhs) = .ok out) :
    ∃ res : AssignChecked, AssignCheckedOk ce p rhs out res := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨l, hl, h⟩ := bind_eq_ok h
    split at h
    · split at h <;> cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨⟨r, l⟩, ⟨by simp [CheckEnv.check, hmode, checkMode, hr], hl, by simp_all, h.symm⟩⟩
  · obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨l, hl, h⟩ := bind_eq_ok h
    split at h
    · split at h <;> cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨⟨r, l⟩, ⟨by simp [CheckEnv.check, hmode, checkMode, hr], hl, by simp_all, h.symm⟩⟩

/-- Unpacked components of a checked conditional `.ite c t e`. This is data. -/
public structure IteChecked where
  /-- the label tree of the condition atom -/
  condTree : LabelTree
  /-- the outcome of checking the `then` branch -/
  thenOut : Out
  /-- the outcome of checking the `else` branch -/
  elseOut : Out

/-- Evidence linking `IteChecked` to `ce.check (.ite c t e) = .ok out`. This is proof-only
evidence. -/
public structure IteCheckedOk (ce : CheckEnv) (c : Atom) (t e : Exp) (out : Out)
    (res : IteChecked) : Prop where
  /-- `atomLabel` accepts `c` with `res.condTree` -/
  condOk : atomLabel ce.cells c = .ok res.condTree
  /-- the `then` branch checks under the raised program counter -/
  thenOk : (ce.raise res.condTree.isSecret).check t = .ok res.thenOut
  /-- the `else` branch checks under the raised program counter -/
  elseOk : (ce.raise res.condTree.isSecret).check e = .ok res.elseOut
  /-- the whole conditional outcome joins both branches raised by `res.condTree.isSecret` -/
  outEq :
    out =
      .at ce.pc ((res.thenOut.tree.join res.elseOut.tree).raise res.condTree.isSecret)
        (res.thenOut.exit || res.elseOut.exit)

/-- Inversion lemma for `checkMode` on `.ite`. -/
public theorem checkMode_ite {ce : CheckEnv} {c : Atom} {t e : Exp} {out : Out}
    (h : ce.check (.ite c t e) = .ok out) : ∃ res : IteChecked, IteCheckedOk ce c t e out res := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨lct, hc, h⟩ := bind_eq_ok h
    obtain ⟨ot, ht, h⟩ := bind_eq_ok h
    obtain ⟨oe, he, h⟩ := bind_eq_ok h
    exact
      ⟨⟨lct, ot, oe⟩,
        ⟨hc, by simp [CheckEnv.check, hmode, checkMode, ht], by
          simp [CheckEnv.check, hmode, checkMode, he], (Except.ok.inj h).symm⟩⟩
  · obtain ⟨lct, hc, h⟩ := bind_eq_ok h
    obtain ⟨ot, ht, h⟩ := bind_eq_ok h
    obtain ⟨oe, he, h⟩ := bind_eq_ok h
    exact
      ⟨⟨lct, ot, oe⟩,
        ⟨hc, by simp [CheckEnv.check, hmode, checkMode, ht], by
          simp [CheckEnv.check, hmode, checkMode, he], (Except.ok.inj h).symm⟩⟩

/-- Unpacked components of a checked enum match `.matchEnum p arms`. This is data. -/
public structure MatchChecked where
  /-- the label of the scrutinee place `p` -/
  scrut : PlaceLabel
  /-- the combined outcome of checking `arms` -/
  armsOut : Out

/-- Evidence linking `MatchChecked` to `ce.check (.matchEnum p arms) = .ok out`. This is proof-only
evidence. -/
public structure MatchCheckedOk (ce : CheckEnv) (p : Place) (arms : ExpList) (out : Out)
    (res : MatchChecked) : Prop where
  /-- `placeLabel` accepts `p` with `res.scrut` -/
  scrutOk : placeLabel ce.cells p = .ok res.scrut
  /-- `arms` checks with the payload cell pushed under the raised program counter -/
  armsOk :
    let innerPc := ce.pc || res.scrut.tree.isSecret || res.scrut.index
    (ce.enter innerPc).checkArms arms = .ok res.armsOut
  /-- the match outcome raises `res.armsOut.tree` by the inner program counter -/
  outEq :
    let innerPc := ce.pc || res.scrut.tree.isSecret || res.scrut.index
    out = .at ce.pc (res.armsOut.tree.raise innerPc) res.armsOut.exit

/-- Inversion lemma for `checkMode` on `.matchEnum`. -/
public theorem checkMode_matchEnum {ce : CheckEnv} {p : Place} {arms : ExpList} {out : Out}
    (h : ce.check (.matchEnum p arms) = .ok out) :
    ∃ res : MatchChecked, MatchCheckedOk ce p arms out res := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨l, hl, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    exact
      ⟨⟨l, o⟩,
        ⟨hl, by
          simpa [CheckEnv.checkArms, CheckEnv.enter, hmode, pushMode, checkArmsMode] using
            unbind_ok ho,
          (Except.ok.inj h).symm⟩⟩
  · obtain ⟨l, hl, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    exact
      ⟨⟨l, o⟩,
        ⟨hl, by
          simpa [CheckEnv.checkArms, CheckEnv.enter, hmode, pushMode, checkArmsMode] using
            unbind_ok ho,
          (Except.ok.inj h).symm⟩⟩

/-- Unpacked components of a checked `switch`. This is data. -/
public structure SwitchChecked where
  /-- the label tree of the scrutinee atom -/
  scrutTree : LabelTree
  /-- the combined outcome of the case arms -/
  armsOut : Out
  /-- the outcome of the default branch -/
  dfltOut : Out

/-- Evidence linking `SwitchChecked` to `ce.check (.switch hd.scrut hd.cases arms dflt) = .ok out`.
This is proof-only evidence. -/
public structure SwitchCheckedOk (ce : CheckEnv) (hd : TypeSound.SwitchHead) (arms : ExpList)
    (dflt : Exp) (out : Out) (res : SwitchChecked) : Prop where
  /-- `atomLabel` accepts `hd.scrut` with `res.scrutTree` -/
  scrutOk : atomLabel ce.cells hd.scrut = .ok res.scrutTree
  /-- `arms` checks under the raised program counter -/
  armsOk : (ce.raise res.scrutTree.isSecret).checkArms arms = .ok res.armsOut
  /-- `dflt` checks under the raised program counter -/
  dfltOk : (ce.raise res.scrutTree.isSecret).check dflt = .ok res.dfltOut
  /-- the switch outcome joins `arms` and `dflt` raised by `res.scrutTree.isSecret` -/
  outEq :
    out =
      .at ce.pc ((res.armsOut.tree.join res.dfltOut.tree).raise res.scrutTree.isSecret)
        (res.armsOut.exit || res.dfltOut.exit)

/-- Inversion lemma for `checkMode` on `.switch`. -/
public theorem checkMode_switch {ce : CheckEnv} {hd : TypeSound.SwitchHead} {arms : ExpList}
    {dflt : Exp} {out : Out} (h : ce.check (.switch hd.scrut hd.cases arms dflt) = .ok out) :
    ∃ res : SwitchChecked, SwitchCheckedOk ce hd arms dflt out res := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨lat, ha, h⟩ := bind_eq_ok h
    obtain ⟨oa, hoa, h⟩ := bind_eq_ok h
    obtain ⟨od, hod, h⟩ := bind_eq_ok h
    exact
      ⟨⟨lat, oa, od⟩,
        ⟨ha, by simp [CheckEnv.checkArms, hmode, checkArmsMode, hoa], by
          simp [CheckEnv.check, hmode, checkMode, hod], (Except.ok.inj h).symm⟩⟩
  · obtain ⟨lat, ha, h⟩ := bind_eq_ok h
    obtain ⟨oa, hoa, h⟩ := bind_eq_ok h
    obtain ⟨od, hod, h⟩ := bind_eq_ok h
    exact
      ⟨⟨lat, oa, od⟩,
        ⟨ha, by simp [CheckEnv.checkArms, hmode, checkArmsMode, hoa], by
          simp [CheckEnv.check, hmode, checkMode, hod], (Except.ok.inj h).symm⟩⟩

/-- Header parameters of a `loop` expression. This is data. -/
public structure LoopHead where
  /-- the counter scalar type -/
  ty : Scalar
  /-- the lower-bound atom -/
  lo : Atom
  /-- the upper-bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat

/-- Unpacked components of a checked `loop`. This is data. -/
public structure LoopChecked where
  /-- the label tree of the lower bound -/
  loTree : LabelTree
  /-- the label tree of the upper bound -/
  hiTree : LabelTree
  /-- the outcome of the first body check -/
  bodyOut : Out

/-- Exit-branch evidence for a checked `.loop` expression. This is proof-only evidence. -/
public inductive LoopExitBranch (ce : CheckEnv) (body : Exp) (out : Out) (res : LoopChecked) :
    Prop where
  /-- the loop returns `res.bodyOut.exit` and never exits under a public inner counter -/
  |
  quiet (outEq : out = .at ce.pc (.leaf false) res.bodyOut.exit)
    (noExit :
      (ce.pc || res.loTree.isSecret || res.hiTree.isSecret) = false → res.bodyOut.exit = false)
  /-- the inner counter is public and the body was re-checked under a secret counter -/
  |
  recheck (o' : Out) (innerFalse : (ce.pc || res.loTree.isSecret || res.hiTree.isSecret) = false)
    (rechecked : (ce.enter true).check body = .ok o')
    (outEq : out = .at ce.pc (.leaf false) o'.exit)

/-- Evidence linking `LoopChecked` to a checked `loop`. This is proof-only evidence. -/
public structure LoopCheckedOk (ce : CheckEnv) (hd : LoopHead) (body : Exp) (out : Out)
    (res : LoopChecked) : Prop where
  /-- `atomLabel` accepts `hd.lo` with `res.loTree` -/
  loOk : atomLabel ce.cells hd.lo = .ok res.loTree
  /-- `atomLabel` accepts `hd.hi` with `res.hiTree` -/
  hiOk : atomLabel ce.cells hd.hi = .ok res.hiTree
  /-- `body` checks under the inner program counter with the counter cell pushed -/
  bodyOk :
    let innerPc := ce.pc || res.loTree.isSecret || res.hiTree.isSecret
    (ce.enter innerPc).check body = .ok res.bodyOut
  /-- either the body never exits early under a public inner counter or it was re-checked under
  a secret counter -/
  exitBranch : LoopExitBranch ce body out res

/-- Inversion lemma for `checkMode` on `.loop`. -/
public theorem checkMode_loop {ce : CheckEnv} {hd : LoopHead} {body : Exp} {out : Out}
    (h : ce.check (.loop hd.ty hd.lo hd.hi hd.limit body) = .ok out) :
    ∃ res : LoopChecked, LoopCheckedOk ce hd body out res := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨llo, hll, h⟩ := bind_eq_ok h
    obtain ⟨lhi, hlh, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨o', ho', h⟩ := bind_eq_ok h
      exact
        ⟨⟨llo, lhi, o⟩,
          ⟨hll, hlh, by
            simpa [CheckEnv.check, CheckEnv.enter, hmode, pushMode, checkMode] using unbind_ok ho,
            .recheck o' (by simp_all)
              (by
                simpa [CheckEnv.check, CheckEnv.enter, hmode, pushMode, checkMode] using
                  unbind_ok ho')
              (Except.ok.inj h).symm⟩⟩
    · exact
        ⟨⟨llo, lhi, o⟩,
          ⟨hll, hlh, by
            simpa [CheckEnv.check, CheckEnv.enter, hmode, pushMode, checkMode] using unbind_ok ho,
            .quiet (Except.ok.inj h).symm fun hin => by cases hx : o.exit <;> simp_all⟩⟩
  · obtain ⟨llo, hll, h⟩ := bind_eq_ok h
    obtain ⟨lhi, hlh, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨o', ho', h⟩ := bind_eq_ok h
      exact
        ⟨⟨llo, lhi, o⟩,
          ⟨hll, hlh, by
            simpa [CheckEnv.check, CheckEnv.enter, hmode, pushMode, checkMode] using unbind_ok ho,
            .recheck o' (by simp_all)
              (by
                simpa [CheckEnv.check, CheckEnv.enter, hmode, pushMode, checkMode] using
                  unbind_ok ho')
              (Except.ok.inj h).symm⟩⟩
    · exact
        ⟨⟨llo, lhi, o⟩,
          ⟨hll, hlh, by
            simpa [CheckEnv.check, CheckEnv.enter, hmode, pushMode, checkMode] using unbind_ok ho,
            .quiet (Except.ok.inj h).symm fun hin => by cases hx : o.exit <;> simp_all⟩⟩

/-- Header components of a `.call` expression. This is data. -/
public structure CallHead where
  /-- the callee being invoked -/
  callee : Callee
  /-- the call site's Core signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom

/-- Inversion lemma for `checkMode` on `.call`. -/
public theorem checkMode_call {ce : CheckEnv} {hd : CallHead} {out : Out}
    (h : ce.check (.call hd.callee hd.sig hd.args) = .ok out) :
    ∃ value,
      callLabel ce.scope.labels ce.cells ce.pc hd.callee hd.sig hd.args = .ok value ∧
        out = .at ce.pc value false := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨value, hv, h⟩ := bind_eq_ok h
    exact ⟨value, hv, (Except.ok.inj h).symm⟩
  · obtain ⟨value, hv, h⟩ := bind_eq_ok h
    exact ⟨value, hv, (Except.ok.inj h).symm⟩

/-- Evidence unpacked from a checked `.ret a`. This is proof-only evidence. -/
public structure RetCheckedOk (ce : CheckEnv) (a : Atom) (out : Out) (la : LabelTree) : Prop where
  /-- `atomLabel` accepts `a` with `la` -/
  atomOk : atomLabel ce.cells a = .ok la
  /-- the raised atom label flows into `ce.scope.result` -/
  flows : LabelTree.le (la.raise ce.pc) ce.scope.result = true
  /-- the return outcome sets `exit` to `ce.pc` -/
  outEq : out = .at ce.pc (.leaf false) ce.pc

/-- Inversion lemma for `checkMode` on `.ret`. -/
public theorem checkMode_ret {ce : CheckEnv} {a : Atom} {out : Out}
    (h : ce.check (.ret a) = .ok out) : ∃ la, RetCheckedOk ce a out la := by
  cases hmode : ce.mode <;> simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h
  · obtain ⟨la, ha, h⟩ := bind_eq_ok h
    split at h
    · cases h
    · exact ⟨la, ⟨ha, by simp_all, (Except.ok.inj h).symm⟩⟩
  · obtain ⟨la, ha, h⟩ := bind_eq_ok h
    split at h
    · cases h
    · exact ⟨la, ⟨ha, by simp_all, (Except.ok.inj h).symm⟩⟩

/-- Inversion lemma for `checkMode` on `.brk` and `.cont`. -/
public theorem checkMode_exit {ce : CheckEnv} {e : Exp} {out : Out} (leaves : e = .brk ∨ e = .cont)
    (h : ce.check e = .ok out) :
    (ce.pc = true → ce.scope.result.allSecret = true) ∧ out = .at ce.pc (.leaf false) ce.pc := by
  cases hmode : ce.mode <;> rcases leaves with rfl | rfl <;>
    simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
    obtain ⟨u, hu, h⟩ := bind_eq_ok h <;>
    simp only [exitOk] at hu <;>
    split at hu
  all_goals try simp [refuse] at hu
  all_goals exact ⟨fun e => by simp_all, (Except.ok.inj h).symm⟩

/-- Unpacked sub-outcomes of `checkArmsMode` on `.cons e es`. This is data. -/
public structure ConsChecked where
  /-- the outcome of checking the head arm -/
  headOut : Out
  /-- the outcome of checking the remaining arms -/
  tailOut : Out

/-- Evidence linking `ConsChecked` to `ce.checkArms (.cons e es) = .ok out`. This is proof-only
evidence. -/
public structure ConsCheckedOk (ce : CheckEnv) (e : Exp) (es : ExpList) (out : Out)
    (res : ConsChecked) : Prop where
  /-- the head arm checks to `res.headOut` -/
  headOk : ce.check e = .ok res.headOut
  /-- the tail arms check to `res.tailOut` -/
  tailOk : ce.checkArms es = .ok res.tailOut
  /-- the combined outcome joins `headOut` and `tailOut` -/
  outEq : out = ⟨res.headOut.tree.join res.tailOut.tree, res.headOut.exit || res.tailOut.exit⟩

/-- Inversion lemma for `checkArmsMode` on `.cons`. -/
public theorem checkArmsMode_cons {ce : CheckEnv} {e : Exp} {es : ExpList} {out : Out}
    (h : ce.checkArms (.cons e es) = .ok out) :
    ∃ res : ConsChecked, ConsCheckedOk ce e es out res := by
  cases hmode : ce.mode <;>
    simp only [CheckEnv.checkArms, hmode, checkArmsMode, checkArms, checkArmsLens] at h
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨os, hos, h⟩ := bind_eq_ok h
    exact
      ⟨⟨o, os⟩,
        ⟨by simp [CheckEnv.check, hmode, checkMode, ho], by
          simp [CheckEnv.checkArms, hmode, checkArmsMode, hos], (Except.ok.inj h).symm⟩⟩
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨os, hos, h⟩ := bind_eq_ok h
    exact
      ⟨⟨o, os⟩,
        ⟨by simp [CheckEnv.check, hmode, checkMode, ho], by
          simp [CheckEnv.checkArms, hmode, checkArmsMode, hos], (Except.ok.inj h).symm⟩⟩

/-! ## Labels the check gives -/

/-- What the check gives any term it accepts: a value label at least the program counter, and an
early exit under a secret program counter only when the result is secret. This is a `Prop`. -/
public structure Bounded (scope : Scope) (pc : Bool) (out : Out) : Prop where
  /-- the value is secret under a secret program counter -/
  value : pc = true → out.tree.allSecret = true
  /-- an early exit under a secret program counter needs a secret result -/
  exit : out.exit = true → scope.result.allSecret = true
  /-- a term that may leave early under a secret program counter has a secret value -/
  exitValue : out.exit = true → out.tree.allSecret = true

/-- An outcome constructed with `Out.at` satisfies `Bounded` whenever `exit` implies a secret
result. -/
public theorem Bounded.at {scope : Scope} {pc : Bool} {tree : LabelTree} {exit : Bool}
    (ok : exit = true → scope.result.allSecret = true) : Bounded scope pc (.at pc tree exit) :=
  ⟨fun e => LabelTree.allSecret_raise tree (by simp [e]), ok, fun e =>
    LabelTree.allSecret_raise tree
      (by
        simp only [Out.at] at e
        simp [e])⟩

/-- Two early exits joined need a secret result when each does. -/
private theorem exit_or {a b result : Bool} (ha : a = true → result = true)
    (hb : b = true → result = true) : (a || b) = true → result = true := by cases a <;> simp_all

/-- Checking environment paired with a checked output for `checkMode_letIn_bounded`. This is
data. -/
private structure BoundedGoal where
  /-- the checking environment -/
  ce : CheckEnv
  /-- the checked expression outcome -/
  out : Out

/-- `Bounded` holds for a `.letIn` expression when both its bound expression and body satisfy
`Bounded`. -/
private theorem checkMode_letIn_bounded {g : BoundedGoal} {ty : Ty} {bound body : Exp}
    (h : g.ce.check (.letIn ty bound body) = .ok g.out)
    (ihBound : ∀ (ce' : CheckEnv) (o : Out), ce'.check bound = .ok o → Bounded ce'.scope ce'.pc o)
    (ihBody : ∀ (ce' : CheckEnv) (o : Out), ce'.check body = .ok o → Bounded ce'.scope ce'.pc o) :
    Bounded g.ce.scope g.ce.pc g.out := by
  rcases checkMode_letIn h with ⟨info, ok⟩ | ⟨info, ok⟩
  · exact ihBody (g.ce.push info.cell (refBoundMode g.ce.cells g.ce.mode bound)) _ ok.bodyOk
  · rw [ok.outEq]
    exact Bounded.at (exit_or (ihBound _ _ ok.boundOk).exit (ihBody _ _ ok.bodyOk).exit)

mutual
/-- Every expression accepted by `checkMode` satisfies `Bounded`. -/
public theorem checkMode_bounded :
    ∀ (e : Exp) (ce : CheckEnv) (out : Out), ce.check e = .ok out → Bounded ce.scope ce.pc out
  | .borrow .., ce, _, h | .borrow2 .., ce, _, h | .slice .., ce, _, h => by
    cases hmode : ce.mode <;>
      simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
      cases h
  | .atom _, ce, _, h | .bin .., ce, _, h | .checked .., ce, _, h | .un .., ce, _, h | .read _, ce,
    _, h | .len _, ce, _, h | .mk .., ce, _, h | .ctor .., ce, _, h => by
    cases hmode : ce.mode <;>
      simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
      (repeat obtain ⟨_, -, h⟩ := bind_eq_ok h) <;>
      cases h <;>
      exact Bounded.at nofun
  | .call callee sig args, ce, _, h => by
    obtain ⟨_, -, rfl⟩ := checkMode_call (hd := ⟨callee, sig, args⟩) h
    exact Bounded.at nofun
  | .letIn _ bound body, ce, out, h =>
    checkMode_letIn_bounded (g := ⟨ce, out⟩) h (checkMode_bounded bound) (checkMode_bounded body)
  | .assign p rhs, ce, _, h => by
    obtain ⟨res, ok⟩ := checkMode_assign h
    rw [ok.outEq]
    exact Bounded.at (checkMode_bounded rhs _ _ ok.rhsOk).exit
  | .seq first second, ce, _, h => by
    obtain ⟨res, ok⟩ := checkMode_seq h
    rw [ok.outEq]
    exact
      Bounded.at
        (exit_or (checkMode_bounded first _ _ ok.firstOk).exit
          (checkMode_bounded second _ _ ok.secondOk).exit)
  | .ite c t f, ce, _, h => by
    obtain ⟨res, ok⟩ := checkMode_ite h
    rw [ok.outEq]
    exact
      Bounded.at
        (exit_or (checkMode_bounded t _ _ ok.thenOk).exit (checkMode_bounded f _ _ ok.elseOk).exit)
  | .matchEnum p arms, ce, _, h => by
    obtain ⟨res, ok⟩ := checkMode_matchEnum h
    rw [ok.outEq]
    exact Bounded.at (checkArmsMode_bounded arms _ _ ok.armsOk).exit
  | .switch a cs arms dflt, ce, _, h => by
    obtain ⟨res, ok⟩ := checkMode_switch (hd := ⟨a, cs⟩) h
    rw [ok.outEq]
    exact
      Bounded.at
        (exit_or (checkArmsMode_bounded arms _ _ ok.armsOk).exit
          (checkMode_bounded dflt _ _ ok.dfltOk).exit)
  | .loop ty lo hi limit body, ce, _, h => by
    obtain ⟨res, ok⟩ := checkMode_loop (hd := ⟨ty, lo, hi, limit⟩) h
    cases ok.exitBranch with
    | quiet outEq _ =>
      rw [outEq]
      exact Bounded.at (checkMode_bounded body _ _ ok.bodyOk).exit
    | recheck _ _ rechecked outEq =>
      rw [outEq]
      exact Bounded.at (checkMode_bounded body _ _ rechecked).exit
  | .brk, ce, _, h | .cont, ce, _, h => by
    obtain ⟨ok, rfl⟩ := checkMode_exit (by simp) h
    exact Bounded.at ok
  | .ret a, ce, _, h => by
    obtain ⟨la, ok⟩ := checkMode_ret h
    rw [ok.outEq]
    exact Bounded.at fun e => LabelTree.allSecret_of_le (LabelTree.allSecret_raise la e) ok.flows
/-- Every arm list accepted by `checkArmsMode` satisfies `Bounded`. -/
private theorem checkArmsMode_bounded :
    ∀ (arms : ExpList) (ce : CheckEnv) (out : Out),
      ce.checkArms arms = .ok out → Bounded ce.scope ce.pc out
  | .nil, ce, _, h => by
    cases hmode : ce.mode <;>
      simp only [CheckEnv.checkArms, hmode, checkArmsMode, checkArms, checkArmsLens] at h <;>
      cases h <;>
      exact Bounded.at nofun
  | .cons e es, ce, _, h => by
    obtain ⟨res, ok⟩ := checkArmsMode_cons h
    rw [ok.outEq]
    have one := checkMode_bounded e _ _ ok.headOk
    have rest := checkArmsMode_bounded es _ _ ok.tailOk
    exact
      ⟨fun e => LabelTree.allSecret_join_left (one.value e), exit_or one.exit rest.exit, fun e => by
        simp only [Bool.or_eq_true] at e ⊢
        rcases e with h1 | h2
        · exact LabelTree.allSecret_join_left (one.exitValue h1)
        · exact LabelTree.allSecret_join_right (rest.exitValue h2)⟩
end

/-- A term accepted by `checkMode` leaves early under a secret program counter only when the
function's result is secret. -/
public theorem exit_result {ce : CheckEnv} {e : Exp} {out : Out} (h : ce.check e = .ok out)
    (exit : out.exit = true) : ce.scope.result.allSecret = true :=
  (checkMode_bounded e ce out h).exit exit

/-! ## What a run keeps -/

/-- Whether the value a signal carries, when it carries one, holds no reference. -/
@[expose]
public def _root_.Millipede.Core.Signal.free : Signal → Bool
  | .normal v | .ret v => refFree v
  | .brk | .cont => true

/-- Whether a signal leaves its block early, by `break`, `continue` or `return`. -/
@[expose]
public def _root_.Millipede.Core.Signal.early : Signal → Bool
  | .normal _ => false
  | .brk | .cont | .ret _ => true

/-- The cell labels, program counter, and checked outcome describing a `Ran` invariant. This is
data. -/
public structure RanEnv where
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the program counter secrecy flag -/
  pc : Bool
  /-- the checked expression outcome -/
  out : Out

/-- What a run from `st` to the outcome `r` of a term the check accepts under `re` keeps: the
store still holds what the labels `re.cells` say, the value the term finishes or returns with holds
no reference, and under a secret program counter the run changes no public cell and no event and
leaves early only where `re.out` says it may. This is a `Prop`. -/
public structure Ran (re : RanEnv) (st : State) (r : Outcome) : Prop where
  /-- the store after the run holds what the labels say -/
  holds : Holds re.cells r.state
  /-- the value the run finishes or returns with holds no reference -/
  free : r.signal.free = true
  /-- under a secret program counter, no public cell and no event changed -/
  keeps : re.pc = true → Keeps re.cells st r.state
  /-- under a secret program counter, an early exit is one the check allowed -/
  exit : re.pc = true → r.signal.early = true → re.out.exit = true

/-- Ticking a state keeps all cell labels and the world. -/
public theorem Keeps.tick (cells : List Cell) (st : State) : Keeps cells st st.tick :=
  ⟨rfl, fun _ c _ =>
    ⟨fun _ => rfl, fun _ _ _ h₁ h₂ => by
      dsimp [State.tick] at h₂
      rw [h₁] at h₂
      cases h₂
      exact ValAgree.refl c.label _⟩,
    rfl⟩

/-- A run that finishes at once with a value without references keeps the store. -/
public theorem Ran.value {re : RanEnv} {st : State} {v : Val} (h : Holds re.cells st)
    (free : refFree v = true) : Ran re st (.value v st.tick) :=
  ⟨h.tick, free, fun _ => Keeps.tick re.cells st, nofun⟩

/-- Premises for embedding a sub-run's `Ran` witness into an outer `RanEnv` and starting state.
This is proof-only evidence. -/
public structure RanSubOk (outer inner : RanEnv) (st st' : State) : Prop where
  /-- both environments share the same cell stack -/
  sameCells : inner.cells = outer.cells
  /-- reaching `st'` from `st` keeps public cells under a secret outer program counter -/
  keeps : outer.pc = true → Keeps outer.cells st st'
  /-- a secret outer program counter implies a secret inner program counter -/
  raised : outer.pc = true → inner.pc = true
  /-- an inner early exit is allowed by the outer outcome under a secret outer program counter -/
  exit : outer.pc = true → inner.out.exit = true → outer.out.exit = true

/-- A run of a part of a term, from a state the run of the whole reached under a program counter
at most the part's, is a run of the whole when the part's early exits are the whole's. -/
public theorem Ran.sub {outer inner : RanEnv} {st st' : State} {r : Outcome} (ran : Ran inner st' r)
    (sub : RanSubOk outer inner st st') : Ran outer st r := by
  have hc := sub.sameCells
  refine ⟨?_, ran.free, fun e => ?_, fun e early => sub.exit e (ran.exit (sub.raised e) early)⟩
  · rw [← hc]
    exact ran.holds
  · have hk := ran.keeps (sub.raised e)
    rw [hc] at hk
    exact (sub.keeps e).trans hk

/-- Premises for embedding a single-tick sub-run into an outer `RanEnv`. This is proof-only
evidence. -/
private structure RanTickSubOk (outer inner : RanEnv) : Prop where
  /-- both environments share the same cell stack -/
  sameCells : inner.cells = outer.cells
  /-- a secret outer program counter implies a secret inner program counter -/
  raised : outer.pc = true → inner.pc = true
  /-- an inner early exit is allowed by the outer outcome under a secret outer program counter -/
  exit : outer.pc = true → inner.out.exit = true → outer.out.exit = true

/-- Specialises `Ran.sub` to a single tick from `st` to `st.tick`. -/
private theorem Ran.subTick {outer inner : RanEnv} {st : State} {r : Outcome}
    (ran : Ran inner st.tick r) (ok : RanTickSubOk outer inner) : Ran outer st r :=
  ran.sub ⟨ok.sameCells, fun _ => Keeps.tick outer.cells st, ok.raised, ok.exit⟩

/-- A run in the scope of one more cell is a run outside it once the cell is gone. -/
public theorem Ran.pop {re : RanEnv} {c : Cell} {st : State} {v : Val} {r : Outcome}
    (ran : Ran { re with cells := c :: re.cells } (st.push v) r) : Ran re st r.pop :=
  ⟨ran.holds.pop, ran.free, fun e => (ran.keeps e).push, ran.exit⟩

/-- Every run of a term the check accepts keeps what the store's labels say. This is a `Prop`. -/
private def RunOk (scope : Scope) (ctx : Ctx) (e : Exp) : Prop :=
  ∀ (ce : CheckEnv) (out : Out) (st : State) (r : Outcome),
    ce.scope = scope →
      ce.check e = .ok out →
      Holds ce.cells st → e.eval ctx st = some r → Ran ⟨ce.cells, ce.pc, out⟩ st r

/-- Every run of an arm of a list the check accepts keeps what the store's labels say. This is a
`Prop`. -/
private def ArmsRunOk (scope : Scope) (ctx : Ctx) (arms : ExpList) : Prop :=
  ∀ (ce : CheckEnv) (out : Out) (k : Nat) (st : State) (r : Outcome),
    ce.scope = scope →
      ce.checkArms arms = .ok out →
      Holds ce.cells st → arms.evalArm ctx k st = some r → Ran ⟨ce.cells, ce.pc, out⟩ st r

/-! ## Terms that only compute a value -/

/-- Evaluating a checked atom preserves `Ran`. -/
private theorem atom_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.atom a) := by
  intro ce out st r _ h holds ev
  obtain ⟨l, hl, -⟩ :=
    bind_eq_ok
      (by
        cases hmode : ce.mode <;>
          simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
          exact h)
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.atom_free (q := ⟨ctx.width, a, l⟩) ⟨hl, hv⟩)

/-- Witness that an expression is a binary, checked, or unary scalar operation. This is proof-only
evidence. -/
public inductive ArithExp : Exp → Prop where
  /-- a binary arithmetic operation -/
  | bin (op : BinOp) (ty : Scalar) (a b : Atom) : ArithExp (.bin op ty a b)
  /-- a checked arithmetic operation -/
  | checked (op : CheckedOp) (ty : Scalar) (a b : Atom) : ArithExp (.checked op ty a b)
  /-- a unary scalar operation -/
  | un (op : UnOp) (ty : Scalar) (a : Atom) : ArithExp (.un op ty a)

/-- An operation on scalars gives a scalar or a `Result` of one, which holds no reference. -/
private theorem arith_run (scope : Scope) (ctx : Ctx) (e : Exp) (arith : ArithExp e) :
    RunOk scope ctx e := by
  intro ce out st r _ _ holds ev
  cases arith with
  | bin op ty a b =>
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    refine Ran.value holds ?_
    cases op <;> simp only [BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.result] at hv <;>
      (repeat' split at hv) <;>
      cases hv <;>
      rfl
  | checked op ty a b =>
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    refine Ran.value holds ?_
    simp only [CheckedOp.apply] at hv
    split at hv <;> cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
      split <;>
      rfl
  | un op ty a =>
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    refine Ran.value holds ?_
    cases op <;> simp only [UnOp.apply] at hv <;> (try split at hv) <;> cases hv <;> rfl

/-- Evaluating a checked place read preserves `Ran`. -/
private theorem read_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.read p) := by
  intro ce out st r _ h holds ev
  obtain ⟨l, hl, -⟩ :=
    bind_eq_ok
      (by
        cases hmode : ce.mode <;>
          simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
          exact h)
  dsimp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i path hpath
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  have lies := holds.resolve (q := ⟨ctx.width, p, l, path⟩) ⟨hl, hpath⟩
  exact Ran.value holds (holds.get_free (pr := ⟨path, l.tree, v⟩) lies hv)

/-- Evaluating a checked length query preserves `Ran`. -/
private theorem len_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.len p) := by
  intro ce out st r _ _ holds ev
  dsimp only [Exp.eval] at ev
  repeat' split at ev
  all_goals cases ev
  all_goals exact Ran.value holds rfl

/-- Every element of a list accepted by `List.mapM` maps to an `.ok` result. -/
private theorem mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | _ :: xs, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, hbs, -⟩ := bind_eq_ok h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, hb⟩
    · exact mapM_ok hbs y hy

/-- Evaluating a checked aggregate constructor `.mk` preserves `Ran`. -/
private theorem mk_run (scope : Scope) (ctx : Ctx) (ty : Ty) (args : List Atom) :
    RunOk scope ctx (.mk ty args) := by
  intro ce out st r _ h holds ev
  obtain ⟨_, hls, -⟩ :=
    bind_eq_ok
      (by
        cases hmode : ce.mode <;>
          simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
          exact h)
  obtain ⟨_, hvs, rfl⟩ := Option.map_eq_some_iff.mp ev
  refine Ran.value holds (allPointBelow_iff.mpr fun v hv => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨a, ha, hav⟩ := mapM_getElem? hvs i v hi
  obtain ⟨l, hl⟩ := mapM_ok hls a (List.mem_of_getElem? ha)
  exact holds.atom_free (q := ⟨ctx.width, a, l⟩) ⟨hl, hav⟩

/-- Evaluating a checked enum constructor `.ctor` preserves `Ran`. -/
private theorem ctor_run {scope : Scope} {ctx : Ctx} (ty : Ty) (tag : Nat) (a : Atom) :
    RunOk scope ctx (.ctor ty tag a) := by
  intro ce out st r _ h holds ev
  obtain ⟨l, hl, -⟩ :=
    bind_eq_ok
      (by
        cases hmode : ce.mode <;>
          simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
          exact h)
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact
    Ran.value holds (by simpa [pointsBelow] using holds.atom_free (q := ⟨ctx.width, a, l⟩) ⟨hl, hv⟩)

/-- Witness that an expression creates a reference or slice. This is proof-only evidence. -/
public inductive RefExp : Exp → Prop where
  /-- a single-place borrow -/
  | borrow (ex : Bool) (p : Place) : RefExp (.borrow ex p)
  /-- a simultaneous two-place borrow -/
  | borrow2 (p q : Place) : RefExp (.borrow2 p q)
  /-- a sub-slice expression -/
  | slice (ex : Bool) (p : Place) (lo hi : Atom) : RefExp (.slice ex p lo hi)

/-- A reference made outside a `let` is refused. -/
private theorem ref_run (scope : Scope) (ctx : Ctx) (e : Exp) (ref : RefExp e) :
    RunOk scope ctx e := by
  intro ce out st r hsc h
  cases ref <;>
    (cases hmode : ce.mode <;>
        simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
        cases h)

/-- Evaluating a checked `.brk` or `.cont` preserves `Ran`. -/
private theorem exit_run (scope : Scope) (ctx : Ctx) (e : Exp) (leaves : e = .brk ∨ e = .cont) :
    RunOk scope ctx e := by
  intro ce out st r _ h holds ev
  obtain ⟨-, rfl⟩ := checkMode_exit leaves h
  rcases leaves with rfl | rfl <;> cases ev <;>
    exact ⟨holds.tick, rfl, fun _ => Keeps.tick ce.cells st, fun e _ => e⟩

/-- Evaluating a checked return `.ret` preserves `Ran`. -/
private theorem ret_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.ret a) := by
  intro ce out st r _ h holds ev
  obtain ⟨la, ok⟩ := checkMode_ret h
  rw [ok.outEq]
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact
    ⟨holds.tick, holds.atom_free (q := ⟨ctx.width, a, la⟩) ⟨ok.atomOk, hv⟩, fun _ =>
      Keeps.tick ce.cells st, fun e _ => e⟩

/-! ## Terms that run others -/

/-- Evaluating a checked sequence `.seq` preserves `Ran`. -/
private theorem seq_run {scope : Scope} {ctx : Ctx} {first second : Exp}
    (okFirst : RunOk scope ctx first) (okSecond : RunOk scope ctx second) :
    RunOk scope ctx (.seq first second) := by
  intro ce out st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkMode_seq h
  rw [ok.outEq]
  simp only [Exp.eval] at ev
  split at ev
  · rename_i hf
    have one := okFirst ce res.firstOut st.tick _ hsc ok.firstOk holds.tick hf
    exact
      (okSecond (ce.raise res.firstOut.exit) res.secondOut _ r hsc ok.secondOk one.holds ev).sub
        ⟨rfl, fun e => (Keeps.tick ce.cells st).trans (one.keeps e), by simp_all, by
          simp_all [Out.at]⟩
  · rename_i hf
    cases ev
    exact
      (okFirst ce res.firstOut st.tick _ hsc ok.firstOk holds.tick hf).subTick
        ⟨rfl, id, by simp_all [Out.at]⟩
  · cases ev

/-- Evaluating a checked conditional `.ite` preserves `Ran`. -/
private theorem ite_run {scope : Scope} {ctx : Ctx} {c : Atom} {t f : Exp}
    (okThen : RunOk scope ctx t) (okElse : RunOk scope ctx f) : RunOk scope ctx (.ite c t f) := by
  intro ce out st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkMode_ite h
  rw [ok.outEq]
  simp only [Exp.eval] at ev
  split at ev
  · exact
      (okThen (ce.raise res.condTree.isSecret) res.thenOut st.tick r hsc ok.thenOk holds.tick
            ev).subTick
        ⟨rfl, by simp_all, by simp_all [Out.at]⟩
  · exact
      (okElse (ce.raise res.condTree.isSecret) res.elseOut st.tick r hsc ok.elseOk holds.tick
            ev).subTick
        ⟨rfl, by simp_all, by simp_all [Out.at]⟩
  · cases ev

/-- Evaluating a checked `switch` preserves `Ran`. -/
private theorem switch_run {scope : Scope} {ctx : Ctx} {sw : TypeSound.SwitchExpr}
    (okArms : ArmsRunOk scope ctx sw.arms) (okDflt : RunOk scope ctx sw.dflt) :
    RunOk scope ctx (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) := by
  intro ce out st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkMode_switch h
  rw [ok.outEq]
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev
  · exact
      (okArms (ce.raise res.scrutTree.isSecret) res.armsOut _ st.tick r hsc ok.armsOk holds.tick
            ev).subTick
        ⟨rfl, by simp_all, by simp_all [Out.at]⟩
  · exact
      (okDflt (ce.raise res.scrutTree.isSecret) res.dfltOut st.tick r hsc ok.dfltOk holds.tick
            ev).subTick
        ⟨rfl, by simp_all, by simp_all [Out.at]⟩

/-- Evaluating a checked arm list `.cons` preserves `Ran`. -/
private theorem cons_run {scope : Scope} {ctx : Ctx} {e : Exp} {es : ExpList}
    (okArm : RunOk scope ctx e) (okRest : ArmsRunOk scope ctx es) :
    ArmsRunOk scope ctx (.cons e es) := by
  intro ce out k st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkArmsMode_cons h
  rw [ok.outEq]
  cases k with
  | zero =>
    exact
      (okArm ce res.headOut st r hsc ok.headOk holds ev).sub
        ⟨rfl, fun _ => Keeps.refl ce.cells st, id, by simp_all⟩
  | succ k =>
    exact
      (okRest ce res.tailOut k st r hsc ok.tailOk holds ev).sub
        ⟨rfl, fun _ => Keeps.refl ce.cells st, id, by simp_all⟩

/-! ## Writes -/

/-- Target path, label tree, and value for a single store write. This is data. -/
public structure StoreSet where
  /-- the target path in the store -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree
  /-- the reference-free value being written -/
  val : Val

/-- Premises for writing `w` into a store satisfying `Holds`. This is proof-only evidence. -/
public structure StoreSetOk (cells : List Cell) (w : StoreSet) : Prop where
  /-- `w.path` lies in a non-reference cell with label `w.tree` -/
  lies : LiesIn cells w.path w.tree
  /-- `w.val` holds no reference -/
  free : refFree w.val = true

/-- Writing a value without references into a cell that holds no reference keeps what the store
holds, and changes only that cell, so a write into a secret cell keeps the public cells, the
reference cells, and the world. -/
public theorem Holds.set {cells : List Cell} {st st' : State} {w : StoreSet} (h : Holds cells st)
    (ok : StoreSetOk cells w) (set : st.set w.path w.val = some st') :
    Holds cells st' ∧ (w.tree.allSecret = true → Keeps cells st st') := by
  unfold State.set at set
  split at set <;> try cases set
  rename_i cell hcell
  split at set <;> cases set
  rename_i cell' hset
  obtain ⟨targetCell, at_⟩ := ok.lies
  have lt : w.path.root < st.cells.length := by
    rw [h.length]
    exact at_.rootLt
  have label' : cells[st.cells.length - 1 - w.path.root]? = some targetCell := by
    rw [h.length]
    exact at_.cell
  rw [cellAt_eq lt] at hcell
  have new : refFree cell' = true :=
    pointsBelow_of_held fun x hx => by
      simpa [held_of_refFree _ ((h.cell _ _ _ label' hcell).1 at_.noRef)] using
        (held_set_sublist ok.free hset).subset hx
  refine
    ⟨⟨by simp [h.length], fun idx c w' hc hw => ?_⟩, fun s =>
      ⟨by simp [h.length], fun idx c hc => ⟨fun _ => ?_, fun nr v₁ v₂ h₁ h₂ => ?_⟩, rfl⟩⟩
  · by_cases same : st.cells.length - 1 - w.path.root = idx
    · subst same
      rw [label'] at hc
      cases hc
      simp only [List.getElem?_set_self
            (show st.cells.length - 1 - w.path.root < st.cells.length by omega),
        Option.some.injEq] at hw
      subst hw
      exact ⟨fun _ => new, fun r => absurd at_.noRef (by simp [r])⟩
    · exact h.cell idx c w' hc (by simpa [List.getElem?_set_ne same] using hw)
  · by_cases same : st.cells.length - 1 - w.path.root = idx
    · subst same
      rw [label'] at hc
      cases hc
      exact absurd at_.noRef (by simp [‹_›])
    · exact List.getElem?_set_ne same
  · by_cases same : st.cells.length - 1 - w.path.root = idx
    · subst same
      rw [label'] at hc
      cases hc
      simp only [List.getElem?_set_self
            (show st.cells.length - 1 - w.path.root < st.cells.length by omega),
        Option.some.injEq] at h₂
      rw [hcell] at h₁
      cases h₁
      subst h₂
      have hs : (targetCell.label.atPath w.path.sel).allSecret = true := by
        rw [at_.labelEq]
        exact s
      exact ValAgree.set_secret hs hset
    · rw [List.getElem?_set_ne same] at h₂
      rw [h₁] at h₂
      cases h₂
      exact ValAgree.refl c.label _

/-! ## References bound by `let` -/

/-- A cell bound to a reference or slice into an older cell that holds no reference and has the
new cell's label holds what its label says. -/
public theorem CellOk.top {cells : List Cell} {cell : Cell} {v : Val} (ref : cell.ref = true)
    (ok : ∃ path, v.target = some path ∧ LiesIn cells path cell.label) :
    CellOk (cell :: cells) 0 cell v := by
  obtain ⟨path, points, lies⟩ := ok
  obtain ⟨targetCell, at_⟩ := lies
  have hlt := at_.rootLt
  have hbelow : path.root + 0 + 1 < (cell :: cells).length := by
    simp
    omega
  refine
    ⟨fun e => by simp_all, fun _ =>
      ⟨⟨path, targetCell⟩, ⟨points, hbelow, ?_, at_.noRef, at_.labelEq⟩⟩⟩
  rw [level_push hlt]
  exact at_.cell

/-- Cell index, label entry, and stored value of a reference cell lookup. This is data. -/
private structure RefCellAt where
  /-- the cell index in `cells` -/
  idx : Nat
  /-- the cell label entry -/
  cell : Cell
  /-- the stored value -/
  val : Val

/-- Evidence that `a` names a reference cell holding `a.val` in `st`. This is proof-only
evidence. -/
private structure RefCellAtOk (cells : List Cell) (st : State) (a : RefCellAt) : Prop where
  /-- `cells[a.idx]?` equals `some a.cell` -/
  cellEq : cells[a.idx]? = some a.cell
  /-- `a.cell` holds a reference or slice -/
  isRef : a.cell.ref = true
  /-- `st.cells[a.idx]?` equals `some a.val` -/
  valEq : st.cells[a.idx]? = some a.val

/-- A cell that holds a reference or slice points into an older cell of its label. -/
private theorem Holds.copy {cells : List Cell} {st : State} {a : RefCellAt} (h : Holds cells st)
    (ok : RefCellAtOk cells st a) :
    ∃ path, a.val.target = some path ∧ LiesIn cells path a.cell.label := by
  obtain ⟨target, rt⟩ := (h.cell a.idx a.cell a.val ok.cellEq ok.valEq).2 ok.isRef
  exact ⟨target.path, rt.points, rt.liesIn⟩

/-- Evidence that `q.place` checks under `viewPlace`, resolves to `q.path`, and reads `v` in `st`.
This is proof-only evidence. -/
public structure ViewPlaceOk (cells : List Cell) (st : State) (q : PlaceQuery) (v : Val) :
    Prop where
  /-- `viewPlace` accepts `q.place` with `q.label` -/
  checked : viewPlace cells q.place = .ok q.label
  /-- `q.place` resolves to `q.path` in `st` -/
  resolved : q.place.resolve q.width st = some q.path
  /-- reading `q.path` in `st` yields `v` -/
  got : st.get q.path = some v

/-- A place the check accepts as an array or slice resolves into a cell of the label it gives,
or holds a slice into one. -/
public theorem Holds.view {cells : List Cell} {st : State} {q : PlaceQuery} {v : Val}
    (h : Holds cells st) (ok : ViewPlaceOk cells st q v) :
    (∀ elems, v = .agg elems → LiesIn cells q.path q.label.tree) ∧
      (∀ array start len, v = .slice array start len → LiesIn cells array q.label.tree) := by
  have hl := ok.checked
  have hr := ok.resolved
  have got := ok.got
  cases hp : q.place with
  | var idx =>
    rw [hp] at hl hr
    simp only [Place.resolve] at hr
    split at hr <;> try simp only [reduceCtorEq] at hr
    rw [← Option.some.inj hr] at got ⊢
    exact h.resolve_view (q := ⟨idx, q.label, v⟩) ⟨hl, ‹_›, got⟩
  | _ =>
    rw [hp] at hl hr
    have lies :=
      h.resolve (q := q)
        ⟨by
          rw [hp]
          exact hl, by
          rw [hp]
          exact hr⟩
    refine ⟨fun _ _ => lies, fun _ _ _ hv => ?_⟩
    have hf := h.get_free (pr := ⟨q.path, q.label.tree, v⟩) lies got
    rw [hv] at hf
    simp [pointsBelow] at hf

/-- Data for checking a variable bound by `refBound`. This is data. -/
private structure RefVarSite where
  /-- the active cell labels -/
  cells : List Cell
  /-- the store -/
  st : State
  /-- the cell label returned by `refBound` -/
  cell : Cell
  /-- the optional direct source path -/
  direct : Option (Nat × List Nat)
  /-- the variable index -/
  idx : Nat
  /-- the stored value of variable `idx` -/
  val : Val

/-- A variable accepted by `refBound` holds a value satisfying `CellOk` for the new binding. -/
private theorem refBound_var {s : RefVarSite}
    (h : refBound s.cells (.atom (.var s.idx)) = some (.ok (s.cell, s.direct)))
    (holds : Holds s.cells s.st) (hv : s.st.cells[s.idx]? = some s.val) :
    CellOk (s.cell :: s.cells) 0 s.cell s.val := by
  dsimp only [refBound] at h
  split at h <;> try simp only [reduceCtorEq] at h
  rename_i c hc
  split at h
  · have hok := Prod.mk.inj (Except.ok.inj (Option.some.inj h))
    rw [← hok.1]
    exact CellOk.top ‹_› (holds.copy (a := ⟨s.idx, c, s.val⟩) ⟨hc, ‹_›, hv⟩)
  · simp at h

/-- Data for evaluating a reference-binding expression recognised by `refBound`. This is data. -/
public structure RefBoundSite where
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the reference-binding expression -/
  bound : Exp
  /-- the cell label assigned to the bound reference or slice -/
  cell : Cell
  /-- the optional direct source path recorded by `refBound` -/
  direct : Option (Nat × List Nat)
  /-- the Core execution context -/
  ctx : Ctx
  /-- the store at entry to `bound` -/
  st : State
  /-- the outcome of evaluating `bound` -/
  res : Outcome

/-- Components of a `.slice` expression bound by `refBound`. This is data. -/
public structure SliceBound where
  /-- whether the slice is exclusive -/
  isMut : Bool
  /-- the source place being sliced -/
  place : Place
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom

/-- Slice case of `refBound_run`. -/
private theorem refBound_run_slice {s : RefBoundSite} {sb : SliceBound}
    (hb : s.bound = .slice sb.isMut sb.place sb.lo sb.hi)
    (h : refBound s.cells s.bound = some (.ok (s.cell, s.direct))) (holds : Holds s.cells s.st)
    (ev : s.bound.eval s.ctx s.st = some s.res) :
    ∃ v, s.res = .value v s.st.tick ∧ CellOk (s.cell :: s.cells) 0 s.cell v := by
  rw [hb] at h ev
  obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases h
  cases ht : l.tree with
  | node _ _ => simp [ht, refuse] at h
  | leaf _ =>
    simp only [ht] at h
    split at h
    · cases h
    have hok := Prod.mk.inj (Except.ok.inj h)
    rw [← hok.1]
    simp only [Exp.eval] at ev
    split at ev <;> try simp only [reduceCtorEq] at ev
    rename_i path _ _ hpath _ _
    split at ev <;> try simp only [reduceCtorEq] at ev
    · rename_i elems got
      split at ev <;> try simp only [reduceCtorEq] at ev
      have lies := (holds.view (q := ⟨s.ctx.width, sb.place, l, path⟩) ⟨hl, hpath, got⟩).1 elems rfl
      rw [ht] at lies
      exact ⟨_, (Option.some.inj ev).symm, CellOk.top rfl ⟨path, rfl, lies⟩⟩
    · rename_i array start len got
      split at ev <;> try simp only [reduceCtorEq] at ev
      have lies :=
        (holds.view (q := ⟨s.ctx.width, sb.place, l, path⟩) ⟨hl, hpath, got⟩).2 array start len rfl
      rw [ht] at lies
      exact ⟨_, (Option.some.inj ev).symm, CellOk.top rfl ⟨array, rfl, lies⟩⟩

/-- A term that `refBound` recognises gives, without changing the store, a reference or slice into
a cell that holds no reference and has the label `refBound` gives. -/
public theorem refBound_run {s : RefBoundSite}
    (h : refBound s.cells s.bound = some (.ok (s.cell, s.direct))) (holds : Holds s.cells s.st)
    (ev : s.bound.eval s.ctx s.st = some s.res) :
    ∃ v, s.res = .value v s.st.tick ∧ CellOk (s.cell :: s.cells) 0 s.cell v := by
  match hb : s.bound with
  | .borrow x p =>
    rw [hb] at h ev
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h
    · cases h
    · have hok := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨path, hpath, hres⟩ := Option.map_eq_some_iff.mp ev
      rw [← hok.1]
      exact
        ⟨_, hres.symm,
          CellOk.top rfl ⟨path, rfl, holds.resolve (q := ⟨s.ctx.width, p, l, path⟩) ⟨hl, hpath⟩⟩⟩
  | .slice x p lo hi => exact refBound_run_slice (sb := ⟨x, p, lo, hi⟩) hb h holds ev
  | .atom (.var idx) =>
    rw [hb] at h ev
    obtain ⟨v, hv, hres⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨v, hres.symm, refBound_var (s := ⟨s.cells, s.st, s.cell, s.direct, idx, v⟩) h holds hv⟩
  | .read (.var idx) =>
    rw [hb] at h ev
    dsimp only [Exp.eval] at ev
    split at ev <;> try simp only [reduceCtorEq] at ev
    rename_i _ hpath
    simp only [Place.resolve] at hpath
    split at hpath <;> cases hpath
    rename_i lt
    obtain ⟨v, hv, hres⟩ := Option.map_eq_some_iff.mp ev
    rw [get_var lt] at hv
    exact ⟨v, hres.symm, refBound_var (s := ⟨s.cells, s.st, s.cell, s.direct, idx, v⟩) h holds hv⟩
  -- every other term binds no reference; listing them spares the match a search for them
  | .atom (.lit ..) | .atom .unit | .bin .. | .checked .. | .un .. | .read (.field ..) |
    .read (.index ..) | .read (.deref ..) | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. =>
    rw [hb] at h
    cases h

/-! ## Terms that bind or write -/

/-- Evaluating a checked `letIn` expression preserves `Ran`. -/
private theorem letIn_run {scope : Scope} {ctx : Ctx} {ty : Ty} {bound body : Exp}
    (okBound : RunOk scope ctx bound) (okBody : RunOk scope ctx body) :
    RunOk scope ctx (.letIn ty bound body) := by
  intro ce out st r hsc h holds ev
  simp only [Exp.eval] at ev
  rcases checkMode_letIn h with ⟨info, ok⟩ | ⟨info, ok⟩
  · split at ev
    · rename_i v st' hv
      obtain ⟨_, hw, top⟩ :=
        refBound_run (s :=
          ⟨ce.cells, bound, info.cell, info.direct, ctx, st.tick, ⟨.normal v, st'⟩⟩) ok.refOk
          holds.tick hv
      dsimp only at hw
      cases hw
      obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp ev
      have bodyRan :=
        okBody (ce.push info.cell (refBoundMode ce.cells ce.mode bound)) out (st.tick.tick.push v) _
          hsc ok.bodyOk (holds.tick.tick.push top) ran
      exact
        bodyRan.pop.sub
          ⟨rfl, fun _ => (Keeps.tick ce.cells st).trans (Keeps.tick ce.cells _), id, fun _ e => e⟩
    · rename_i hne hv
      obtain ⟨_, hw, -⟩ :=
        refBound_run (s := ⟨ce.cells, bound, info.cell, info.direct, ctx, st.tick, _⟩) ok.refOk
          holds.tick hv
      dsimp only at hw
      cases hw
      exact (hne _ rfl).elim
    · cases ev
  · rw [ok.outEq]
    split at ev
    · rename_i v st' hv
      have one := okBound ce info.boundOut st.tick _ hsc ok.boundOk holds.tick hv
      obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp ev
      have bodyRan :=
        okBody ((ce.raise info.boundOut.exit).push ⟨info.cellTree, false⟩ ty.isArr) info.bodyOut
          (st'.push v) _ hsc ok.bodyOk (one.holds.push ⟨fun _ => one.free, nofun⟩) ran
      have popped := bodyRan.pop (re := ⟨ce.cells, ce.pc || info.boundOut.exit, info.bodyOut⟩)
      exact
        popped.sub
          ⟨rfl, fun e => (Keeps.tick ce.cells st).trans (one.keeps e), by simp_all, by
            simp_all [Out.at]⟩
    · rename_i hv
      cases ev
      exact
        (okBound ce info.boundOut st.tick _ hsc ok.boundOk holds.tick hv).subTick
          ⟨rfl, id, by simp_all [Out.at]⟩
    · cases ev

/-- Evaluating a checked assignment `.assign` preserves `Ran`. -/
private theorem assign_run {scope : Scope} {ctx : Ctx} {p : Place} {rhs : Exp}
    (okRhs : RunOk scope ctx rhs) : RunOk scope ctx (.assign p rhs) := by
  intro ce out st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkMode_assign h
  rw [ok.outEq]
  simp only [Exp.eval] at ev
  split at ev
  · rename_i v st' hv
    have one := okRhs ce res.rhsOut st.tick _ hsc ok.rhsOk holds.tick hv
    split at ev <;> try cases ev
    rename_i path hpath
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp ev
    have lies := one.holds.resolve (q := ⟨ctx.width, p, res.place, path⟩) ⟨ok.placeOk, hpath⟩
    have written := one.holds.set (w := ⟨path, res.place.tree, v⟩) ⟨lies, one.free⟩ hset
    exact
      ⟨written.1, rfl, fun e =>
        (Keeps.tick ce.cells st).trans
          ((one.keeps e).trans
            (written.2
              (LabelTree.allSecret_of_le
                (LabelTree.allSecret_raise_tree _ _
                  ((checkMode_bounded rhs ce res.rhsOut ok.rhsOk).value e))
                ok.flows))),
        nofun⟩
  · rename_i hv
    cases ev
    exact
      (okRhs ce res.rhsOut st.tick _ hsc ok.rhsOk holds.tick hv).subTick
        ⟨rfl, id, by simp_all [Out.at]⟩
  · cases ev

/-- Evaluating a checked enum match `.matchEnum` preserves `Ran`. -/
private theorem matchEnum_run {scope : Scope} {ctx : Ctx} {p : Place} {arms : ExpList}
    (okArms : ArmsRunOk scope ctx arms) : RunOk scope ctx (.matchEnum p arms) := by
  intro ce out st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkMode_matchEnum h
  rw [ok.outEq]
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i path hpath
  split at ev <;> try cases ev
  rename_i tag payload got
  obtain ⟨r', ran, rfl⟩ := Option.map_eq_some_iff.mp ev
  have lies := holds.resolve (q := ⟨ctx.width, p, res.scrut, path⟩) ⟨ok.scrutOk, hpath⟩
  have free : refFree payload = true := by
    simpa [pointsBelow] using
      holds.get_free (pr := ⟨path, res.scrut.tree, .enum tag payload⟩) lies got
  have armsRan :=
    okArms (ce.enter (ce.pc || res.scrut.tree.isSecret || res.scrut.index)) res.armsOut tag
      (st.tick.push payload) r' hsc ok.armsOk (holds.tick.push ⟨fun _ => free, nofun⟩) ran
  have popped :=
    armsRan.pop (re := ⟨ce.cells, ce.pc || res.scrut.tree.isSecret || res.scrut.index, res.armsOut⟩)
  exact popped.subTick ⟨rfl, by simp_all, by simp_all [Out.at]⟩

/-- Iterations of a loop body that each keep the store keep it. -/
public theorem iterate_ran {re : RanEnv} {body : Nat → State → Option Outcome}
    (step : ∀ i st r, Holds re.cells st → body i st = some r → Ran re st r) :
    ∀ (count counter : Nat) (st : State) (r : Outcome),
      Holds re.cells st → Exp.iterate body count counter st = some r → Ran re st r
  | 0, _, st, r, holds, ev => by
    cases ev
    exact ⟨holds, rfl, fun _ => Keeps.refl re.cells st, nofun⟩
  | count + 1, counter, st, r, holds, ev => by
    simp only [Exp.iterate] at ev
    split at ev
    case' h_1 | h_2 =>
      rename_i hb
      have one := step _ _ _ holds hb
      exact
        (iterate_ran step count (counter + 1) _ r one.holds ev).sub
          ⟨rfl, one.keeps, id, fun _ e => e⟩
    · rename_i hb
      cases ev
      have one := step _ _ _ holds hb
      exact ⟨one.holds, rfl, one.keeps, nofun⟩
    · rename_i hb
      cases ev
      exact step _ _ _ holds hb
    · cases ev

/-- Evaluating a checked `loop` expression preserves `Ran`. -/
private theorem loop_run {scope : Scope} {ctx : Ctx} {hd : LoopHead} {body : Exp}
    (okBody : RunOk scope ctx body) : RunOk scope ctx (.loop hd.ty hd.lo hd.hi hd.limit body) := by
  intro ce out st r hsc h holds ev
  obtain ⟨res, ok⟩ := checkMode_loop h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i loV hiV _ _
  split at ev <;> try cases ev
  let innerPc := ce.pc || res.loTree.isSecret || res.hiTree.isSecret
  have ran :=
    iterate_ran (re := ⟨ce.cells, innerPc, res.bodyOut⟩)
      (fun i s r' held step => by
        obtain ⟨r'', ran, rfl⟩ := Option.map_eq_some_iff.mp step
        have bodyRan :=
          okBody (ce.enter innerPc) res.bodyOut (s.push (.scalar hd.ty i)) r'' hsc ok.bodyOk
            (held.push ⟨fun _ => rfl, nofun⟩) ran
        exact bodyRan.pop)
      (hiV - loV) loV st.tick r holds.tick ev
  refine
    ran.subTick
      ⟨rfl, fun e => by
        dsimp only at e
        simp [innerPc, e], fun e x => ?_⟩
  cases ok.exitBranch with
  | quiet outEq _ =>
    rw [outEq]
    simp_all [Out.at, innerPc]
  | recheck _ off _ _ => simp_all [Out.at, innerPc]

/-! ## Calls -/

/-- Labels that fit the parameters mark exactly the slices. -/
public theorem slicesFit_iff {slices : List Bool} {tys : List Ty} (h : slicesFit slices tys = true)
    (k : Nat) : slices[k]? = some true ↔ (tys.map Inline.isSlice)[k]? = some true := by
  simp only [slicesFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [← h.2, List.getElem?_append]
  split
  · rfl
  · rename_i ge
    simp only [List.getElem?_replicate]
    constructor
    · intro e
      rw [List.getElem?_eq_none (by omega)] at e
      cases e
    · intro e
      split at e <;> simp_all

/-- Two lists of values that agree in shape at the slices one list of marks gives agree at the
slices another gives, when both mark the same. -/
public theorem _root_.Millipede.Core.Noninterference.ShapeAgree.congr {a b : List Bool}
    {vs₁ vs₂ : List Val} (same : ∀ k : Nat, a[k]? = some true ↔ b[k]? = some true)
    (h : Noninterference.ShapeAgree a vs₁ vs₂) : Noninterference.ShapeAgree b vs₁ vs₂ :=
  fun k e₁ e₂ hk => h k e₁ e₂ ((same k).mpr hk)

/-- Inputs and result label of a `callLabel` check. This is data. -/
public structure CallLabelSite where
  /-- the function label environment -/
  labels : Callee → Option FnLabels
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the program counter secrecy flag -/
  pc : Bool
  /-- the callee being checked -/
  callee : Callee
  /-- the call site's Core signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom
  /-- the result label tree returned by `callLabel` -/
  value : LabelTree

/-- Unpacked callee labels and argument label trees from `callLabel`. This is data. -/
public structure CallLabelInfo where
  /-- the callee's signature labels -/
  own : FnLabels
  /-- the checked argument label trees -/
  argTrees : List LabelTree

/-- Evidence linking `CallLabelInfo` to `callLabel` on `s`. This is proof-only evidence. -/
public structure CallLabelOk (s : CallLabelSite) (info : CallLabelInfo) : Prop where
  /-- `s.labels` maps `s.callee` to `info.own` -/
  found : s.labels s.callee = some info.own
  /-- `argLabels` accepts `s.args` with `info.argTrees` -/
  argsOk : argLabels s.cells s.sig.params s.args = .ok info.argTrees
  /-- non-function callees have fixed leaf signature labels -/
  externFixed :
    (∀ sym, s.callee = .fn sym → False) →
      (info.own.paramTreesList.all (·.fixed) && info.own.resTree.fixed &&
          (info.own.paramTreesList == info.own.params.map SigLabelTree.leaf) &&
          (info.own.resTree == .leaf info.own.result)) =
        true
  /-- `info.own.slices` matches the slice parameters of `s.sig` -/
  slicesOk : slicesFit info.own.slices s.sig.params = true
  /-- argument labels flow into the instantiated parameter labels -/
  flows :
    flowsAll info.argTrees
        (info.own.paramTreesList.map (·.at (instOf info.own.paramTreesList info.argTrees))) =
      true
  /-- under a secret program counter, the callee does not reach the world -/
  quiet : s.pc = true → reachesWorld s.callee info.own = false
  /-- write-backs to exclusive arguments pass `writesOk` -/
  writes :
    writesOk s.pc s.sig.params s.args info.argTrees
        (finalLabels s.callee info.own s.sig.params
          (instOf info.own.paramTreesList info.argTrees)) =
      .ok ()
  /-- `s.value` is the instantiated result label tree -/
  resultEq : s.value = info.own.resTree.at (instOf info.own.paramTreesList info.argTrees)

/-- Inversion lemma for `callLabel`. -/
public theorem callLabel_ok {s : CallLabelSite}
    (h : callLabel s.labels s.cells s.pc s.callee s.sig s.args = .ok s.value) :
    ∃ info : CallLabelInfo, CallLabelOk s info := by
  simp only [callLabel] at h
  rcases hown : s.labels s.callee with _ | own <;> simp only [hown] at h
  · cases h
  obtain ⟨ls, hls, h⟩ := bind_eq_ok h
  repeat' split at h
  all_goals
    first
    | cases h
    | ( obtain ⟨_, hw, h⟩ := bind_eq_ok h
        exact
          ⟨⟨own, ls⟩,
            ⟨hown, hls, fun ne => by
              first
              | exact (ne _ rfl).elim
              |
                (cases hfix :
                      (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
                        (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
                        (own.resTree == .leaf own.result)) <;>
                    simp_all),
              by simp_all, by simp_all, fun _ => by simp_all, hw, (Except.ok.inj h).symm⟩⟩)

/-- Every argument position accepted by `argLabels` has a matching `argLabel` result. -/
private theorem argLabels_getElem {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls →
        ∀ (i : Nat) (ty : Ty) (a : Atom),
          tys[i]? = some ty → args[i]? = some a → ∃ l, ls[i]? = some l ∧ argLabel cells ty a = .ok l
  | [], [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, _ :: _, _, h, i, t, b, ht, hb => by
    simp only [argLabels] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok h
    obtain ⟨_, hrest, h⟩ := bind_eq_ok h
    cases h
    cases i with
    | zero =>
      simp at ht hb
      subst ht hb
      exact ⟨l, rfl, hl⟩
    | succ i => simpa using argLabels_getElem hrest i t b (by simpa using ht) (by simpa using hb)
  | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _ => by cases h

/-- Every exclusive parameter type is passed by reference. -/
public theorem isByRef_of_isExclusive {ty : Ty} (h : ty.isExclusive = true) :
    ty.isByRef = true := by cases ty <;> simp_all [Ty.isExclusive, Ty.isByRef]

/-- Under a secret program counter, the check lets a call write back only into secret cells. -/
private theorem writesOk_secret :
    ∀ {tys : List Ty} {args : List Atom} {ls finals : List LabelTree},
      writesOk true tys args ls finals = .ok () →
        ∀ (i : Nat) (ty : Ty) (l : LabelTree),
          tys[i]? = some ty → ty.isExclusive = true → ls[i]? = some l → l.allSecret = true
  | [], _, _, _, _, _, _, _, ht, _, _ => by simp at ht
  | ty :: tys, a :: as, l :: ls, finals, h, i, t, l', ht, ex, hl => by
    dsimp only [writesOk] at h
    have later {finals} (h : writesOk true tys as ls finals = .ok ()) j (ht' : tys[j]? = some t)
      (hl' : ls[j]? = some l') := writesOk_secret h j t l' ht' ex hl'
    split at h
    · cases finals with
      | nil => cases h
      | cons f rest =>
        simp only at h
        split at h
        · split at h <;> cases h
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hl
            subst ht hl
            exact LabelTree.allSecret_of_le (LabelTree.allSecret_raise f rfl) (by simp_all)
          | succ j => exact later h j ht hl
    · cases i <;>
        first
        | exact later h _ ht hl
        | simp_all
  | _ :: _, [], _, _, h, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _, _, _, _ => by cases h

/-- Evidence that a reference or slice argument variable `idx` corresponds to reference cell `c`
with label `l`. This is proof-only evidence. -/
public structure ArgVarOk (cells : List Cell) (idx : Nat) (l : LabelTree) (c : Cell) : Prop where
  /-- cell `idx` in `cells` is `c` -/
  cell : cells[idx]? = some c
  /-- cell `c` holds a reference or slice -/
  isRef : c.ref = true
  /-- cell `c` has label `l` -/
  labelEq : c.label = l

/-- The label `argLabel` gives a reference or slice variable is its cell's. -/
public theorem argLabel_var {cells : List Cell} {ty : Ty} {idx : Nat} {l : LabelTree}
    (byRef : ty.isByRef = true) (hl : argLabel cells ty (.var idx) = .ok l) :
    ∃ c, ArgVarOk cells idx l c := by
  simp only [argLabel, byRef, ite_true, refLabel] at hl
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
  · cases hl
  cases hr : c.ref
  · simp only [hr, Bool.false_eq_true, ite_false] at hl
    obtain ⟨_, hl₀, _⟩ := bind_eq_ok hl
    cases hl₀
  · simp only [hr, ite_true] at hl
    obtain ⟨l₀, hl₀, hl'⟩ := bind_eq_ok hl
    cases hl₀
    split at hl' <;> cases hl'
    exact ⟨c, ⟨hc, hr, rfl⟩⟩

/-- Query data for a single checked argument atom evaluated in a store. This is data. -/
private structure ArgEvalQuery where
  /-- the target word width -/
  width : Width
  /-- the parameter type -/
  ty : Ty
  /-- the argument atom -/
  atom : Atom
  /-- the checked argument label tree -/
  label : LabelTree
  /-- the evaluated argument value -/
  val : Val

/-- An argument the check accepts for a parameter passed by reference holds a reference or slice
into a cell of the label it gives, and any other argument holds no reference. -/
private theorem Holds.arg {cells : List Cell} {st : State} {q : ArgEvalQuery} (h : Holds cells st)
    (hl : argLabel cells q.ty q.atom = .ok q.label)
    (hv : q.atom.eval q.width st.cells = some q.val) :
    (q.ty.isByRef = true → ∃ path, q.val.target = some path ∧ LiesIn cells path q.label) ∧
      (q.ty.isByRef = false → refFree q.val = true) := by
  by_cases byRef : q.ty.isByRef = true
  · refine ⟨fun _ => ?_, fun e => by simp_all⟩
    cases ha : q.atom with
    | var idx =>
      rw [ha] at hl hv
      obtain ⟨c, av⟩ := argLabel_var byRef hl
      rw [← av.labelEq]
      exact h.copy (a := ⟨idx, c, q.val⟩) ⟨av.cell, av.isRef, hv⟩
    | _ =>
      rw [ha] at hl
      simp [argLabel, byRef, refuse] at hl
  · simp only [argLabel, byRef, Bool.false_eq_true, ite_false] at hl
    exact ⟨fun e => absurd e byRef, fun _ => h.atom_free (q := ⟨q.width, q.atom, q.label⟩) ⟨hl, hv⟩⟩

/-- Data for all evaluated and label-checked arguments of a call. This is data. -/
public structure CallArgsData where
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the store at call entry -/
  st : State
  /-- the target word width -/
  width : Width
  /-- the parameter types -/
  tys : List Ty
  /-- the argument atoms -/
  args : List Atom
  /-- the evaluated argument values -/
  vals : List Val
  /-- the checked argument label trees -/
  labels : List LabelTree

/-- The atom and label tree for a single argument position of a call. This is data. -/
public structure CallArgAt where
  /-- the argument atom at position `i` -/
  atom : Atom
  /-- the checked label tree at position `i` -/
  label : LabelTree

/-- Evidence describing argument `i` of `d` with parameter type `ty` and value `v`. This is
proof-only evidence. -/
public structure CallArgAtOk (d : CallArgsData) (i : Nat) (ty : Ty) (v : Val) (res : CallArgAt) :
    Prop where
  /-- argument `i` in `d.args` is `res.atom` -/
  argEq : d.args[i]? = some res.atom
  /-- `res.atom` evaluates to `v` in `d.st` -/
  evalEq : res.atom.eval d.width d.st.cells = some v
  /-- label `i` in `d.labels` is `res.label` -/
  labelEq : d.labels[i]? = some res.label
  /-- `argLabel` accepts `res.atom` at `ty` with `res.label` -/
  argLabelOk : argLabel d.cells ty res.atom = .ok res.label
  /-- by-reference arguments point into a non-reference cell of label `res.label` -/
  byRef : ty.isByRef = true → ∃ path, v.target = some path ∧ LiesIn d.cells path res.label
  /-- by-value arguments hold no reference -/
  byVal : ty.isByRef = false → refFree v = true

/-- Each argument of a call the check accepts has a label, and points into a cell of that label
when its parameter is passed by reference, or holds no reference when it is not. -/
public theorem Holds.args {d : CallArgsData} (h : Holds d.cells d.st)
    (hvals : d.args.mapM (Atom.eval d.width d.st.cells) = some d.vals)
    (hls : argLabels d.cells d.tys d.args = .ok d.labels) :
    ∀ (i : Nat) (ty : Ty) (v : Val),
      d.tys[i]? = some ty → d.vals[i]? = some v → ∃ res : CallArgAt, CallArgAtOk d i ty v res := by
  intro i ty v hty hv
  obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
  obtain ⟨l, hl, hal⟩ := argLabels_getElem hls i ty a hty ha
  obtain ⟨hr, hv'⟩ := h.arg (q := ⟨d.width, ty, a, l, v⟩) hal hav
  exact ⟨⟨a, l⟩, ⟨ha, hav, hl, hal, hr, hv'⟩⟩

/-- Lists of parameter types, argument values, and passed values for `State.passArgs`. This is
data. -/
public structure PassArgsData where
  /-- the parameter types -/
  tys : List Ty
  /-- the evaluated argument values -/
  vals : List Val
  /-- the values passed across the call boundary -/
  passed : List Val

/-- A store path paired with its label tree. This is data. -/
public structure PathTree where
  /-- the store path -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree

/-- An element of `State.passArgs` together with the parameter position, type, and argument value
that produced it. This is a mix of data fields naming the index, type, and value, and proof-only
fields linking them to `tys`, `vals`, and `State.passArg`. -/
private structure PassArgHit (st : State) (tys : List Ty) (vals : List Val) (w : Val) where
  /-- the parameter position -/
  index : Nat
  /-- the parameter type at `index` -/
  ty : Ty
  /-- the argument value at `index` -/
  val : Val
  /-- `tys[index]?` equals `some ty` -/
  tyEq : tys[index]? = some ty
  /-- `vals[index]?` equals `some val` -/
  valEq : vals[index]? = some val
  /-- passing `val` at `ty` yields `w` -/
  passEq : st.passArg ty val = some w

/-- Every member of `State.passArgs` comes from a matching parameter position `PassArgHit`. -/
private theorem passArgs_hit {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val} {w : Val},
      st.passArgs tys vals = some passed → w ∈ passed → Nonempty (PassArgHit st tys vals w)
  | [], [], _, _, pass, hw => by
    simp only [State.passArgs, Option.some.injEq] at pass
    subst pass
    cases hw
  | ty :: tys, v :: vals, _, w, pass, hw => by
    simp only [State.passArgs] at pass
    split at pass <;> cases pass
    rename_i head rest hhead hrest
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨⟨0, ty, v, rfl, rfl, hhead⟩⟩
    · obtain ⟨hit⟩ := passArgs_hit hrest hw
      exact
        ⟨⟨hit.index + 1, hit.ty, hit.val, by simpa using hit.tyEq, by simpa using hit.valEq,
            hit.passEq⟩⟩
  | [], _ :: _, _, _, pass, _ | _ :: _, [], _, _, pass, _ => by simp [State.passArgs] at pass

/-- The values a call passes hold no reference: a reference or slice argument points into a cell
that holds none, and any other argument holds none. -/
public theorem Holds.passArgs {cells : List Cell} {st : State} {d : PassArgsData}
    (h : Holds cells st)
    (args :
      ∀ (i : Nat) (ty : Ty) (v : Val),
        d.tys[i]? = some ty →
          d.vals[i]? = some v →
          (ty.isByRef = true →
              ∃ target : PathTree,
                v.target = some target.path ∧ LiesIn cells target.path target.tree) ∧
            (ty.isByRef = false → refFree v = true))
    (pass : st.passArgs d.tys d.vals = some d.passed) : ∀ w ∈ d.passed, refFree w = true := by
  intro w hw
  obtain ⟨hit⟩ := passArgs_hit pass hw
  obtain ⟨byRef, byVal⟩ := args hit.index hit.ty hit.val hit.tyEq hit.valEq
  have hpass := hit.passEq
  unfold State.passArg at hpass
  split at hpass
  · rename_i path _ hval
    obtain ⟨target, points, lies⟩ := byRef ‹_›
    rw [hval] at points
    have hp : path = target.path := Option.some.inj points
    rw [hp] at hpass
    exact h.get_free (pr := ⟨target.path, target.tree, w⟩) lies hpass
  · rename_i array start len _ hval
    obtain ⟨target, points, lies⟩ := byRef ‹_›
    rw [hval] at points
    have hp : array = target.path := Option.some.inj points
    rw [hp] at hpass
    split at hpass
    · rename_i elems got
      cases hpass
      have old := h.get_free (pr := ⟨target.path, target.tree, .agg elems⟩) lies got
      simp only [pointsBelow, allPointBelow_iff] at old ⊢
      exact fun x hx => old x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · cases hpass
  · cases hpass
  · have hwEq : hit.val = w := Option.some.inj hpass
    rw [← hwEq]
    exact byVal ‹_›

/-- Data describing a single exclusive argument write-back. This is data. -/
public structure WriteArgSpec where
  /-- the reference or slice argument value -/
  arg : Val
  /-- the reference-free final value written back -/
  final : Val
  /-- the target path pointed to by `arg` -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree

/-- Premises for writing back a single exclusive argument `w` into `cells`. This is proof-only
evidence. -/
public structure WriteArgOk (cells : List Cell) (w : WriteArgSpec) : Prop where
  /-- `w.arg` targets `w.path` -/
  points : w.arg.target = some w.path
  /-- `w.path` lies in a non-reference cell with label `w.tree` -/
  lies : LiesIn cells w.path w.tree
  /-- `w.final` holds no reference -/
  free : refFree w.final = true

/-- Writing back the final value of an exclusive argument that points into a cell that holds no
reference keeps the store, and keeps the public cells when the cell is secret. -/
public theorem Holds.writeArg {cells : List Cell} {st st' : State} {w : WriteArgSpec}
    (h : Holds cells st) (ok : WriteArgOk cells w)
    (written : st.writeArg w.arg w.final = some st') :
    Holds cells st' ∧ (w.tree.allSecret = true → Keeps cells st st') := by
  have points := ok.points
  have lies := ok.lies
  have free := ok.free
  unfold State.writeArg at written
  split at written
  · rename_i path harg
    rw [harg] at points
    have hp : path = w.path := Option.some.inj points
    rw [hp] at written
    exact h.set (w := ⟨w.path, w.tree, w.final⟩) ⟨lies, free⟩ written
  · rename_i array start len elems harg hfin
    rw [harg] at points
    have hp : array = w.path := Option.some.inj points
    rw [hp] at written
    split at written <;> try cases written
    rename_i cur got
    split at written <;> try cases written
    refine h.set (w := ⟨w.path, w.tree, _⟩) ⟨lies, ?_⟩ written
    have old := h.get_free (pr := ⟨w.path, w.tree, .agg cur⟩) lies got
    rw [hfin] at free
    simp only [pointsBelow, allPointBelow_iff, List.mem_append] at old free ⊢
    rintro x ((hx | hx) | hx)
    · exact old x (List.mem_of_mem_take hx)
    · exact free x hx
    · exact old x (List.mem_of_mem_drop hx)
  · cases written

/-- Evidence that an exclusive argument value `v` targets `path` with label `tree`, which is
all-secret whenever `pc = true`. This is proof-only evidence. -/
public structure ExclArgTarget (cells : List Cell) (pc : Bool) (v : Val) (path : Path)
    (tree : LabelTree) : Prop where
  /-- `v` points to `path` -/
  points : v.target = some path
  /-- `path` lies in a non-reference cell with label `tree` -/
  lies : LiesIn cells path tree
  /-- under a secret program counter, `tree` is all-secret -/
  secret : pc = true → tree.allSecret = true

/-- Writing back final values without references through exclusive arguments that point into cells
that hold none keeps the store, and keeps the public cells when, under a secret program counter,
every such cell is secret. -/
public theorem Holds.writeBack {cells : List Cell} {pc : Bool} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      Holds cells st →
        (∀ (i : Nat) (ty : Ty) (v : Val),
          tys[i]? = some ty →
            ty.isExclusive = true →
            vals[i]? = some v → ∃ path tree, ExclArgTarget cells pc v path tree) →
        (∀ f ∈ finals, refFree f = true) →
        st.writeBack tys vals finals = some st' → Holds cells st' ∧ (pc = true → Keeps cells st st')
  | [], [], [], st, _, h, _, _, w => by
    cases w
    exact ⟨h, fun _ => Keeps.refl cells st⟩
  | ty :: tys, v :: vs, finals, st, st', h, args, free, w => by
    simp only [State.writeBack] at w
    have later := fun i t u (ht : tys[i]? = some t) => args (i + 1) t u (by simpa using ht)
    split at w
    · split at w <;> try cases w
      split at w <;> try cases w
      rename_i final _ _ _ hw
      obtain ⟨path, tree, tgt⟩ := args 0 ty v rfl ‹_› rfl
      have one :=
        h.writeArg (w := ⟨v, final, path, tree⟩)
          ⟨tgt.points, tgt.lies, free final (List.mem_cons_self ..)⟩ hw
      have two :=
        Holds.writeBack one.1 (fun i t u ht ex hu => later i t u ht ex (by simpa using hu))
          (fun f hf => free f (List.mem_cons_of_mem _ hf)) w
      exact ⟨two.1, fun e => (one.2 (tgt.secret e)).trans (two.2 e)⟩
    · exact Holds.writeBack h (fun i t u ht ex hu => later i t u ht ex (by simpa using hu)) free w
  | [], [], _ :: _, _, _, _, _, _, w | [], _ :: _, _, _, _, _, _, _, w | _ :: _, [], _, _, _, _, _,
    _, w => by cases w

/-- Call parameters and oracle context for `call_run`. This is data. -/
private structure CallRunSpec where
  /-- the target word width -/
  width : Width
  /-- the oracle used during the call -/
  oracle : Oracle
  /-- the callee, signature, and arguments -/
  head : CallHead

/-- A call the check accepts passes values without references, gets back values without references,
and writes them only into cells that hold none. -/
private theorem call_run {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (spec : CallRunSpec) :
    RunOk scope ⟨spec.width, env spec.oracle, spec.oracle⟩
      (.call spec.head.callee spec.head.sig spec.head.args) := by
  intro ce out st r hsc h holds ev
  subst hsc
  obtain ⟨value, hl, rfl⟩ := checkMode_call (hd := spec.head) h
  obtain ⟨info, ok⟩ :=
    callLabel_ok (s :=
      ⟨ce.scope.labels, ce.cells, ce.pc, spec.head.callee, spec.head.sig, spec.head.args, value⟩) hl
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i vals hvals
  split at ev <;> try cases ev
  rename_i passed hpassed
  split at ev <;> try cases ev
  rename_i result hcall
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  have each :=
    holds.args (d :=
      ⟨ce.cells, st, spec.width, spec.head.sig.params, spec.head.args, vals, info.argTrees⟩) hvals
      ok.argsOk
  have passedFree :=
    holds.passArgs (d := ⟨spec.head.sig.params, vals, passed⟩)
      (fun i ty v hty hv => by
        obtain ⟨res, argOk⟩ := each i ty v hty hv
        exact
          ⟨fun e => by
            obtain ⟨path, points, lies⟩ := argOk.byRef e
            exact ⟨⟨path, res.label⟩, points, lies⟩, argOk.byVal⟩)
      hpassed
  have back : refFree result.result = true ∧ ∀ f ∈ result.finals, refFree f = true := by
    cases hcal : spec.head.callee with
    | fn sym =>
      rw [hcal] at hcall
      exact envOk.refFree sym spec.oracle _ st.world result passedFree hcall
    | externC _
    | syscall _ =>
      rw [hcal] at hcall
      exact
        callExtern_refFree ⟨_, _, spec.head.sig, _, st.world⟩ (by simpa only [Ctx.call] using hcall)
  have written :=
    holds.writeBack (pc := ce.pc)
      (fun i ty v hty ex hv => by
        obtain ⟨res, argOk⟩ := each i ty v hty hv
        obtain ⟨path, points, lies⟩ := argOk.byRef (isByRef_of_isExclusive ex)
        refine ⟨path, res.label, ⟨points, lies, fun e => ?_⟩⟩
        have hwrites := ok.writes
        rw [e] at hwrites
        exact writesOk_secret hwrites i ty res.label hty ex argOk.labelEq)
      back.2 hw
  refine
    ⟨⟨written.1.length, written.1.cell⟩, back.1, fun e =>
      ⟨(written.2 e).length, (written.2 e).same, ?_⟩, nofun⟩
  have quiet := ok.quiet e
  cases hcal : spec.head.callee with
  | fn sym =>
    have hfound := ok.found
    rw [hcal] at hcall hfound quiet
    exact envOk.keeps sym info.own spec.oracle _ st.world result hfound quiet hcall
  | externC _
  | syscall _ =>
    rw [hcal] at quiet
    cases quiet

/-! ## Every term -/

mutual
/-- Every run of a term the check accepts keeps the store's labels, by structural induction on the
term. -/
private theorem runs {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) : (e : Exp) → RunOk scope ⟨width, env o, o⟩ e
  | .atom a => atom_run _ _ a
  | .bin op ty a b => arith_run _ _ _ (.bin op ty a b)
  | .checked op ty a b => arith_run _ _ _ (.checked op ty a b)
  | .un op ty a => arith_run _ _ _ (.un op ty a)
  | .read p => read_run _ _ p
  | .borrow x p => ref_run _ _ _ (.borrow x p)
  | .borrow2 p q => ref_run _ _ _ (.borrow2 p q)
  | .slice x p lo hi => ref_run _ _ _ (.slice x p lo hi)
  | .len p => len_run _ _ p
  | .mk ty args => mk_run _ _ ty args
  | .ctor ty tag a => ctor_run ty tag a
  | .call callee sig args => call_run envOk ⟨width, o, ⟨callee, sig, args⟩⟩
  | .letIn _ bound body => letIn_run (runs envOk width o bound) (runs envOk width o body)
  | .assign _ rhs => assign_run (runs envOk width o rhs)
  | .seq first second => seq_run (runs envOk width o first) (runs envOk width o second)
  | .ite _ t f => ite_run (runs envOk width o t) (runs envOk width o f)
  | .matchEnum _ arms => matchEnum_run (armsRuns envOk width o arms)
  | .switch a cs arms dflt =>
    switch_run (sw := ⟨⟨a, cs⟩, arms, dflt⟩) (armsRuns envOk width o arms) (runs envOk width o dflt)
  | .loop ty lo hi limit body => loop_run (hd := ⟨ty, lo, hi, limit⟩) (runs envOk width o body)
  | .brk => exit_run _ _ _ (.inl rfl)
  | .cont => exit_run _ _ _ (.inr rfl)
  | .ret a => ret_run _ _ a
/-- Every run of an arm of a list the check accepts keeps the store's labels. -/
private theorem armsRuns {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) : (arms : ExpList) → ArmsRunOk scope ⟨width, env o, o⟩ arms
  | .nil => fun ce out k st r hsc h holds ev => by cases ev
  | .cons e es => cons_run (runs envOk width o e) (armsRuns envOk width o es)
end

/-- Execution inputs and outcome for `runMode`. This is data. -/
public structure RunSite where
  /-- the target word width -/
  width : Width
  /-- the oracle used during the run -/
  oracle : Oracle
  /-- the checking environment -/
  ce : CheckEnv
  /-- the expression being evaluated -/
  exp : Exp
  /-- the checked outcome of `exp` -/
  out : Out
  /-- the starting store -/
  st : State
  /-- the evaluation outcome -/
  res : Outcome

/-- In an environment whose functions meet `EnvLabelled`, a run of a term that Core's label check
accepts, from a store that holds what the labels `s.ce.cells` say, ends in a store that holds what
they say and with a value without references. -/
public theorem runMode {env : Oracle → Env} {s : RunSite}
    (envOk : EnvLabelled s.ce.scope.labels env) (checked : s.ce.check s.exp = .ok s.out)
    (holds : Holds s.ce.cells s.st)
    (ev : s.exp.eval ⟨s.width, env s.oracle, s.oracle⟩ s.st = some s.res) :
    Ran ⟨s.ce.cells, s.ce.pc, s.out⟩ s.st s.res :=
  runs envOk s.width s.oracle s.exp s.ce s.out s.st s.res rfl checked holds ev

end Millipede.LabelSound
