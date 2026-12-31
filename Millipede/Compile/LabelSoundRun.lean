module

public import Millipede.Compile.LabelSoundState
public import Millipede.Compile.BorrowSoundCall
import Millipede.Core.SemProofs

/-!
# Single-run confinement of Core's label check

A run of a term that Core's label check accepts keeps `Holds` on its store and produces
reference-free values. Under a secret program counter it also changes no public cell, no reference
or slice cell, and no world event, and leaves its block early only when the check's outcome allows
it. `runMode` proves this via `Core.Exp.eval_hoare` and `Core.Exp.iterate_inv`.

This module also provides `checkMode` inversion lemmas, `checkMode_bounded` and `exit_result`,
single-run write-back preservation (`Holds.set`, `RefsKept.of_set`, `Holds.writeArg`), reference
binding soundness (`refBound_run`), and call argument soundness (`Holds.args`, `Holds.passArgs`).
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (bind_eq_ok refFree pointsBelow allPointBelow_iff get_refFree
  held_set_sublist held_of_refFree pointsBelow_of_held mapM_getElem? callExtern_refFree)

/-! ## Checking environment and `checkMode` inversions -/

/-- Unwrapping `unbind` on an `.ok` result recovers the underlying `.ok` result. -/
public theorem unbind_ok {α : Type} {r : Result α} {a : α} (h : unbind r = .ok a) : r = .ok a := by
  unfold unbind at h
  split at h <;> simp_all [refuse]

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

/-- Evaluates `checkMode` in checking environment `ce`. -/
public abbrev CheckEnv.check (ce : CheckEnv) (e : Exp) : Result Out :=
  checkMode ce.scope ce.cells ce.mode ce.pc e

/-- Evaluates `checkArmsMode` in checking environment `ce`. -/
public abbrev CheckEnv.checkArms (ce : CheckEnv) (arms : ExpList) : Result Out :=
  checkArmsMode ce.scope ce.cells ce.mode ce.pc arms

/-- Raises the program counter in `ce` by `flag`. -/
public abbrev CheckEnv.raise (ce : CheckEnv) (flag : Bool) : CheckEnv :=
  { ce with pc := ce.pc || flag }

/-- Adds one cell and fixed-length flag onto `ce`. -/
public abbrev CheckEnv.push (ce : CheckEnv) (c : Cell) (b : Bool) : CheckEnv :=
  { ce with
    cells := c :: ce.cells, mode := pushMode ce.mode b }

/-- Builds the nested checking environment at program counter `innerPc` with a fresh value cell. -/
public abbrev CheckEnv.enter (ce : CheckEnv) (innerPc : Bool) : CheckEnv :=
  ⟨ce.scope, ⟨.leaf innerPc, false⟩ :: ce.cells, pushMode ce.mode false, innerPc⟩

/-- Evidence unpacked from `ce.check (.seq first second) = .ok out`. This is proof-only evidence. -/
public structure SeqOk (ce : CheckEnv) (first second : Exp) (out a b : Out) : Prop where
  /-- `first` checks to `a` -/
  firstOk : ce.check first = .ok a
  /-- `second` checks to `b` under the raised program counter -/
  secondOk : (ce.raise a.exit).check second = .ok b
  /-- the sequence outcome equals the combined outcome -/
  outEq : out = .at ce.pc b.tree (a.exit || b.exit)

/-- Inversion lemma for `checkMode` on `.seq`. -/
public theorem checkMode_seq {ce : CheckEnv} {first second : Exp} {out : Out}
    (h : ce.check (.seq first second) = .ok out) : ∃ a b, SeqOk ce first second out a b := by
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  exact ⟨a, b, ⟨ha, hb, (Except.ok.inj h).symm⟩⟩

/-- Unpacking `retryBody` for any body checker `f` yields a raised label tree accepting `f`. -/
public theorem retryBody_mono {f : LabelTree → Result Out} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody f n t = .ok o →
        ∃ t',
          (∀ v₁ v₂, Noninterference.ValAgree t v₁ v₂ → Noninterference.ValAgree t' v₁ v₂) ∧
            f t' = .ok o
  | 0, t, _, h => ⟨t, fun _ _ h => h, unbind_ok h⟩
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    rcases hbody : f t with err | _ <;> simp only [hbody] at h
    · cases err with
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only at h
          split at h
          · cases h
          · obtain ⟨t', hmono, hres⟩ := retryBody_mono h
            exact
              ⟨t', fun _ _ hv => hmono _ _ (ValAgree.mono (LabelTree.le_raiseAt t sel need) hv),
                hres⟩
        | succ _ => simp [unbind] at h
      | refuse _ => simp [unbind] at h
    · cases unbind_ok h
      exact ⟨t, fun _ _ h => h, hbody⟩

/-- Evidence for the value-binding branch of a checked `.letIn`. This is proof-only evidence. -/
public structure LetInValOk (ce : CheckEnv) (ty : Ty) (bound body : Exp) (out b o : Out)
    (t : LabelTree) : Prop where
  /-- `bound` is not a reference-binding form -/
  notRef : refBound ce.cells bound = none
  /-- `bound` checks to `b` -/
  boundOk : ce.check bound = .ok b
  /-- agreement at `b.tree` implies agreement at `t` -/
  raised : ∀ v₁ v₂, Noninterference.ValAgree b.tree v₁ v₂ → Noninterference.ValAgree t v₁ v₂
  /-- `body` checks to `o` with `t` pushed -/
  bodyOk : ((ce.raise b.exit).push ⟨t, false⟩ ty.isArr).check body = .ok o
  /-- the whole `letIn` outcome combines `b` and `o` -/
  outEq : out = .at ce.pc o.tree (b.exit || o.exit)

/-- Classification of a checked `.letIn` into its reference-binding and value-binding branches.
This is proof-only evidence. -/
public inductive LetInChecked (ce : CheckEnv) (ty : Ty) (bound body : Exp) (out : Out) : Prop where
  /-- reference-binding `let`: `bound` passes `refBound` and `body` checks with the new cell -/
  |
  byRef (cell : Cell) (direct : Option (Nat × List Nat))
    (refOk : refBound ce.cells bound = some (.ok (cell, direct)))
    (bodyOk : (ce.push cell (refBoundMode ce.cells ce.mode bound)).check body = .ok out)
  /-- value-binding `let`: `bound` and `body` check via `LetInValOk` -/
  | byVal (b o : Out) (t : LabelTree) (ok : LetInValOk ce ty bound body out b o t)

/-- Inversion lemma for `checkMode` on `.letIn`. -/
public theorem checkMode_letIn {ce : CheckEnv} {ty : Ty} {bound body : Exp} {out : Out}
    (h : ce.check (.letIn ty bound body) = .ok out) : LetInChecked ce ty bound body out := by
  simp only [CheckEnv.check, checkMode] at h
  split at h
  · rename_i label hl
    obtain ⟨cd, hlabel, h⟩ := bind_eq_ok h
    refine .byRef cd.1 cd.2 (by rw [hl, hlabel]) ?_
    split at h
    · cases h
    · exact unbind_ok h
  · rename_i hl
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨t, hmono, hbody⟩ := retryBody_mono ho
    exact .byVal b o t ⟨hl, hb, hmono, hbody, (Except.ok.inj h).symm⟩

/-- Evidence unpacked from `ce.check (.assign p rhs) = .ok out`. This is proof-only evidence. -/
public structure AssignOk (ce : CheckEnv) (p : Place) (rhs : Exp) (out r : Out) (l : PlaceLabel) :
    Prop where
  /-- `rhs` checks to `r` -/
  rhsOk : ce.check rhs = .ok r
  /-- `placeLabel` accepts `p` with `l` -/
  placeOk : placeLabel ce.cells p = .ok l
  /-- the raised right-hand-side label flows into `l.tree` -/
  flows : LabelTree.le (r.tree.raise l.index) l.tree = true
  /-- the assignment outcome has public unit tree and `rhs`'s exit flag -/
  outEq : out = .at ce.pc (.leaf false) r.exit

/-- Inversion lemma for `checkMode` on `.assign`. -/
public theorem checkMode_assign {ce : CheckEnv} {p : Place} {rhs : Exp} {out : Out}
    (h : ce.check (.assign p rhs) = .ok out) : ∃ r l, AssignOk ce p rhs out r l := by
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  split at h
  · split at h <;> cases h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨r, l, ⟨hr, hl, by simp_all, h.symm⟩⟩

/-- Evidence unpacked from `ce.check (.ite c t e) = .ok out`. This is proof-only evidence. -/
public structure IteOk (ce : CheckEnv) (c : Atom) (t e : Exp) (out : Out) (outs : Pair Out)
    (lc : LabelTree) : Prop where
  /-- `atomLabel` accepts `c` with `lc` -/
  condOk : atomLabel ce.cells c = .ok lc
  /-- the `then` branch checks under the raised program counter -/
  thenOk : (ce.raise lc.isSecret).check t = .ok outs.left
  /-- the `else` branch checks under the raised program counter -/
  elseOk : (ce.raise lc.isSecret).check e = .ok outs.right
  /-- the conditional outcome joins both branches raised by `lc.isSecret` -/
  outEq :
    out =
      .at ce.pc ((outs.left.tree.join outs.right.tree).raise lc.isSecret)
        (outs.left.exit || outs.right.exit)

/-- Inversion lemma for `checkMode` on `.ite`. -/
public theorem checkMode_ite {ce : CheckEnv} {c : Atom} {t e : Exp} {out : Out}
    (h : ce.check (.ite c t e) = .ok out) : ∃ lc outs, IteOk ce c t e out outs lc := by
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨lct, hc, h⟩ := bind_eq_ok h
  obtain ⟨ot, ht, h⟩ := bind_eq_ok h
  obtain ⟨oe, he, h⟩ := bind_eq_ok h
  exact ⟨lct, ⟨ot, oe⟩, ⟨hc, ht, he, (Except.ok.inj h).symm⟩⟩

/-- Evidence unpacked from `ce.check (.matchEnum p arms) = .ok out`. This is proof-only
evidence. -/
public structure MatchOk (ce : CheckEnv) (p : Place) (arms : ExpList) (out o : Out)
    (l : PlaceLabel) : Prop where
  /-- `placeLabel` accepts `p` with `l` -/
  scrutOk : placeLabel ce.cells p = .ok l
  /-- `arms` checks with the payload cell pushed under the raised program counter -/
  armsOk : (ce.enter (ce.pc || l.tree.isSecret || l.index)).checkArms arms = .ok o
  /-- the match outcome raises `o.tree` by the inner program counter -/
  outEq : out = .at ce.pc (o.tree.raise (ce.pc || l.tree.isSecret || l.index)) o.exit

/-- Inversion lemma for `checkMode` on `.matchEnum`. -/
public theorem checkMode_matchEnum {ce : CheckEnv} {p : Place} {arms : ExpList} {out : Out}
    (h : ce.check (.matchEnum p arms) = .ok out) : ∃ l o, MatchOk ce p arms out o l := by
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  exact ⟨l, o, ⟨hl, unbind_ok ho, (Except.ok.inj h).symm⟩⟩

/-- Evidence unpacked from `ce.check (.switch hd.scrut hd.cases arms dflt) = .ok out`. This is
proof-only evidence. -/
public structure SwitchOk (ce : CheckEnv) (hd : TypeSound.SwitchHead) (arms : ExpList) (dflt : Exp)
    (out : Out) (outs : Pair Out) (la : LabelTree) : Prop where
  /-- `atomLabel` accepts `hd.scrut` with `la` -/
  scrutOk : atomLabel ce.cells hd.scrut = .ok la
  /-- `arms` checks under the raised program counter -/
  armsOk : (ce.raise la.isSecret).checkArms arms = .ok outs.left
  /-- `dflt` checks under the raised program counter -/
  dfltOk : (ce.raise la.isSecret).check dflt = .ok outs.right
  /-- the switch outcome joins `arms` and `dflt` raised by `la.isSecret` -/
  outEq :
    out =
      .at ce.pc ((outs.left.tree.join outs.right.tree).raise la.isSecret)
        (outs.left.exit || outs.right.exit)

/-- Inversion lemma for `checkMode` on `.switch`. -/
public theorem checkMode_switch {ce : CheckEnv} {hd : TypeSound.SwitchHead} {arms : ExpList}
    {dflt : Exp} {out : Out} (h : ce.check (.switch hd.scrut hd.cases arms dflt) = .ok out) :
    ∃ la outs, SwitchOk ce hd arms dflt out outs la := by
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨lat, ha, h⟩ := bind_eq_ok h
  obtain ⟨oa, hoa, h⟩ := bind_eq_ok h
  obtain ⟨od, hod, h⟩ := bind_eq_ok h
  exact ⟨lat, ⟨oa, od⟩, ⟨ha, hoa, hod, (Except.ok.inj h).symm⟩⟩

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

/-- Exit-branch evidence for a checked `.loop` expression. This is proof-only evidence. -/
public inductive LoopExitBranch (ce : CheckEnv) (body : Exp) (out bodyOut : Out)
    (bounds : Pair LabelTree) : Prop where
  /-- the loop returns `bodyOut.exit` and never exits under a public inner counter -/
  |
  quiet (outEq : out = .at ce.pc (.leaf false) bodyOut.exit)
    (noExit :
      (ce.pc || bounds.left.isSecret || bounds.right.isSecret) = false → bodyOut.exit = false)
  /-- the inner counter is public and the body was re-checked under a secret counter -/
  |
  recheck (o' : Out) (innerFalse : (ce.pc || bounds.left.isSecret || bounds.right.isSecret) = false)
    (bodyExit : bodyOut.exit = true) (rechecked : (ce.enter true).check body = .ok o')
    (outEq : out = .at ce.pc (.leaf false) o'.exit)

/-- Evidence unpacked from a checked `loop`. This is proof-only evidence. -/
public structure LoopOk (ce : CheckEnv) (hd : LoopHead) (body : Exp) (out bodyOut : Out)
    (bounds : Pair LabelTree) : Prop where
  /-- `atomLabel` accepts `hd.lo` with `bounds.left` -/
  loOk : atomLabel ce.cells hd.lo = .ok bounds.left
  /-- `atomLabel` accepts `hd.hi` with `bounds.right` -/
  hiOk : atomLabel ce.cells hd.hi = .ok bounds.right
  /-- `body` checks under the inner program counter with the counter cell pushed -/
  bodyOk :
    (ce.enter (ce.pc || bounds.left.isSecret || bounds.right.isSecret)).check body = .ok bodyOut
  /-- either the body never exits early under a public inner counter or it was re-checked under a
  secret counter -/
  exitBranch : LoopExitBranch ce body out bodyOut bounds

/-- Inversion lemma for `checkMode` on `.loop`. -/
public theorem checkMode_loop {ce : CheckEnv} {hd : LoopHead} {body : Exp} {out : Out}
    (h : ce.check (.loop hd.ty hd.lo hd.hi hd.limit body) = .ok out) :
    ∃ bounds o, LoopOk ce hd body out o bounds := by
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨llo, hll, h⟩ := bind_eq_ok h
  obtain ⟨lhi, hlh, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o', ho', h⟩ := bind_eq_ok h
    exact
      ⟨⟨llo, lhi⟩, o,
        ⟨hll, hlh, unbind_ok ho,
          .recheck o' (by simp_all) (by simp_all) (unbind_ok ho') (Except.ok.inj h).symm⟩⟩
  · exact
      ⟨⟨llo, lhi⟩, o,
        ⟨hll, hlh, unbind_ok ho,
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
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨value, hv, h⟩ := bind_eq_ok h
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
  simp only [CheckEnv.check, checkMode] at h
  obtain ⟨la, ha, h⟩ := bind_eq_ok h
  split at h
  · cases h
  · exact ⟨la, ⟨ha, by simp_all, (Except.ok.inj h).symm⟩⟩

/-- Inversion lemma for `checkMode` on `.brk` and `.cont`. -/
public theorem checkMode_exit {ce : CheckEnv} {e : Exp} {out : Out} (leaves : e = .brk ∨ e = .cont)
    (h : ce.check e = .ok out) :
    (ce.pc = true → ce.scope.result.allSecret = true) ∧ out = .at ce.pc (.leaf false) ce.pc := by
  rcases leaves with rfl | rfl <;> simp only [CheckEnv.check, checkMode] at h <;>
    obtain ⟨u, hu, h⟩ := bind_eq_ok h <;>
    simp only [exitOk] at hu <;>
    split at hu
  all_goals try simp [refuse] at hu
  all_goals exact ⟨fun e => by simp_all, (Except.ok.inj h).symm⟩

/-- Evidence unpacked from `ce.checkArms (.cons e es) = .ok out`. This is proof-only evidence. -/
private structure ConsOk (ce : CheckEnv) (e : Exp) (es : ExpList) (out o os : Out) : Prop where
  /-- the head arm checks to `o` -/
  headOk : ce.check e = .ok o
  /-- the tail arms check to `os` -/
  tailOk : ce.checkArms es = .ok os
  /-- the combined outcome joins `o` and `os` -/
  outEq : out = ⟨o.tree.join os.tree, o.exit || os.exit⟩

/-- Inversion lemma for `checkArmsMode` on `.cons`. -/
private theorem checkArmsMode_cons {ce : CheckEnv} {e : Exp} {es : ExpList} {out : Out}
    (h : ce.checkArms (.cons e es) = .ok out) : ∃ o os, ConsOk ce e es out o os := by
  simp only [CheckEnv.checkArms, checkArmsMode] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨os, hos, h⟩ := bind_eq_ok h
  exact ⟨o, os, ⟨ho, hos, (Except.ok.inj h).symm⟩⟩

/-- An arm lookup at index `idx` inside an expression list `arms`. This is data. -/
public structure ArmSite where
  /-- the arm list -/
  arms : ExpList
  /-- the zero-based arm index -/
  idx : Nat
  /-- the arm expression at `idx` -/
  arm : Exp

/-- Evidence that an arm at index `k` checks to `o` whose agreement and exit flow into `out`. This
is proof-only evidence. -/
public structure ArmCheckedAt (ce : CheckEnv) (arm : Exp) (out o : Out) : Prop where
  /-- `arm` checks to `o` -/
  armOk : ce.check arm = .ok o
  /-- agreement at `o.tree` implies agreement at `out.tree` -/
  agree : ∀ v₁ v₂, Noninterference.ValAgree o.tree v₁ v₂ → Noninterference.ValAgree out.tree v₁ v₂
  /-- an early exit of `arm` implies an early exit of `out` -/
  exitImp : o.exit = true → out.exit = true

/-- Extracting arm `s.idx` from a checked `ExpList` yields a checked arm whose outcome flows into
`out`, proved by structural induction on `s.arms` using `LabelTree.le_join_left` and
`LabelTree.le_join_right`. -/
public theorem checkArmsMode_armAt {ce : CheckEnv} {s : ArmSite} {out : Out}
    (h : ce.checkArms s.arms = .ok out) (hat : s.arms.armAt s.idx = some s.arm) :
    ∃ o, ArmCheckedAt ce s.arm out o := by
  rcases s with ⟨arms, k, arm⟩
  induction k generalizing arms out with
  | zero =>
    cases arms with
    | nil => cases hat
    | cons hd tl =>
      obtain rfl : hd = arm := Option.some.inj hat
      obtain ⟨o, os, ok⟩ := checkArmsMode_cons h
      rw [ok.outEq]
      exact
        ⟨o,
          ⟨ok.headOk, fun _ _ hv => ValAgree.mono (LabelTree.le_join_left o.tree os.tree) hv,
            fun e => by simp [e]⟩⟩
  | succ k ih =>
    cases arms with
    | nil => cases hat
    | cons hd tl =>
      obtain ⟨o, os, ok⟩ := checkArmsMode_cons h
      obtain ⟨oa, aok⟩ := ih tl ok.tailOk hat
      rw [ok.outEq]
      exact
        ⟨oa,
          ⟨aok.armOk, fun v₁ v₂ hv =>
            ValAgree.mono (LabelTree.le_join_right o.tree os.tree) (aok.agree v₁ v₂ hv), fun e => by
            simp [aok.exitImp e]⟩⟩

/-- When `arms.armAt k = some arm`, evaluating arm `k` equals evaluating `arm`, proved by structural
induction on `arms`. -/
public theorem armAt_evalArm {ctx : Ctx} {st : State} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm → arms.evalArm ctx k st = arm.eval ctx st
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by
    cases h
    rfl
  | .cons _ tail, k + 1, _, h => armAt_evalArm (arms := tail) (k := k) h

/-- When `arms.armAt k = some arm`, the visits of arm `k` equal the visits of `arm`, proved by
structural induction on `arms`. -/
public theorem armAt_visitArm {ctx : Ctx} {st : State} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm →
        Borrow.NoAlias.visitArm ctx arms k st = Borrow.NoAlias.visits ctx arm st
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by
    cases h
    rfl
  | .cons _ tail, k + 1, _, h => armAt_visitArm (arms := tail) (k := k) h

/-- Every call site inside arm `k` of `arms` appears in `Lower.callSites.armSites arms`, proved by
structural induction on `arms`. -/
public theorem armAt_callSites :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm → ∀ s ∈ Lower.callSites arm, s ∈ Lower.callSites.armSites arms
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by
    cases h
    exact fun _ m => List.mem_append_left _ m
  | .cons _ tail, k + 1, _, h => fun s m =>
    List.mem_append_right _ (armAt_callSites (arms := tail) (k := k) h s m)

/-! ## Labels the check gives -/

/-- Invariants the check gives any term it accepts, requiring the value label to be at least the
program counter and any early exit under a secret program counter to have a secret result. This is
a `Prop`. -/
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

/-- Helper for the `.loop` branch of `checkMode_bounded`. -/
private theorem bounded_of_loop {ce : CheckEnv} {hd : LoopHead} {body : Exp}
    (ih : ∀ (ce' : CheckEnv) (o' : Out), ce'.check body = .ok o' → Bounded ce'.scope ce'.pc o') :
    ∀ {out o : Out} {bounds : Pair LabelTree},
      LoopOk ce hd body out o bounds → Bounded ce.scope ce.pc out := by
  intro out o bounds ok
  cases ok.exitBranch with
  | quiet outEq _ =>
    rw [outEq]
    exact Bounded.at (ih _ _ ok.bodyOk).exit
  | recheck _ _ _ rechecked outEq =>
    rw [outEq]
    exact Bounded.at (ih _ _ rechecked).exit

/-- Helper for the `.letIn` branch of `checkMode_bounded`. -/
private theorem bounded_of_letIn {ce : CheckEnv} {ty : Ty} {bound body : Exp}
    (ihB : ∀ o : Out, ce.check bound = .ok o → Bounded ce.scope ce.pc o)
    (ihBody : ∀ (ce' : CheckEnv) (o : Out), ce'.check body = .ok o → Bounded ce'.scope ce'.pc o) :
    ∀ {out : Out}, LetInChecked ce ty bound body out → Bounded ce.scope ce.pc out := by
  intro out h
  cases h with
  | byRef cell _ _ bodyOk =>
    exact ihBody (ce.push cell (refBoundMode ce.cells ce.mode bound)) out bodyOk
  | byVal _ _ _ ok =>
    rw [ok.outEq]
    exact Bounded.at (exit_or (ihB _ ok.boundOk).exit (ihBody _ _ ok.bodyOk).exit)

mutual
/-- Every expression accepted by `checkMode` satisfies `Bounded`. -/
public theorem checkMode_bounded :
    ∀ (e : Exp) (ce : CheckEnv) (out : Out), ce.check e = .ok out → Bounded ce.scope ce.pc out
  | .borrow .., _, _, h | .borrow2 .., _, _, h | .slice .., _, _, h => by
    simp only [CheckEnv.check, checkMode] at h
    cases h
  | .atom _, _, _, h | .bin .., _, _, h | .checked .., _, _, h | .un .., _, _, h | .read _, _, _,
    h | .len _, _, _, h | .mk .., _, _, h | .ctor .., _, _, h => by
    simp only [CheckEnv.check, checkMode] at h
    repeat obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases h
    exact Bounded.at nofun
  | .call callee sig args, _, _, h => by
    obtain ⟨_, -, rfl⟩ := checkMode_call (hd := ⟨callee, sig, args⟩) h
    exact Bounded.at nofun
  | .letIn _ bound body, ce, _, h =>
    bounded_of_letIn (checkMode_bounded bound ce) (checkMode_bounded body) (checkMode_letIn h)
  | .assign _ rhs, _, _, h => by
    obtain ⟨_, _, ok⟩ := checkMode_assign h
    rw [ok.outEq]
    exact Bounded.at (checkMode_bounded rhs _ _ ok.rhsOk).exit
  | .seq first second, _, _, h => by
    obtain ⟨_, _, ok⟩ := checkMode_seq h
    rw [ok.outEq]
    exact
      Bounded.at
        (exit_or (checkMode_bounded first _ _ ok.firstOk).exit
          (checkMode_bounded second _ _ ok.secondOk).exit)
  | .ite _ t f, _, _, h => by
    obtain ⟨_, _, ok⟩ := checkMode_ite h
    rw [ok.outEq]
    exact
      Bounded.at
        (exit_or (checkMode_bounded t _ _ ok.thenOk).exit (checkMode_bounded f _ _ ok.elseOk).exit)
  | .matchEnum _ arms, _, _, h => by
    obtain ⟨_, _, ok⟩ := checkMode_matchEnum h
    rw [ok.outEq]
    exact Bounded.at (checkArmsMode_bounded arms _ _ ok.armsOk).exit
  | .switch a cs arms dflt, _, _, h => by
    obtain ⟨_, _, ok⟩ := checkMode_switch (hd := ⟨a, cs⟩) h
    rw [ok.outEq]
    exact
      Bounded.at
        (exit_or (checkArmsMode_bounded arms _ _ ok.armsOk).exit
          (checkMode_bounded dflt _ _ ok.dfltOk).exit)
  | .loop ty lo hi limit body, _, _, h => by
    obtain ⟨_, _, ok⟩ := checkMode_loop (hd := ⟨ty, lo, hi, limit⟩) h
    exact bounded_of_loop (checkMode_bounded body) ok
  | .brk, _, _, h | .cont, _, _, h => by
    obtain ⟨ok, rfl⟩ := checkMode_exit (by simp) h
    exact Bounded.at ok
  | .ret _, _, _, h => by
    obtain ⟨la, ok⟩ := checkMode_ret h
    rw [ok.outEq]
    exact Bounded.at fun e => LabelTree.allSecret_of_le (LabelTree.allSecret_raise la e) ok.flows
/-- Every arm list accepted by `checkArmsMode` satisfies `Bounded`. -/
private theorem checkArmsMode_bounded :
    ∀ (arms : ExpList) (ce : CheckEnv) (out : Out),
      ce.checkArms arms = .ok out → Bounded ce.scope ce.pc out
  | .nil, _, _, h => by
    simp only [CheckEnv.checkArms, checkArmsMode] at h
    cases h
    exact Bounded.at nofun
  | .cons e es, _, _, h => by
    obtain ⟨o, os, ok⟩ := checkArmsMode_cons h
    rw [ok.outEq]
    have one := checkMode_bounded e _ _ ok.headOk
    have rest := checkArmsMode_bounded es _ _ ok.tailOk
    exact
      ⟨fun e => LabelTree.allSecret_join_left (one.value e), exit_or one.exit rest.exit, fun e =>
        (Bool.or_eq_true .. |>.mp e).elim
          (fun h1 => LabelTree.allSecret_join_left (one.exitValue h1))
          (fun h2 => LabelTree.allSecret_join_right (rest.exitValue h2))⟩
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

/-- A run of a part of a term, from a state the run of the whole reached under a program counter
at most the part's, is a run of the whole when the part's early exits are the whole's. -/
public theorem Ran.sub {outer inner : RanEnv} {st st' : State} {r : Outcome}
    (ran : Ran inner st' r) :
    inner.cells = outer.cells →
      (outer.pc = true → Keeps outer.cells st st') →
      (outer.pc = true → inner.pc = true) →
      (outer.pc = true → inner.out.exit = true → outer.out.exit = true) → Ran outer st r := by
  intro sameCells keeps raised exit
  refine ⟨?_, ran.free, fun e => ?_, fun e early => exit e (ran.exit (raised e) early)⟩
  · rw [← sameCells]
    exact ran.holds
  · have hk := ran.keeps (raised e)
    rw [sameCells] at hk
    exact (keeps e).trans hk

/-- Specialises `Ran.sub` to a single tick from `st` to `st.tick`. -/
private theorem Ran.subTick {outer inner : RanEnv} {st : State} {r : Outcome}
    (ran : Ran inner st.tick r) :
    inner.cells = outer.cells →
      (outer.pc = true → inner.pc = true) →
      (outer.pc = true → inner.out.exit = true → outer.out.exit = true) → Ran outer st r :=
  fun sc raised exit => ran.sub sc (fun _ => Keeps.tick outer.cells st) raised exit

/-- A run in the scope of one more cell is a run outside it once the cell is gone. -/
public theorem Ran.pop {re : RanEnv} {c : Cell} {st : State} {v : Val} {r : Outcome}
    (ran : Ran { re with cells := c :: re.cells } (st.push v) r) : Ran re st r.pop :=
  ⟨ran.holds.pop, ran.free, fun e => (ran.keeps e).push, ran.exit⟩

/-! ## Writes -/

/-- Writing a value without references into a cell that holds no reference keeps what the store
holds, and changes only that cell, so a write into a secret cell keeps the public cells, the
reference cells, and the world. -/
public theorem Holds.set {cells : List Cell} {st st' : State} (h : Holds cells st) :
    ∀ {path : Path} {tree : LabelTree} {v : Val},
      LiesIn cells path tree →
        refFree v = true →
        st.set path v = some st' →
        Holds cells st' ∧ (tree.allSecret = true → Keeps cells st st') := by
  intro path tree v lies free set
  unfold State.set at set
  split at set <;> try cases set
  rename_i cell hcell
  split at set <;> cases set
  rename_i cell' hset
  obtain ⟨targetCell, at_⟩ := lies
  have lt : path.root < st.cells.length := by
    rw [h.length]
    exact at_.rootLt
  have label' : cells[st.cells.length - 1 - path.root]? = some targetCell := by
    rw [h.length]
    exact at_.cell
  rw [cellAt_eq lt] at hcell
  have hself :
    (st.cells.set (st.cells.length - 1 - path.root) cell')[st.cells.length - 1 - path.root]? =
      some cell' :=
    List.getElem?_set_self (by omega)
  have new : refFree cell' = true :=
    pointsBelow_of_held fun x hx => by
      simpa [held_of_refFree _ ((h.cell _ _ _ label' hcell).1 at_.noRef)] using
        (held_set_sublist free hset).subset hx
  refine
      ⟨⟨by simp [h.length], fun idx c w' hc hw => ?_⟩, fun s =>
        ⟨by simp [h.length], fun idx c hc => ⟨fun hr => ?_, fun nr v₁ v₂ h₁ h₂ => ?_⟩, rfl⟩⟩ <;>
    by_cases same : st.cells.length - 1 - path.root = idx
  · subst same
    simp only [label', hself, Option.some.injEq] at hc hw
    subst hc hw
    exact ⟨fun _ => new, fun r => absurd at_.noRef (by simp [r])⟩
  · exact h.cell idx c w' hc (by simpa [List.getElem?_set_ne same] using hw)
  · subst same
    rw [label', Option.some.injEq] at hc
    subst hc
    exact absurd at_.noRef (by simp [hr])
  · exact List.getElem?_set_ne same
  · subst same
    simp only [label', hself, hcell, Option.some.injEq] at hc h₁ h₂
    subst hc h₁ h₂
    exact ValAgree.set_secret (by rwa [at_.labelEq]) hset
  · rw [List.getElem?_set_ne same, h₁] at h₂
    cases h₂
    exact ValAgree.refl c.label _

/-- Writing to a path that lies in a non-reference cell leaves every reference cell unchanged. -/
public theorem RefsKept.of_set {cells : List Cell} {st st' : State} (h : Holds cells st) :
    ∀ {path : Path} {tree : LabelTree} {v : Val},
      LiesIn cells path tree → st.set path v = some st' → RefsKept cells st st' := by
  intro path tree v ⟨targetCell, at_⟩ hs idx c hc hr
  unfold State.set at hs
  split at hs <;> try cases hs
  split at hs <;> cases hs
  refine List.getElem?_set_ne fun eq => ?_
  rw [h.length] at eq
  subst eq
  rw [at_.cell] at hc
  cases hc
  simp [at_.noRef] at hr

/-! ## References bound by `let` -/

/-- A cell bound to a reference or slice into an older cell that holds no reference and has the
new cell's label holds what its label says. -/
public theorem CellOk.top {cells : List Cell} {cell : Cell} {v : Val} (ref : cell.ref = true)
    (ok : ∃ path, v.target = some path ∧ LiesIn cells path cell.label) :
    CellOk (cell :: cells) 0 cell v := by
  obtain ⟨path, points, lies⟩ := ok
  obtain ⟨targetCell, at_⟩ := lies
  refine
    ⟨fun e => by simp_all, fun _ =>
      ⟨⟨path, targetCell⟩,
        ⟨points, by
          have := at_.rootLt
          simp
          omega, by
          rw [level_push at_.rootLt]
          exact at_.cell, at_.noRef, at_.labelEq⟩⟩⟩

/-- A place the check accepts as an array or slice resolves into a cell of the label it gives,
or holds a slice into one. -/
public theorem Holds.view {cells : List Cell} {st : State} {q : PlaceQuery} (h : Holds cells st) :
    ∀ {v : Val},
      viewPlace cells q.place = .ok q.label →
        q.place.resolve q.width st = some q.path →
        st.get q.path = some v →
        (∀ elems, v = .agg elems → LiesIn cells q.path q.label.tree) ∧
          (∀ array start len, v = .slice array start len → LiesIn cells array q.label.tree) := by
  intro v hl hr got
  cases hp : q.place with
  | var idx =>
    rw [hp] at hl hr
    simp only [Place.resolve] at hr
    split at hr <;> try simp only [reduceCtorEq] at hr
    rw [← Option.some.inj hr] at got ⊢
    exact h.resolve_view hl ‹_› got
  | _ =>
    have lies := h.resolve (q := q) ⟨by simpa [hp, viewPlace] using hl, hr⟩
    refine ⟨fun _ _ => lies, fun _ _ _ hv => ?_⟩
    have hf := h.get_free (pr := ⟨q.path, q.label.tree, v⟩) lies got
    rw [hv] at hf
    simp [pointsBelow] at hf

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

/-- Classification of the four expression forms accepted by `refBound`. This is proof-only
evidence. -/
public inductive RefBoundCase (cells : List Cell) (bound : Exp) (cell : Cell) : Prop where
  /-- direct borrow of a place whose index is public whenever the tree is not all-secret -/
  |
  borrow (ex : Bool) (p : Place) (l : PlaceLabel) (eq : bound = .borrow ex p)
    (placeOk : placeLabel cells p = .ok l) (idxPub : l.tree.allSecret = false → l.index = false)
    (cellEq : cell = ⟨l.tree, true⟩)
  /-- slice of a place with public bounds and leaf element label -/
  |
  slice (x : Bool) (p : Place) (lo hi : Atom) (l : PlaceLabel) (sec : Bool)
    (eq : bound = .slice x p lo hi) (viewOk : viewPlace cells p = .ok l)
    (loOk : ∃ llo, atomLabel cells lo = .ok llo ∧ llo.isSecret = false)
    (hiOk : ∃ lhi, atomLabel cells hi = .ok lhi ∧ lhi.isSecret = false)
    (idxPub : l.tree.allSecret = false → l.index = false) (treeEq : l.tree = .leaf sec)
    (cellEq : cell = ⟨.leaf sec, true⟩)
  /-- forwarding a reference variable atom -/
  |
  atomVar (idx : Nat) (eq : bound = .atom (.var idx)) (cellAt : cells[idx]? = some cell)
    (isRef : cell.ref = true)
  /-- reading a reference variable cell -/
  |
  readVar (idx : Nat) (eq : bound = .read (.var idx)) (cellAt : cells[idx]? = some cell)
    (isRef : cell.ref = true)

/-- Classifies every succeeding `refBound` check into one of the four `RefBoundCase` forms by
splitting on the syntax of `bound` and inverting `refBound`. -/
public theorem refBound_cases {cells : List Cell} {bound : Exp} {cell : Cell}
    {direct : Option (Nat × List Nat)} (h : refBound cells bound = some (.ok (cell, direct))) :
    RefBoundCase cells bound cell := by
  have ofVar {idx : Nat} (hv : refBound cells (.atom (.var idx)) = some (.ok (cell, direct))) :
    cells[idx]? = some cell ∧ cell.ref = true := by
    dsimp only [refBound] at hv
    split at hv <;> try cases hv
    split at hv <;> cases hv
    exact ⟨‹_›, ‹_›⟩
  match bound with
  | .borrow ex p =>
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h
    · cases h
    exact
      .borrow ex p l rfl hl (fun nas => by cases hi : l.index <;> simp_all)
        (Prod.mk.inj (Except.ok.inj h)).1.symm
  | .slice x p lo hi =>
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    obtain ⟨llo, hlo, h⟩ := bind_eq_ok h
    obtain ⟨lhi, hhi, h⟩ := bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    have hb : llo.isSecret = false ∧ lhi.isSecret = false := by
      cases h1 : llo.isSecret <;> cases h2 : lhi.isSecret <;> simp_all
    cases ht : l.tree with
    | node _ _ => simp [ht, refuse] at h
    | leaf s =>
      simp only [ht] at h
      split at h
      · cases h
      exact
        .slice x p lo hi l s rfl hl ⟨llo, hlo, hb.1⟩ ⟨lhi, hhi, hb.2⟩
          (fun nas => by cases hi : l.index <;> simp_all [LabelTree.allSecret]) ht
          (congrArg Prod.fst (Except.ok.inj h)).symm
  | .atom (.var idx) =>
    obtain ⟨hc, hr⟩ := ofVar h
    exact .atomVar idx rfl hc hr
  | .read (.var idx) =>
    obtain ⟨hc, hr⟩ := ofVar h
    exact .readVar idx rfl hc hr
  | .atom (.lit ..) | .atom .unit | .read (.field ..) | .read (.index ..) | .read (.deref ..) |
    .bin .. | .checked .. | .un .. | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

/-- A term that `refBound` recognises gives, without changing the store, a reference or slice into
a cell that holds no reference and has the label `refBound` gives. -/
public theorem refBound_run {s : RefBoundSite}
    (h : refBound s.cells s.bound = some (.ok (s.cell, s.direct))) (holds : Holds s.cells s.st)
    (ev : s.bound.eval s.ctx s.st = some s.res) :
    ∃ v, s.res = .value v s.st.tick ∧ CellOk (s.cell :: s.cells) 0 s.cell v := by
  have fromCell {idx : Nat} {v : Val} (hc : s.cells[idx]? = some s.cell) (hr : s.cell.ref = true)
    (hv : s.st.cells[idx]? = some v) : CellOk (s.cell :: s.cells) 0 s.cell v := by
    obtain ⟨target, rt⟩ := (holds.cell idx s.cell v hc hv).2 hr
    exact CellOk.top hr ⟨target.path, rt.points, rt.liesIn⟩
  cases refBound_cases h with
  | borrow ex p l eq hl _ hcell =>
    rw [eq] at ev
    obtain ⟨path, hpath, hres⟩ := Option.map_eq_some_iff.mp ev
    rw [hcell]
    exact
      ⟨_, hres.symm,
        CellOk.top rfl ⟨path, rfl, holds.resolve (q := ⟨s.ctx.width, p, l, path⟩) ⟨hl, hpath⟩⟩⟩
  | slice x p lo hi l sec eq hl _ _ _ ht hcell =>
    rw [eq] at ev
    rw [hcell]
    simp only [Exp.eval] at ev
    split at ev <;> try simp only [reduceCtorEq] at ev
    rename_i path _ _ hpath _ _
    split at ev <;> try simp only [reduceCtorEq] at ev
    · rename_i got
      split at ev <;> try simp only [reduceCtorEq] at ev
      have hv := holds.view (q := ⟨s.ctx.width, p, l, path⟩) hl hpath got
      exact
        ⟨_, (Option.some.inj ev).symm, CellOk.top rfl ⟨path, rfl, by simpa [ht] using hv.1 _ rfl⟩⟩
    · rename_i got
      split at ev <;> try simp only [reduceCtorEq] at ev
      have hv := holds.view (q := ⟨s.ctx.width, p, l, path⟩) hl hpath got
      exact
        ⟨_, (Option.some.inj ev).symm, CellOk.top rfl ⟨_, rfl, by simpa [ht] using hv.2 _ _ _ rfl⟩⟩
  | atomVar idx eq hc hr =>
    rw [eq] at ev
    obtain ⟨v, hv, hres⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨v, hres.symm, fromCell hc hr hv⟩
  | readVar idx eq hc hr =>
    rw [eq] at ev
    have lt := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hc).1 holds.length.symm
    simp only [Exp.eval, Place.resolve, lt, ite_true, get_var lt] at ev
    obtain ⟨v, hv, hres⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨v, hres.symm, fromCell hc hr hv⟩

/-! ## Loop iteration confinement via `Exp.iterate_inv` -/

/-- Iterations of a loop body that each keep the store keep it, proved via `Core.Exp.iterate_inv`. -/
public theorem iterate_ran {re : RanEnv} {body : Nat → State → Option Outcome}
    (step : ∀ i st r, Holds re.cells st → body i st = some r → Ran re st r) :
    ∀ (count counter : Nat) (st : State) (r : Outcome),
      Holds re.cells st → Exp.iterate body count counter st = some r → Ran re st r := by
  intro count counter st r holds ev
  have spec :
    IterateSpec body (fun _ _ cur => Holds re.cells cur ∧ (re.pc = true → Keeps re.cells st cur))
      (fun out => Ran re st out) :=
    { done := fun h => ⟨h.1, rfl, h.2, nofun⟩
      cont := fun h ran _ =>
        let one := step _ _ _ h.1 ran
        ⟨one.holds, fun e => (h.2 e).trans (one.keeps e)⟩
      brk := fun h ran =>
        let one := step _ _ ⟨.brk, _⟩ h.1 ran
        ⟨one.holds, rfl, fun e => (h.2 e).trans (one.keeps e), nofun⟩
      ret := fun h ran =>
        let one := step _ _ ⟨.ret _, _⟩ h.1 ran
        ⟨one.holds, one.free, fun e => (h.2 e).trans (one.keeps e), fun e _ => one.exit e rfl⟩ }
  exact Exp.iterate_inv spec ⟨holds, fun _ => Keeps.refl re.cells st⟩ ev

/-! ## Calls and call-boundary marshalling via `Core.SemProofs` -/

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
  cases s with
  | mk labels cells pc callee sig args
    value =>
    simp only [callLabel] at h
    rcases hown : labels callee with _ | own <;> simp only [hown] at h
    · cases h
    obtain ⟨ls, hls, h⟩ := bind_eq_ok h
    have hfix :
      (∀ sym, callee = .fn sym → False) →
        (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
            (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
            (own.resTree == .leaf own.result)) =
          true := by
      intro ne
      cases callee with
      | fn sym => exact (ne sym rfl).elim
      | externC _
      | syscall _ =>
        simp only at h
        split at h
        · cases h
        · cases hval :
              (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
                (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
                (own.resTree == .leaf own.result)) <;>
            simp_all
    have h' :
      (if !slicesFit own.slices sig.params then
          refuse "a callee's labels do not say which parameters are slices"
        else
          if !flowsAll ls (own.paramTreesList.map (·.at (instOf own.paramTreesList ls))) then
            refuse "an argument does not flow to its parameter"
          else
            if reachesWorld callee own && pc then
              refuse "a call that reaches the world is made under a secret condition"
            else do
              writesOk pc sig.params args ls
                  (finalLabels callee own sig.params (instOf own.paramTreesList ls))
              pure (own.resTree.at (instOf own.paramTreesList ls))) =
        .ok value := by
      cases callee <;> simp only at h <;> split at h
      all_goals try cases h
      all_goals exact h
    split at h'
    · cases h'
    split at h'
    · cases h'
    split at h'
    · cases h'
    obtain ⟨_, hw, hok⟩ := bind_eq_ok h'
    exact
      ⟨⟨own, ls⟩,
        ⟨hown, hls, hfix, by simp_all, by simp_all, fun _ => by simp_all, hw,
          (Except.ok.inj hok).symm⟩⟩

/-- Every argument position accepted by `argLabels` has a matching `argLabel` result. -/
public theorem argLabels_getElem {cells : List Cell} :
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
          | succ j => exact writesOk_secret h j t l' ht ex hl
    · cases i with
      | zero => simp_all
      | succ j => exact writesOk_secret h j t l' ht ex hl
  | _ :: _, [], _, _, h, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _, _, _, _ => by cases h

/-- The label `argLabel` gives a reference or slice variable is its cell's. -/
public theorem argLabel_var {cells : List Cell} {ty : Ty} {idx : Nat} {l : LabelTree}
    (byRef : ty.isByRef = true) (hl : argLabel cells ty (.var idx) = .ok l) :
    cells[idx]? = some ⟨l, true⟩ := by
  simp only [argLabel, byRef, ite_true, refLabel] at hl
  rcases hc : cells[idx]? with _ | ⟨t, r⟩ <;> rw [hc] at hl
  · cases hl
  cases r
  · obtain ⟨_, hl₀, _⟩ := bind_eq_ok (by simpa using hl)
    cases hl₀
  · obtain ⟨_, hl₀, hl'⟩ := bind_eq_ok (by simpa using hl)
    cases hl₀
    split at hl' <;> cases hl'
    rfl

/-- Inputs to `Holds.args` describing a call's checked arguments. This is data. -/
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
  refine ⟨⟨a, l⟩, ⟨ha, hav, hl, hal, fun byRef => ?_, fun notRef => ?_⟩⟩
  · cases a with
    | var idx =>
      have hc := argLabel_var byRef hal
      obtain ⟨target, rt⟩ := (h.cell idx ⟨l, true⟩ v hc hav).2 rfl
      exact ⟨target.path, rt.points, rt.liesIn⟩
    | _ => simp [argLabel, byRef, refuse] at hal
  · simp only [argLabel, notRef, Bool.false_eq_true, ite_false] at hal
    exact h.atom_free (q := ⟨d.width, a, l⟩) hal hav

/-- Lists of parameter types, argument values, and passed values for `State.passArgs`. This is
data. -/
public structure PassArgsData where
  /-- the parameter types -/
  tys : List Ty
  /-- the evaluated argument values -/
  vals : List Val
  /-- the values passed across the call boundary -/
  passed : List Val

/-- Looking up an element in the right list of `Forall₂` over a zipped pair eliminates into `P`
with the matching index and left components. -/
private theorem forall₂_zip_elim {α β γ : Type} {R : α × β → γ → Prop} {P : Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ} {z : γ},
      Forall₂ R (xs.zip ys) zs →
        z ∈ zs →
        (∀ (k : Nat) (a : α) (b : β), xs[k]? = some a → ys[k]? = some b → R (a, b) z → P) → P
  | [], _, _, _, .nil, hz, _ | _ :: _, [], _, _, .nil, hz, _ => by cases hz
  | a :: _, b :: _, _, _, .cons hxy hrest, hz, k => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact k 0 a b rfl rfl hxy
    · exact forall₂_zip_elim hrest hz fun i a' b' ha hb hR => k (i + 1) a' b' ha hb hR

/-- The values a call passes hold no reference, proved via `Core.State.passArgs_iff_forall₂`. -/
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
  have ⟨hfa, _⟩ := State.passArgs_iff_forall₂.mp pass
  refine forall₂_zip_elim hfa hw fun k ty v hty hv hpass => ?_
  obtain ⟨byRef, byVal⟩ := args k ty v hty hv
  dsimp only [State.passArg] at hpass
  split at hpass
  · obtain ⟨target, points, lies⟩ := byRef ‹_›
    rw [Option.some.inj points] at hpass
    exact h.get_free (pr := ⟨target.path, target.tree, w⟩) lies hpass
  · obtain ⟨target, points, lies⟩ := byRef ‹_›
    rw [Option.some.inj points] at hpass
    split at hpass
    · rename_i elems got
      cases hpass
      have old := h.get_free (pr := ⟨target.path, target.tree, .agg elems⟩) lies got
      simp only [pointsBelow, allPointBelow_iff] at old ⊢
      exact fun x hx => old x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · cases hpass
  · cases hpass
  · rw [← Option.some.inj hpass]
    exact byVal ‹_›

/-- Arguments for writing back a single exclusive argument through `State.writeArg`. This is
data. -/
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
    rw [Option.some.inj points] at written
    exact h.set lies free written
  · rename_i array _ _ _ harg hfin
    rw [harg] at points
    rw [Option.some.inj points] at written
    split at written <;> try cases written
    rename_i cur got
    split at written <;> try cases written
    refine h.set lies ?_ written
    have old := h.get_free (pr := ⟨w.path, w.tree, .agg cur⟩) lies got
    rw [hfin] at free
    simp only [pointsBelow, allPointBelow_iff, List.mem_append] at old free ⊢
    rintro x ((hx | hx) | hx)
    · exact old x (List.mem_of_mem_take hx)
    · exact free x hx
    · exact old x (List.mem_of_mem_drop hx)
  · cases written

/-- Premises for `Holds.writeBack`. This is proof-only evidence. -/
private structure WriteBackOk (ce : CheckEnv) (tys : List Ty) (vals finals : List Val)
    (st : State) : Prop where
  /-- the store holds `ce.cells` before write-back -/
  holds : Holds ce.cells st
  /-- each exclusive argument write keeps `Holds` and preserves public cells under secret `pc` -/
  step :
    ∀ (i : Nat) (ty : Ty) (v f : Val) (s₁ s₂ : State),
      tys[i]? = some ty →
        ty.isExclusive = true →
        vals[i]? = some v →
        refFree f = true →
        Holds ce.cells s₁ →
        s₁.writeArg v f = some s₂ → Holds ce.cells s₂ ∧ (ce.pc = true → Keeps ce.cells s₁ s₂)
  /-- every final value returned by the callee holds no reference -/
  free : ∀ f ∈ finals, refFree f = true

/-- Writing back final values without references through exclusive arguments keeps the store, and
keeps the public cells when each exclusive write does under a secret program counter. -/
private theorem Holds.writeBack {ce : CheckEnv} {tys : List Ty} {vals finals : List Val}
    {st st' : State} (ok : WriteBackOk ce tys vals finals st)
    (w : st.writeBack tys vals finals = some st') :
    Holds ce.cells st' ∧ (ce.pc = true → Keeps ce.cells st st') := by
  match tys, vals, finals with
  | [], [], [] =>
    cases w
    exact ⟨ok.holds, fun _ => Keeps.refl ce.cells st⟩
  | ty :: tys, v :: vs, finals =>
    simp only [State.writeBack] at w
    have later := fun i t u f s₁ s₂ ht ex hu => ok.step (i + 1) t u f s₁ s₂ ht ex hu
    split at w
    · split at w <;> try cases w
      split at w <;> try cases w
      rename_i final _ _ _ hw
      have one :=
        ok.step 0 ty v final st _ rfl ‹_› rfl (ok.free final (List.mem_cons_self ..)) ok.holds hw
      have two :=
        Holds.writeBack (ce := ce) ⟨one.1, later, fun f hf => ok.free f (List.mem_cons_of_mem _ hf)⟩
          w
      exact ⟨two.1, fun e => (one.2 e).trans (two.2 e)⟩
    · exact Holds.writeBack (ce := ce) ⟨ok.holds, later, ok.free⟩ w
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => cases w

/-- Intermediate values produced by evaluating a Core `.call` expression. This is data. -/
public structure EvalCallResult where
  /-- the evaluated argument values -/
  vals : List Val
  /-- the values passed across the call boundary -/
  passed : List Val
  /-- the callee's result and final values -/
  res : CallResult
  /-- the store after write-back -/
  stAfter : State

/-- Evidence linking `EvalCallResult` to `(Exp.call hd.callee hd.sig hd.args).eval ctx st = some r`.
This is proof-only evidence. -/
public structure EvalCallOk (ctx : Ctx) (hd : CallHead) (st : State) (r : Outcome)
    (ev : EvalCallResult) : Prop where
  /-- `hd.args` evaluate to `ev.vals` -/
  valsEq : hd.args.mapM (Atom.eval ctx.width st.cells) = some ev.vals
  /-- passing `ev.vals` yields `ev.passed` -/
  passedEq : st.passArgs hd.sig.params ev.vals = some ev.passed
  /-- invoking `hd.callee` yields `ev.res` -/
  callEq : ctx.call hd.callee hd.sig ev.passed st.world = some ev.res
  /-- writing back `ev.res.finals` produces `ev.stAfter` -/
  writeEq : st.writeBack hd.sig.params ev.vals ev.res.finals = some ev.stAfter
  /-- the final outcome equals `ev.res.result` with `ev.stAfter.cells`, `ev.res.world`, and ticked
  steps -/
  outEq :
    r =
      .value ev.res.result
        { cells := ev.stAfter.cells, world := ev.res.world, steps := st.steps + 1 }

/-- A successful evaluation of `.call` decomposes into argument evaluation, passing, call
invocation, and write-back by splitting each `Option` bind in `Exp.eval`. -/
public theorem evalCall_some {ctx : Ctx} {hd : CallHead} {st : State} {r : Outcome}
    (ev : (Exp.call hd.callee hd.sig hd.args).eval ctx st = some r) :
    ∃ res : EvalCallResult, EvalCallOk ctx hd st r res := by
  dsimp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact ⟨⟨_, _, _, st'⟩, ⟨‹_›, ‹_›, ‹_›, hw, rfl⟩⟩

/-! ## Single-run soundness via `Core.Exp.eval_hoare` -/

/-- Witness that an expression is a binary, checked, or unary scalar operation. This is proof-only
evidence. -/
public inductive ArithExp : Exp → Prop where
  /-- a binary arithmetic operation -/
  | bin (op : BinOp) (ty : Scalar) (a b : Atom) : ArithExp (.bin op ty a b)
  /-- a checked arithmetic operation -/
  | checked (op : CheckedOp) (ty : Scalar) (a b : Atom) : ArithExp (.checked op ty a b)
  /-- a unary scalar operation -/
  | un (op : UnOp) (ty : Scalar) (a : Atom) : ArithExp (.un op ty a)

/-- Every member of a list mapped via `mapM` produces a corresponding member of the result. -/
public theorem mapM_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | _ :: _, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, hbs, h⟩ := bind_eq_ok h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨z, hz, e⟩ := mapM_mem hbs y hy
      exact ⟨z, by simp [hz], e⟩

/-- Scalar arithmetic leaf case of `runMode`. -/
private theorem arith_run {ctx : Ctx} {ce : CheckEnv} {e : Exp} {st : State} {out : Out}
    (holds : Holds ce.cells st) :
    ∀ {r : Outcome}, ArithExp e → e.eval ctx st = some r → Ran ⟨ce.cells, ce.pc, out⟩ st r := by
  intro r arith ev
  cases arith <;> simp only [Exp.eval] at ev <;> (split at ev <;> try cases ev) <;>
    obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp ev <;>
    refine Ran.value holds ?_
  · cases ‹BinOp› <;>
      simp only [BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.result] at hv <;>
      (repeat' split at hv) <;>
      cases hv <;>
      rfl
  · simp only [CheckedOp.apply] at hv
    split at hv <;> cases ‹CheckedOp› <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;>
      subst hv <;>
      split <;>
      rfl
  · cases ‹UnOp› <;> simp only [UnOp.apply] at hv <;> (try split at hv) <;> cases hv <;> rfl

/-- Leaf expression case of `runMode`. -/
private theorem leaf_run {ctx : Ctx} {ce : CheckEnv} {e : Exp} {st : State} {out : Out}
    (leaf :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True) :
    ∀ {r : Outcome},
      ce.check e = .ok out →
        Holds ce.cells st → e.eval ctx st = some r → Ran ⟨ce.cells, ce.pc, out⟩ st r := by
  intro r h holds ev
  match e with
  |
  .atom a =>
    obtain ⟨l, hl, -⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact Ran.value holds (holds.atom_free (q := ⟨ctx.width, a, l⟩) hl hv)
  | .bin op ty a b => exact arith_run holds (.bin op ty a b) ev
  | .checked op ty a b => exact arith_run holds (.checked op ty a b) ev
  | .un op ty a => exact arith_run holds (.un op ty a) ev
  |
  .read p =>
    obtain ⟨l, hl, -⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    dsimp only [Exp.eval] at ev
    split at ev <;> try cases ev
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact
      Ran.value holds
        (holds.get_free (pr := ⟨_, l.tree, v⟩) (holds.resolve (q := ⟨ctx.width, p, l, _⟩) ⟨hl, ‹_›⟩)
          hv)
  | .len _ =>
    dsimp only [Exp.eval] at ev
    repeat' split at ev
    all_goals cases ev
    all_goals exact Ran.value holds rfl
  |
  .mk _ _ =>
    obtain ⟨_, hls, -⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    obtain ⟨_, hvs, rfl⟩ := Option.map_eq_some_iff.mp ev
    refine Ran.value holds (allPointBelow_iff.mpr fun v hv => ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨a, ha, hav⟩ := mapM_getElem? hvs i v hi
    obtain ⟨l, -, hl⟩ := mapM_mem hls a (List.mem_of_getElem? ha)
    exact holds.atom_free (q := ⟨ctx.width, a, l⟩) hl hav
  |
  .ctor _ _
      a =>
    obtain ⟨l, hl, -⟩ := bind_eq_ok (by simpa only [CheckEnv.check, checkMode] using h)
    obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact
      Ran.value holds (by simpa [pointsBelow] using holds.atom_free (q := ⟨ctx.width, a, l⟩) hl hv)
  | .borrow .. | .borrow2 .. | .slice .. => simp [CheckEnv.check, checkMode, refuse] at h
  | .brk | .cont =>
    obtain ⟨-, rfl⟩ := checkMode_exit (by simp) h
    cases ev
    exact ⟨holds.tick, rfl, fun _ => Keeps.tick ce.cells st, fun e _ => e⟩
  | .ret a =>
    obtain ⟨la, ok⟩ := checkMode_ret h
    rw [ok.outEq]
    obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact
      ⟨holds.tick, holds.atom_free (q := ⟨ctx.width, a, la⟩) ok.atomOk hv, fun _ =>
        Keeps.tick ce.cells st, fun e _ => e⟩
  | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. =>
    exact leaf.elim

/-- Execution inputs and outcome for `call_run`. This is data. -/
private structure CallRunSite where
  /-- target word width -/
  width : Width
  /-- oracle used during the run -/
  oracle : Oracle
  /-- checking environment at the call -/
  ce : CheckEnv
  /-- call head -/
  hd : CallHead
  /-- checked outcome -/
  out : Out
  /-- starting store -/
  st : State
  /-- resulting outcome -/
  res : Outcome
  /-- decomposed call evaluation result -/
  ev : EvalCallResult

/-- Call expression case of `runMode`. -/
private theorem call_run {env : Oracle → Env} {s : CallRunSite}
    (envOk : EnvLabelled s.ce.scope.labels env)
    (checked : s.ce.check (.call s.hd.callee s.hd.sig s.hd.args) = .ok s.out)
    (holds : Holds s.ce.cells s.st)
    (ok : EvalCallOk ⟨s.width, env s.oracle, s.oracle⟩ s.hd s.st s.res s.ev) :
    Ran ⟨s.ce.cells, s.ce.pc, s.out⟩ s.st s.res := by
  obtain ⟨value, hl, hout⟩ := checkMode_call (hd := s.hd) checked
  rw [hout]
  obtain ⟨info, cok⟩ :=
    callLabel_ok (s :=
      ⟨s.ce.scope.labels, s.ce.cells, s.ce.pc, s.hd.callee, s.hd.sig, s.hd.args, value⟩) hl
  have each :=
    holds.args (d :=
      ⟨s.ce.cells, s.st, s.width, s.hd.sig.params, s.hd.args, s.ev.vals, info.argTrees⟩) ok.valsEq
      cok.argsOk
  have passedFree :=
    holds.passArgs (d := ⟨s.hd.sig.params, s.ev.vals, s.ev.passed⟩)
      (fun i ty v hty hv => by
        obtain ⟨res, aok⟩ := each i ty v hty hv
        exact
          ⟨fun e => by
            obtain ⟨pt, pts, lies⟩ := aok.byRef e
            exact ⟨⟨pt, res.label⟩, pts, lies⟩, aok.byVal⟩)
      ok.passedEq
  have back : refFree s.ev.res.result = true ∧ ∀ f ∈ s.ev.res.finals, refFree f = true := by
    have hcall := ok.callEq
    cases hcal : s.hd.callee <;> rw [hcal] at hcall
    · exact envOk.refFree _ s.oracle _ s.st.world s.ev.res passedFree hcall
    all_goals
      exact callExtern_refFree ⟨_, _, s.hd.sig, _, s.st.world⟩ (by simpa [Ctx.call] using hcall)
  have written :=
    Holds.writeBack (ce := s.ce)
      ⟨holds, fun i ty v f s₁ s₂ hty ex hv hfree hs₁ hwa => by
        obtain ⟨res, aok⟩ := each i ty v hty hv
        obtain ⟨pt, pts, lies⟩ := aok.byRef (isByRef_of_isExclusive ex)
        have hwa' := hs₁.writeArg (w := ⟨v, f, pt, res.label⟩) ⟨pts, lies, hfree⟩ hwa
        exact
          ⟨hwa'.1, fun e =>
            hwa'.2
              (writesOk_secret (by simpa [e] using cok.writes) i ty res.label hty ex aok.labelEq)⟩,
        back.2⟩
      ok.writeEq
  rw [ok.outEq]
  refine
    ⟨⟨written.1.length, written.1.cell⟩, back.1, fun e =>
      ⟨(written.2 e).length, (written.2 e).same, ?_⟩, nofun⟩
  have quiet := cok.quiet e
  cases hcal : s.hd.callee <;> rw [hcal] at quiet <;> try cases quiet
  have hfound := cok.found
  have hcall := ok.callEq
  rw [hcal] at hcall hfound
  exact envOk.keeps _ info.own s.oracle _ s.st.world s.ev.res hfound quiet hcall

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

/-- Hoare postcondition used across `evalRules_ran` helpers. This is a `Prop`. -/
private abbrev RanPost (scope : Scope) (e : Exp) (st : State) (r : Outcome) : Prop :=
  ∀ (ce : CheckEnv) (out : Out),
    ce.scope = scope → ce.check e = .ok out → Holds ce.cells st → Ran ⟨ce.cells, ce.pc, out⟩ st r

/-- Context shared across `evalRules_ran` step helpers. This is data. -/
private structure RanStepCtx where
  /-- execution context -/
  ctx : Ctx
  /-- label checking scope -/
  scope : Scope

/-- Step data for `letIn_step_ran`. This is data. -/
private structure LetInStepSite where
  /-- declared binding type -/
  ty : Ty
  /-- bound initializer expression -/
  bound : Exp
  /-- body expression -/
  body : Exp
  /-- starting store -/
  st : State
  /-- store after evaluating `bound` -/
  st1 : State
  /-- value returned by `bound` -/
  val : Val
  /-- body outcome before popping the bound cell -/
  out : Outcome

/-- `letIn` normal-evaluation step of `evalRules_ran`. -/
private theorem letIn_step_ran {rc : RanStepCtx} {s : LetInStepSite}
    (evB : s.bound.eval rc.ctx s.st.tick = some ⟨.normal s.val, s.st1⟩)
    (postB : RanPost rc.scope s.bound s.st.tick ⟨.normal s.val, s.st1⟩)
    (postBody : RanPost rc.scope s.body (s.st1.push s.val) s.out) :
    RanPost rc.scope (.letIn s.ty s.bound s.body) s.st s.out.pop := by
  intro ce out hsc h holds
  cases checkMode_letIn h with
  | byRef cell direct refOk
    bodyOk =>
    obtain ⟨_, hw, top⟩ :=
      refBound_run (s := ⟨ce.cells, s.bound, cell, direct, rc.ctx, s.st.tick, _⟩) refOk holds.tick
        evB
    simp only [Outcome.value, Outcome.mk.injEq, Signal.normal.injEq] at hw
    obtain ⟨hwv, hws⟩ := hw
    rw [hwv, hws] at postBody
    exact
      (postBody (ce.push cell (refBoundMode ce.cells ce.mode s.bound)) out hsc bodyOk
            (holds.tick.tick.push top)).pop.sub
        rfl (fun _ => (Keeps.tick ce.cells s.st).trans (Keeps.tick ce.cells _)) id (fun _ e => e)
  | byVal b o' t ok =>
    rw [ok.outEq]
    have one := postB ce b hsc ok.boundOk holds.tick
    have bodyRan :=
      postBody ((ce.raise b.exit).push ⟨t, false⟩ s.ty.isArr) o' hsc ok.bodyOk
        (one.holds.push ⟨fun _ => one.free, nofun⟩)
    exact
      (bodyRan.pop (re := ⟨ce.cells, ce.pc || b.exit, o'⟩)).sub rfl
        (fun e => (Keeps.tick ce.cells s.st).trans (one.keeps e)) (by simp_all)
        (by simp_all [Out.at])

/-- Step data for `letInEarly_step_ran`. This is data. -/
private structure LetInEarlySite where
  /-- declared binding type -/
  ty : Ty
  /-- bound initializer expression -/
  bound : Exp
  /-- body expression -/
  body : Exp
  /-- starting store -/
  st : State
  /-- early-exit outcome of `bound` -/
  out : Outcome

/-- `letIn` early-exit step of `evalRules_ran`. -/
private theorem letInEarly_step_ran {rc : RanStepCtx} {s : LetInEarlySite}
    (evB : s.bound.eval rc.ctx s.st.tick = some s.out) (notNorm : ∀ v, s.out.signal ≠ .normal v)
    (postB : RanPost rc.scope s.bound s.st.tick s.out) :
    RanPost rc.scope (.letIn s.ty s.bound s.body) s.st s.out := by
  intro ce out hsc h holds
  cases checkMode_letIn h with
  | byRef cell direct refOk
    _ =>
    obtain ⟨w, hw, -⟩ :=
      refBound_run (s := ⟨ce.cells, s.bound, cell, direct, rc.ctx, s.st.tick, s.out⟩) refOk
        holds.tick evB
    exact (notNorm w (by simpa [Outcome.value] using congrArg Outcome.signal hw)).elim
  | byVal b _ _ ok =>
    rw [ok.outEq]
    exact (postB ce b hsc ok.boundOk holds.tick).subTick rfl id (by simp_all [Out.at])

/-- Step data for `assign_step_ran`. This is data. -/
private structure AssignStepSite where
  /-- target place -/
  place : Place
  /-- right-hand side expression -/
  rhs : Exp
  /-- starting store -/
  st : State
  /-- store after evaluating `rhs` -/
  st1 : State
  /-- store after writing to `place` -/
  st2 : State
  /-- value returned by `rhs` -/
  val : Val
  /-- resolved target path -/
  path : Path

/-- `assign` normal-evaluation step of `evalRules_ran`. -/
private theorem assign_step_ran {rc : RanStepCtx} {s : AssignStepSite}
    (postRhs : RanPost rc.scope s.rhs s.st.tick ⟨.normal s.val, s.st1⟩)
    (hpath : s.place.resolve rc.ctx.width s.st1 = some s.path)
    (hset : s.st1.set s.path s.val = some s.st2) :
    RanPost rc.scope (.assign s.place s.rhs) s.st (.value .unit s.st2) := by
  intro ce out hsc h holds
  obtain ⟨r', l, ok⟩ := checkMode_assign h
  rw [ok.outEq]
  have one := postRhs ce r' hsc ok.rhsOk holds.tick
  have lies := one.holds.resolve (q := ⟨rc.ctx.width, s.place, l, s.path⟩) ⟨ok.placeOk, hpath⟩
  have written := one.holds.set lies one.free hset
  exact
    ⟨written.1, rfl, fun e =>
      (Keeps.tick ce.cells _).trans
        ((one.keeps e).trans
          (written.2
            (LabelTree.allSecret_of_le
              (LabelTree.allSecret_raise_tree _ _ ((checkMode_bounded _ ce r' ok.rhsOk).value e))
              ok.flows))),
      nofun⟩

/-- Step data for `matchEnum_step_ran`. This is data. -/
private structure MatchEnumStepSite where
  /-- scrutinee place -/
  place : Place
  /-- matched arm lookup -/
  arm : ArmSite
  /-- starting store -/
  st : State
  /-- resolved scrutinee path -/
  path : Path
  /-- scrutinee payload value -/
  payload : Val
  /-- arm outcome before popping the payload cell -/
  res : Outcome

/-- `matchEnum` step of `evalRules_ran`. -/
private theorem matchEnum_step_ran {rc : RanStepCtx} {s : MatchEnumStepSite}
    (hpath : s.place.resolve rc.ctx.width s.st = some s.path)
    (got : s.st.get s.path = some (.enum s.arm.idx s.payload))
    (hat : s.arm.arms.armAt s.arm.idx = some s.arm.arm)
    (postArm : RanPost rc.scope s.arm.arm (s.st.tick.push s.payload) s.res) :
    RanPost rc.scope (.matchEnum s.place s.arm.arms) s.st s.res.pop := by
  intro ce out hsc h holds
  obtain ⟨l, o', ok⟩ := checkMode_matchEnum h
  rw [ok.outEq]
  obtain ⟨oa, aok⟩ := checkArmsMode_armAt (s := s.arm) ok.armsOk hat
  have lies := holds.resolve (q := ⟨rc.ctx.width, s.place, l, s.path⟩) ⟨ok.scrutOk, hpath⟩
  have free := holds.get_free (pr := ⟨s.path, l.tree, .enum s.arm.idx s.payload⟩) lies got
  dsimp only [Borrow.NoAlias.refFree, pointsBelow] at free
  have armRan :=
    postArm (ce.enter (ce.pc || l.tree.isSecret || l.index)) oa hsc aok.armOk
      (holds.tick.push ⟨fun _ => free, nofun⟩)
  exact
    (armRan.pop (re := ⟨ce.cells, ce.pc || l.tree.isSecret || l.index, oa⟩)).subTick rfl
      (by simp_all) fun e x => by
      have := aok.exitImp x
      simp_all [Out.at]

/-- Step data for `loop_step_ran`. This is data. -/
private structure LoopStepSite where
  /-- loop header -/
  hd : LoopHead
  /-- loop body expression -/
  body : Exp
  /-- starting store -/
  st : State
  /-- evaluated lower bound -/
  loVal : Nat
  /-- evaluated upper bound -/
  hiVal : Nat
  /-- final loop outcome -/
  res : Outcome

/-- `loop` step of `evalRules_ran`. -/
private theorem loop_step_ran {rc : RanStepCtx} {s : LoopStepSite}
    (ihBody : ∀ {st' o}, s.body.eval rc.ctx st' = some o → RanPost rc.scope s.body st' o)
    (evIter :
      Exp.iterate (fun i st' => (s.body.eval rc.ctx (st'.push (.scalar s.hd.ty i))).map Outcome.pop)
          (s.hiVal - s.loVal) s.loVal s.st.tick =
        some s.res) :
    RanPost rc.scope (.loop s.hd.ty s.hd.lo s.hd.hi s.hd.limit s.body) s.st s.res := by
  intro ce out hsc h holds
  obtain ⟨bounds, o', ok⟩ := checkMode_loop (hd := s.hd) h
  let innerPc := ce.pc || bounds.left.isSecret || bounds.right.isSecret
  have ran :=
    iterate_ran (re := ⟨ce.cells, innerPc, o'⟩)
      (fun i st' r' held step => by
        obtain ⟨r'', ran, rfl⟩ := Option.map_eq_some_iff.mp step
        exact
          (ihBody ran (ce.enter innerPc) o' hsc ok.bodyOk (held.push ⟨fun _ => rfl, nofun⟩)).pop)
      (s.hiVal - s.loVal) s.loVal s.st.tick s.res holds.tick evIter
  refine ran.subTick rfl (fun e => by simp_all [innerPc]) fun e x => ?_
  cases ok.exitBranch with
  | quiet outEq _ =>
    rw [outEq]
    simp_all [Out.at, innerPc]
  | recheck _ off _ _ _ => simp_all [Out.at, innerPc]

/-- Structural Hoare rules establishing `Ran` for every `Core.Exp.eval` constructor. -/
private theorem evalRules_ran {scope : Scope} {env : Oracle → Env} (width : Width) (o : Oracle)
    (envOk : EnvLabelled scope.labels env) : EvalRules ⟨width, env o, o⟩ (RanPost scope)
    where
  leaf hleaf ev ce out _ h holds := leaf_run hleaf h holds ev
  call {callee sig args st vals passed res stAfter} hvals hpass hcall hwb ce out hsc h holds :=
    call_run (s := ⟨width, o, ce, ⟨callee, sig, args⟩, out, st, _, ⟨vals, passed, res, stAfter⟩⟩)
      (by rwa [hsc]) h holds ⟨hvals, hpass, hcall, hwb, rfl⟩
  letIn {ty bound body st v st1 outR} ihB ihBody evB evBody :=
    letIn_step_ran (rc := ⟨_, _⟩) (s := ⟨ty, bound, body, st, st1, v, outR⟩) evB (ihB evB)
      (ihBody evBody)
  letInEarly {ty bound body st outR} ihB evB notNorm :=
    letInEarly_step_ran (rc := ⟨_, _⟩) (s := ⟨ty, bound, body, st, outR⟩) evB notNorm (ihB evB)
  assign {place rhs st v st1 path st2} ihRhs evRhs hpath hset :=
    assign_step_ran (rc := ⟨_, _⟩) (s := ⟨place, rhs, st, st1, st2, v, path⟩) (ihRhs evRhs) hpath
      hset
  assignEarly ihRhs evRhs _ ce out hsc h holds := by
    obtain ⟨r', _, ok⟩ := checkMode_assign h
    rw [ok.outEq]
    exact (ihRhs evRhs ce r' hsc ok.rhsOk holds.tick).subTick rfl id (by simp_all [Out.at])
  seq ihF ihS evF evS ce out hsc h holds := by
    obtain ⟨a, b, ok⟩ := checkMode_seq h
    rw [ok.outEq]
    have one := ihF evF ce a hsc ok.firstOk holds.tick
    exact
      (ihS evS (ce.raise a.exit) b hsc ok.secondOk one.holds).sub rfl
        (fun e => (Keeps.tick ce.cells _).trans (one.keeps e)) (by simp_all) (by simp_all [Out.at])
  seqEarly ihF evF _ ce out hsc h holds := by
    obtain ⟨a, _, ok⟩ := checkMode_seq h
    rw [ok.outEq]
    exact (ihF evF ce a hsc ok.firstOk holds.tick).subTick rfl id (by simp_all [Out.at])
  iteTrue ihT _ evT ce out hsc h holds := by
    obtain ⟨lc, outs, ok⟩ := checkMode_ite h
    rw [ok.outEq]
    exact
      (ihT evT (ce.raise lc.isSecret) outs.left hsc ok.thenOk holds.tick).subTick rfl (by simp_all)
        (by simp_all [Out.at])
  iteFalse ihE _ evE ce out hsc h holds := by
    obtain ⟨lc, outs, ok⟩ := checkMode_ite h
    rw [ok.outEq]
    exact
      (ihE evE (ce.raise lc.isSecret) outs.right hsc ok.elseOk holds.tick).subTick rfl (by simp_all)
        (by simp_all [Out.at])
  matchEnum {place arms st path tag payload arm res} ihArm hpath got hat evArm :=
    matchEnum_step_ran (rc := ⟨_, _⟩) (s := ⟨place, ⟨arms, tag, arm⟩, st, path, payload, res⟩) hpath
      got hat (ihArm evArm)
  switchCase {scrut cases arms dflt st n k arm res} ihArm _ _ hat evArm ce out hsc h holds := by
    obtain ⟨la, outs, ok⟩ := checkMode_switch (hd := ⟨scrut, cases⟩) h
    rw [ok.outEq]
    obtain ⟨oarm, aok⟩ := checkArmsMode_armAt (s := ⟨arms, k, arm⟩) ok.armsOk hat
    exact
      (ihArm evArm (ce.raise la.isSecret) oarm hsc aok.armOk holds.tick).subTick rfl (by simp_all)
        fun _ x => by simp [Out.at, aok.exitImp x]
  switchDefault ihDflt _ _ evDflt ce out hsc h holds := by
    obtain ⟨la, outs, ok⟩ := checkMode_switch (hd := ⟨_, _⟩) h
    rw [ok.outEq]
    exact
      (ihDflt evDflt (ce.raise la.isSecret) outs.right hsc ok.dfltOk holds.tick).subTick rfl
        (by simp_all) (by simp_all [Out.at])
  loop {ty lo hi limit body st loVal hiVal res} ihBody _ _ _ evIter :=
    loop_step_ran (rc := ⟨_, _⟩) (s := ⟨⟨ty, lo, hi, limit⟩, body, st, loVal, hiVal, res⟩) ihBody
      evIter

/-- In an environment whose functions meet `EnvLabelled`, a run of a term that Core's label check
accepts, from a store that holds what the labels `s.ce.cells` say, ends in a store that holds what
they say and with a value without references. -/
public theorem runMode {env : Oracle → Env} {s : RunSite}
    (envOk : EnvLabelled s.ce.scope.labels env) (checked : s.ce.check s.exp = .ok s.out)
    (holds : Holds s.ce.cells s.st)
    (ev : s.exp.eval ⟨s.width, env s.oracle, s.oracle⟩ s.st = some s.res) :
    Ran ⟨s.ce.cells, s.ce.pc, s.out⟩ s.st s.res :=
  Exp.eval_hoare (evalRules_ran s.width s.oracle envOk) s.exp s.st s.res ev s.ce s.out rfl checked
    holds

end Millipede.LabelSound
