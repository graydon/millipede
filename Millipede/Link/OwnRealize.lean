module

public import Millipede.Link.ExportRealize
public import Millipede.Link.FnSigEntry
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# Own members of a module compiled by interface realize their meanings

A module compiled by the body-free build calls its own members by signature, so the function
compiled for each member must answer such a call as the member's meaning does (`SigFnRealizes`). A
member's body calls only the members after it in the library, so the claim for every member
follows by induction over the library from one step, `OwnStep.Statement`: the function of a member
realizes its member when the functions of the members after it do. The step is open. This file
proves the induction and the callee's side of the step for a function whose body computes its
result into the slots that the convention returns. An own call is reasoned about as an import call,
so the step is reached through the units of Link/OwnUnit.lean.

Theorem map:
- `FLib.body_callee_idx`: a member's body calls only members after it, by `FRen.get_weaken`.
- `ownRealizes_of_step`: `OwnRealizes.Statement` from `OwnStep.Statement`, by strong induction on
  the number of members after a member (`FMem.idx_lt`).
- `Reaches.unique`: code without calls (`Stmt.CallFree`) reaches one frame and one memory, because
  its run keeps its blocks (`nextN_callFree`, `stepHN_callFree`) and stays where it ends
  (`nextN_done`, `stepHN_done`).
- `fnSigWord_sim`: the entry code and the lowered body of a function compiled by its convention
  simulate the body when the body computes its result into slots. It runs the entry by
  `fnSigEntry_mhyp`, whose memory `Reaches.unique` identifies with that of `paramEntry_reaches`
  (`paramEntry_callFree`), so the entry changes only the parameters' bytes (`entryMem_out`); the body
  runs by `lowerM_soundR`, under which every caller's byte outside the copies is protected
  (`inW_sigParams`).
- `sigRetAt_retSlots`: slots that hold the value give the returned words that `SigRetAt` asks of a
  result in words.
-/

namespace Millipede

/-- Weakening a renaming sends each member one place further along. -/
theorem FRen.get_weaken {s s' : FSig} : ∀ {fnSigs fnSigs' : List FSig} (ρ : FRen fnSigs fnSigs')
    (c : FMem s fnSigs), (ρ.weaken (s' := s')).get c = .there (ρ.get c)
  | _, _, .cons _ _, .here => rfl
  | _, _, .cons _ ρ, .there c => FRen.get_weaken ρ c

/-- A member's position is below the length of its list. -/
theorem FMem.idx_lt {s : FSig} : ∀ {fnSigs : List FSig} (n : FMem s fnSigs), n.idx < fnSigs.length
  | _, .here => by simp [FMem.idx]
  | _, .there n => by simp only [FMem.idx, List.length_cons]; have := n.idx_lt; omega

/-- A member's body calls only members after it in the library: the library is built by adding
each member at the head of the list its body is typed against. -/
theorem FLib.body_callee_idx {importSigs : List FSig} : ∀ {fnSigs : List FSig}
    (L : FLib importSigs fnSigs) {s : FSig} (n : FMem s fnSigs) (B : BodyAt fnSigs s),
    L.body n = some B → ∀ {s' : FSig} (c : FMem s' B.bodySigs), n.idx < (B.fnRen.get c).idx
  | _, .nil, _, _, _, h, _, _ => by simp [FLib.body] at h
  | _, .cons L _ _ fnRen b, _, .here, B, h, _, c => by
    simp only [FLib.body, Option.some.injEq] at h; subst h
    simp only [FRen.get_weaken, FMem.idx]; omega
  | _, .cons L _ _ _ _, _, .there n, B, h, _, c => by
    simp only [FLib.body, Option.map_eq_some_iff] at h
    obtain ⟨B₀, hB₀, rfl⟩ := h
    have := FLib.body_callee_idx L n B₀ hB₀ c
    have h2 : B₀.weaken.fnRen.get c = .there (B₀.fnRen.get c) := FRen.get_weaken B₀.fnRen c
    rw [h2]; simp only [FMem.idx]; omega

end Millipede

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- The function compiled for member `n` of module `m`, whose body is `B`, realizes the member's
meaning at the imports' meaning `calleeSems` within the steps of its body, called by signature at
the member's target convention in the Lin program of the part `P` before register allocation, with
the imports `Ib` (`SigFnRealizes`). This is proof-only. -/
def MemberRealizes (m : ModSrcI) (P : Part) (L : BuildILayout m.ownSigs)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (Ib : List Imp) {s : FSig}
    (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s) : Prop :=
  SigFnRealizes (linP P) (Imp.ofList Ib) (L.linIdx n.idx) (L.targets.getD n.idx default).conv
    s.req (fun oracle => (m.own.sem oracle (calleeSems oracle)).get n)
    (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
      Millipede.X64.costModel (m.costs.pull B.fnRen) (L.hbOf n.idx) env w).steps)

/-- One step of the induction over a module's library: in a module built by the body-free build,
whose imports before allocation realize their meanings and whose library is safe, the function of
a member with a body realizes the member when the function of every member after it does. The
members after it are the only members its body calls (`FLib.body_callee_idx`). It is open. An own
call is lowered by the callee's signature and reasoned about as a call of an import, by a hook that
realizes the callee's meaning, so the step follows the units of Link/OwnUnit.lean: the member's
function realizes its member when each later member is such a hook (`OwnUnit.Statement`), and the
units compose at the machine, where a callee's contract does not depend on where its block is placed
(`OwnCompose.Statement`). The step also needs `SigFnRealizes` to assume well-formed arguments, since
`OwnSafe` gives a member's safety only at a well-formed environment. -/
def OwnStep.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (Ib : List Imp),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → ImpsSigHook m.imports calleeSems Ib →
    OwnSafe m calleeSems →
    ∀ {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body n = some B →
      (∀ {s' : FSig} (n' : FMem s' m.ownSigs) (B' : BodyAt m.ownSigs s'), n.idx < n'.idx →
        m.own.body n' = some B' → MemberRealizes m P L calleeSems Ib n' B') →
      MemberRealizes m P L calleeSems Ib n B

/-- Every own member's function realizes its member once each step of the induction over the
library does: by strong induction on the number of members after a member. -/
theorem ownRealizes_of_step (hstep : OwnStep.Statement) : OwnRealizes.Statement := by
  intro o m sigs out P L F calleeSems Ib hmeets hhook hsafe
  -- the claim for every member at most `d` places from the end of the list
  suffices hd : ∀ d {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s),
      m.ownSigs.length - n.idx ≤ d → m.own.body n = some B → MemberRealizes m P L calleeSems Ib n B from
    by intro s n B hB; exact hd _ n B (Nat.le_refl _) hB
  intro d
  induction d with
  | zero => intro s n B hd; have := n.idx_lt; omega
  | succ d ih =>
    intro s n B hd hB
    exact hstep o m sigs out P L F calleeSems Ib hmeets hhook hsafe n B hB
      fun n' B' hlt hB' => ih n' B' (by omega) hB'

end Millipede.Comp.X64

namespace Millipede.Flat

/-! ## Straight-line code reaches one end -/

/-- The statement makes no call, so running it never pushes or pops a block. -/
def Stmt.CallFree : Stmt → Prop
  | .seq a b => a.CallFree ∧ b.CallFree
  | .ite _ t e => t.CallFree ∧ e.CallFree
  | .while pre _ body => pre.CallFree ∧ body.CallFree
  | .call .. => False
  | _ => True

/-- The continuation makes no call and returns from none. -/
def KontFree : List Kont → Prop
  | [] => True
  | .seq b :: k => b.CallFree ∧ KontFree k
  | .loop pre _ body :: k => pre.CallFree ∧ body.CallFree ∧ KontFree k
  | .ret .. :: _ => False

/-- The state runs a statement and continuation that make no call. -/
def State.CallFree (s : State) : Prop := s.cur.CallFree ∧ KontFree s.kont

/-- A step of a state that makes no call keeps its blocks and makes no call after. -/
theorem exec1_callFree (costModel : CostModel) (oracle : Oracle) {s : State} (hs : s.CallFree) :
    (exec1 costModel oracle s).blocks = s.blocks ∧ (exec1 costModel oracle s).CallFree := by
  obtain ⟨cur, kont, f, h, w, c, b⟩ := s
  obtain ⟨hc, hk⟩ := hs
  cases cur with
  | skip =>
    cases kont with
    | nil => exact ⟨rfl, hc, hk⟩
    | cons k ks =>
      cases k with
      | seq b' => exact ⟨rfl, hk.1, hk.2⟩
      | loop pre c' body =>
        simp only [exec1]; split
        · exact ⟨rfl, hc, hk.2.2⟩
        · exact ⟨rfl, hk.2.1, ⟨hk.1, hk.2.1⟩, hk.2.2⟩
      | ret => exact hk.elim
  | seq a b' => exact ⟨rfl, hc.1, hc.2, hk⟩
  | ite o t e => exact ⟨rfl, by simp only [exec1]; split <;> first | exact hc.1 | exact hc.2, hk⟩
  | «while» pre o body => exact ⟨rfl, hc.1, hc.1, hc.2, hk⟩
  | call => exact hc.elim
  | _ => exact ⟨rfl, trivial, hk⟩

theorem hookAt_callFree (hooks : Callee → Option CallHook) {s : State} (hs : s.CallFree) :
    hookAt hooks s = none := by
  obtain ⟨cur, kont, f, h, w, c, b⟩ := s
  cases cur <;> first | exact hs.1.elim | rfl

theorem hookSep_callFree (hooks : Callee → Option CallHook) {s : State} (hs : s.CallFree) :
    HookSep hooks s := by
  obtain ⟨cur, kont, f, h, w, c, b⟩ := s
  cases cur <;> first | exact hs.1.elim | trivial

/-- The closed run of a state that makes no call keeps its blocks. -/
theorem nextN_callFree (costModel : CostModel) (oracle : Oracle) : ∀ (n : Nat) {s : State},
    s.CallFree → (nextN costModel oracle n s).blocks = s.blocks ∧ (nextN costModel oracle n s).CallFree
  | 0, _, hs => ⟨rfl, hs⟩
  | n + 1, s, hs => by
    have h1 : (next costModel oracle s).blocks = s.blocks ∧ (next costModel oracle s).CallFree := by
      unfold next; split
      · exact ⟨rfl, hs⟩
      · exact exec1_callFree costModel oracle hs
    obtain ⟨h2, h3⟩ := nextN_callFree costModel oracle n h1.2
    exact ⟨h2.trans h1.1, h3⟩

/-- The hooked run of a state that makes no call keeps its blocks. -/
theorem stepHN_callFree (costModel : CostModel) (oracle : Oracle) (hooks : Callee → Option CallHook) :
    ∀ (n : Nat) {s : State}, s.CallFree →
      (stepHN costModel oracle hooks n s).blocks = s.blocks ∧ (stepHN costModel oracle hooks n s).CallFree
  | 0, _, hs => ⟨rfl, hs⟩
  | n + 1, s, hs => by
    have h1 : (stepH costModel oracle hooks s).blocks = s.blocks ∧
        (stepH costModel oracle hooks s).CallFree := by
      unfold stepH; split
      · exact ⟨rfl, hs⟩
      · rw [hookAt_callFree hooks hs]; exact exec1_callFree costModel oracle hs
    obtain ⟨h2, h3⟩ := stepHN_callFree costModel oracle hooks n h1.2
    exact ⟨h2.trans h1.1, h3⟩

/-- A state that has finished with nothing pending is where every later step leaves it. -/
theorem nextN_done (costModel : CostModel) (oracle : Oracle) {s : State} (hc : s.cur = .skip)
    (hk : s.kont = []) : ∀ n, nextN costModel oracle n s = s
  | 0 => rfl
  | n + 1 => by
    have : next costModel oracle s = s := by
      obtain ⟨cur, kont, f, h, w, c, b⟩ := s
      simp only at hc hk; subst hc hk
      unfold next; split <;> rfl
    simp only [nextN, this]; exact nextN_done costModel oracle hc hk n

theorem stepHN_done (costModel : CostModel) (oracle : Oracle) (hooks : Callee → Option CallHook)
    {s : State} (hc : s.cur = .skip) (hk : s.kont = []) : ∀ n, stepHN costModel oracle hooks n s = s
  | 0 => rfl
  | n + 1 => by
    have : stepH costModel oracle hooks s = s := by
      obtain ⟨cur, kont, f, h, w, c, b⟩ := s
      simp only at hc hk; subst hc hk
      unfold stepH; split
      · rfl
      · simp only [hookAt]; rfl
    simp only [stepHN, this]; exact stepHN_done costModel oracle hooks hc hk n

/-- Code that makes no call reaches one frame and one memory: two of its reaches from the same frame
and memory, in blocks that are apart, end alike. -/
theorem Reaches.unique {run : RunSetting} {bl : Blocks} {st : Stmt} {f f₁ f₂ : Frame}
    {h h₁ h₂ : Heap} (hst : st.CallFree) (hsep : bl.Sep) {w : World} (hw : w.halted = false)
    (r₁ : Reaches run bl st f h f₁ h₁) (r₂ : Reaches run bl st f h f₂ h₂) : f₁ = f₂ ∧ h₁ = h₂ := by
  have a₁ := r₁ bl rfl rfl rfl [] w 0 hw
  have a₂ := r₂ bl rfl rfl rfl [] w 0 hw
  have hfree : State.CallFree ⟨st, [], f, h, w, 0, bl⟩ := ⟨hst, trivial⟩
  unfold ReachL ReachLG at a₁ a₂
  split at a₁
  · -- the closed run: both ends are states of one run that stays where it ends
    rename_i hh
    simp only [hh] at a₂
    obtain ⟨n₁, -, e₁⟩ := a₁
    obtain ⟨n₂, -, e₂⟩ := a₂
    have hS : ∀ n, SepN run n ⟨st, [], f, h, w, 0, bl⟩ := fun n k _ => by
      rw [(nextN_callFree run.costModel run.oracle k hfree).1]; exact hsep
    have e₁ := e₁ (hS _)
    have e₂ := e₂ (hS _)
    have key : ∀ {a b : Nat} {ta tb : State}, a ≤ b →
        nextN run.costModel run.oracle a ⟨st, [], f, h, w, 0, bl⟩ = ta →
        nextN run.costModel run.oracle b ⟨st, [], f, h, w, 0, bl⟩ = tb →
        ta.cur = .skip → ta.kont = [] → ta = tb := by
      intro a b ta tb hab ea eb hc hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [nextN_add, ea, nextN_done _ _ hc hk] at eb; exact eb
    rcases Nat.le_total n₁ n₂ with hl | hl
    · have := key hl e₁ e₂ rfl rfl; simp only [State.mk.injEq] at this; exact ⟨this.2.2.1, this.2.2.2.1⟩
    · have := key hl e₂ e₁ rfl rfl; simp only [State.mk.injEq] at this; exact ⟨this.2.2.1.symm, this.2.2.2.1.symm⟩
  · -- the hooked run: the same, up to the clock
    rename_i hooks hh
    simp only [hh] at a₂
    obtain ⟨n₁, -, e₁⟩ := a₁
    obtain ⟨n₂, -, e₂⟩ := a₂
    have hS : ∀ n, SepH run hooks n ⟨st, [], f, h, w, 0, bl⟩ := fun n k _ => by
      have hk := stepHN_callFree run.costModel run.oracle hooks k hfree
      exact ⟨by rw [hk.1]; exact hsep, hookSep_callFree hooks hk.2⟩
    obtain ⟨s₁, he₁, -, rfl⟩ := e₁ (hS _)
    obtain ⟨s₂, he₂, -, rfl⟩ := e₂ (hS _)
    have key : ∀ {a b : Nat} {ta tb : State}, a ≤ b →
        eraseClock (stepHN run.costModel run.oracle hooks a ⟨st, [], f, h, w, 0, bl⟩) = eraseClock ta →
        eraseClock (stepHN run.costModel run.oracle hooks b ⟨st, [], f, h, w, 0, bl⟩) = eraseClock tb →
        ta.cur = .skip → ta.kont = [] → eraseClock ta = eraseClock tb := by
      intro a b ta tb hab ea eb hc hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hc' := congrArg State.cur ea
      have hk' := congrArg State.kont ea
      simp only [eraseClock] at hc' hk'
      rw [stepHN_add, stepHN_done _ _ _ (hc'.trans hc) (hk'.trans hk)] at eb
      exact ea.symm.trans eb
    rcases Nat.le_total n₁ n₂ with hl | hl
    · have := key hl he₁ he₂ rfl rfl; simp only [eraseClock, State.mk.injEq] at this
      exact ⟨this.2.2.1, this.2.2.2.1⟩
    · have := key hl he₂ he₁ rfl rfl; simp only [eraseClock, State.mk.injEq] at this
      exact ⟨this.2.2.1.symm, this.2.2.2.1.symm⟩

/-- The entry code of a function compiled by its convention makes no call. -/
theorem paramEntry_callFree (cw bw : Nat → Bool) : ∀ (ps : List Ty) (o j : Nat),
    (paramEntry cw bw ps o j).CallFree
  | [], _, _ => trivial
  | _ :: ts, o, j => by
    refine ⟨paramEntry_callFree cw bw ts _ _, ?_⟩
    split <;> (try split) <;> (try split) <;> trivial

end Millipede.Flat

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-! ## The callee's side of a call by signature, for a result in words -/

/-- Every byte that a parameter of a function compiled by its convention may write lies in the
parameters' bytes of the function's block or in a copy passed by address. -/
theorem inW_sigParams {cw : Nat → Bool} (B : Nat) : ∀ (ps : List Ty) (ws : List UInt64) (o j x : Nat)
    (W : List Bool), InW ps (sigParamS cw B ps ws o j) W x →
    (B + o ≤ x ∧ x < B + o + ptrFrame cw ps j) ∨ ∃ y ∈ copyRanges cw ps ws j, InR y.1 y.2 x
  | [], _, _, _, _, _, hv => hv.elim
  | _ :: _, [], _, _, _, _, hv => hv.elim
  | t :: ts, w :: ws, o, j, x, W, hv => by
    rw [show ptrFrame cw (t :: ts) j = (if cw j then t.size else 8) + ptrFrame cw ts (j + 1) from rfl,
      copyRanges_cons]
    simp only [sigParamS, InW] at hv
    rcases hv with ⟨-, hin⟩ | hv
    · rw [SI.In_iff, SI.sz_none (by split <;> rfl)] at hin
      cases hc : cw j <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, InR] at hin ⊢
      · exact Or.inr ⟨(w.toNat, t.size), by simp, hin⟩
      · left; omega
    · rcases inW_sigParams B ts ws _ (j + 1) x W.tail hv with h | ⟨y, hy, hy'⟩
      · left; omega
      · exact Or.inr ⟨y, List.mem_append_right _ hy, hy'⟩

/-- A byte of the caller's blocks `bl` outside the ranges `lent` that the caller lends its callee. -/
def CallerOut (bl : Blocks) (lent : List (Nat × Nat)) (a : Nat) : Prop :=
  InLive bl a ∧ ∀ x ∈ lent, ¬ InR x.1 x.2 a

/-- The code of a function compiled by its convention, from its entry to the end of its body,
simulates the body when the body computes its result into the first free slots. From a pushed
block and frame at which the argument words hold the parameters (`SigEntryAt`), the entry code and
the lowered body reach the body's Core result: the slots from the first free one hold the value,
and every byte of the caller's blocks outside the copies passed by address is kept.

The entry runs by `fnSigEntry_mhyp`, whose memory is the entry code's (`Reaches.unique` against
`paramEntry_reaches`), so it changes only the parameters' bytes in the callee's own block
(`entryMem_out`). The body then runs by `lowerM_soundR`, and a caller's byte outside the copies is
protected in the callee's frame, since it lies outside the callee's block (`outside_callee`) and
outside every parameter's storage (`inW_sigParams`). -/
theorem fnSigWord_sim {run : RunSetting} {bl : Blocks} {c : SigConv} {ps : List Ty} {r : Ty}
    {body : Exp fnSigs ps r} {penv : Env ps} {ws : List UInt64} {G : Frame} {h : Heap} {w : World}
    {cs : Callees fnSigs} (O : SigBodyOk c body (.word (fnFrameSig c body).firstFree))
    (E : SigEntryAt run bl c body penv ws G h w cs) (hmem : body.memOk = true)
    (hk : body.HookOkR run cs) (K : List Kont) (cl : Nat) :
    MSimAt run (bl.push (fnFrameSig c body).data)
      ⟨.seq (paramEntry c.wordParam body.wordParam ps 0 0)
          (lowerM body (.word (fnFrameSig c body).firstFree)
            ⟨(fnFrameSig c body).paramLocs, (fnFrameSig c body).paramBytes + r.size,
              (fnFrameSig c body).paramBytes⟩ cs.targets),
        K, G, h, w, cl, Blocks.any⟩ K
      (fun v f _ => WordsRel r v f (fnFrameSig c body).firstFree)
      (CallerOut bl (copyRanges c.wordParam ps ws 0))
      (body.exec run.oracle cs.sems run.costModel cs.costs .copy penv w) := by
  -- the callee's block and the parameters' bytes in it
  have hb : (bl.push (fnFrameSig c body).data).cur.base.toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by
    simp [Blocks.push]
  have hsz : (bl.push (fnFrameSig c body).data).cur.size = (fnFrameSig c body).data := by simp [Blocks.push]
  have hpb : (fnFrameSig c body).paramBytes = ptrFrame c.wordParam ps 0 + (if c.retPtr then 8 else 0) := rfl
  have hdd : (fnFrameSig c body).data = (fnFrameSig c body).paramBytes + r.size + body.ownData := rfl
  have hpf : ptrFrame c.wordParam ps 0 ≤ (fnFrameSig c body).data := by rw [hdd, hpb]; omega
  obtain ⟨hcov, hle⟩ := Blocks.cov_cur hb E.sep (Nat.le_refl _)
  rw [hsz] at hcov hle
  have hlt := E.sep.2 _ List.mem_cons_self
  rw [hb, hsz] at hlt
  have hGB : (G BP).toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by rw [E.bp]; exact hb
  have hGB' : G BP = UInt64.ofNat (bl.calleeBase (fnFrameSig c body).data).toNat := by
    rw [E.bp, ← hb, UInt64.ofNat_toNat]
  have hwt : ∀ i, c.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true :=
    fun i hi => O.fits.words i (by simpa using hi)
  -- the entry's memory is the entry code's
  obtain ⟨G₁, hr₁, hout₁, -⟩ := paramEntry_reaches (run := run) (bl := bl.push (fnFrameSig c body).data)
    c.wordParam body.wordParam ps 0 0 G h hwt
    (by rw [hGB]; exact hcov.mono (by omega) (by omega)) (by rw [hGB]; omega)
  obtain ⟨G', h', hr, H⟩ := fnSigEntry_mhyp O E
  obtain ⟨rfl, rfl⟩ := Reaches.unique (paramEntry_callFree _ _ ps 0 0) E.sep E.notHalted hr₁ hr
  have hsound := lowerM_soundR run body hmem hk (.word (fnFrameSig c body).firstFree) _ _ penv K G₁
    (entryMem c.wordParam body.wordParam (G BP) G ps 0 0 h) w cl _ H
  refine MSimAt.reach E.notHalted hr₁ (hout₁ BP (Or.inl (by decide))) (fun a ha hl => ?_)
    (fun _ _ h => h.elim) (hsound.weaken (fun a ha => ?_) (fun _ h => h.elim))
  · -- the entry writes only the parameters' bytes in the callee's block
    have ho := outside_callee E.sep ha.1
    exact entryMem_out c.wordParam body.wordParam G _ hGB' h ps penv ws 0 0 h E.args E.arrived hwt (by omega) a
      (hl.lt64 E.sep) (by omega)
  · -- a caller's byte outside the copies is protected in the callee's frame
    obtain ⟨hl, hout⟩ := ha
    have ho := outside_callee E.sep hl
    simp only [Prot, FrameShape.sigCallee, Blocks.push, Tl.dsz, InR]
    refine ⟨by omega, by omega, fun hw' => ?_⟩
    rcases inW_sigParams _ ps ws 0 0 a _ hw' with h1 | ⟨y, hy, hy'⟩
    · omega
    · exact hout y hy hy'

/-- Slots from `k` that hold a value give, read by the return operands `retSlots`, the returned
words of a call by signature whose convention returns the result in words. -/
theorem sigRetAt_retSlots {c : SigConv} {r : Ty} {v : r.carrier} {rp : UInt64} {f : Frame} {k : Nat}
    {m : Heap} {w : World} (hc : c.retPtr = false) (hv : WordsRel r v f k) :
    SigRetAt c r v rp ⟨(retSlots k r.slotN).map (Operand.eval f), m, w⟩ := by
  simp only [SigRetAt, hc, Bool.false_eq_true, ↓reduceIte]
  refine ⟨(retSlots_eval f k r.slotN).1, ?_⟩
  obtain ⟨B, hB, hW⟩ := hv
  refine ⟨B, hB, wordsAt_iff.2 fun j hj => ?_⟩
  simp only [Frame.ofList, Nat.zero_add]
  rw [(retSlots_eval f k r.slotN).2 j hj]
  exact wordsAt_iff.1 hW j hj

end Millipede.Flat
