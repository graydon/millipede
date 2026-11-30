module

public import Millipede.Link.OpenLocal
public import Millipede.Object.Renumber

@[expose] public section

/-!
# A module's functions inside a larger program

Modules compiled one at a time are put together into one program, in which each module's
functions follow those of the modules before it and each call names its callee's number in that
program. A function of a module then runs, in the program's open semantics, as it runs in the
module's own view. `Glued P Q I J π` states the correspondence: program `Q` holds each
function of `P` that is not an import at its number `π i`, with its calls renamed, each import
that such a function calls is the same import of `Q` at its new number, and the view's data region
is the program's.

`orun_glued` shows that each state of an open run of `P` from one of its own functions, renumbered,
is a state of the open run of `Q`, and `oreturns_glued` that an open call of `P` that returns is
an open call of `Q` that returns with the same outcome and clock. In the program that the modules
make together, the imports of a module are the functions of the modules before it, and
`orun_closed` then turns the open run of `Q` into its closed run.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-- Program `Q` with the imports `J` holds the functions of program `P` with the imports `I`,
renumbered by `renumbering`, and the two programs have one data region (proof-only). Each function
`i` of `P` that is not an import sits at `renumbering i` in `Q` with its calls renamed, and each
callee of such a function is the same import at its new number in `Q`, or a function in both. -/
structure Glued (P Q : Lin.Prog) (I J : ImpMap) (renumbering : Nat → Nat) : Prop where
  funs : ∀ i fn, I i = none → P.funs[i]? = some fn → ∃ n, Q.funs[renumbering i]? = some (fn.renN renumbering n)
  calls : ∀ i fn, I i = none → P.funs[i]? = some fn → ∀ g args d, Instr.call g args d ∈ fn.code →
    J (renumbering g) = I g
  mem : P.mem = Q.mem

/-- The running function and every suspended function of `s` are functions of the program, not
imports. -/
def OwnState (I : ImpMap) (s : State) : Prop :=
  I s.fn = none ∧ ∀ a ∈ s.stack, I a.fn = none

namespace Glued

variable {P Q : Lin.Prog} {I J : ImpMap} {renumbering : Nat → Nat} {D : UInt64}

/-- A step of Lin keeps the running function and the suspended ones functions of the program,
when calls of imports are taken out. -/
theorem exec_own {costModel : CostModel} {oracle : Oracle} {fn : Lin.Fn} {i : Instr} {s s' : State}
    (hs : OwnState I s) (hc : ∀ g args d, i = .call g args d → I g = none)
    (h : Lin.exec costModel D oracle fn i s = some s') : OwnState I s' := by
  cases i <;> simp only [Lin.exec, Option.some.injEq] at h
  case call g args d =>
    subst h
    refine ⟨hc g args d rfl, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hs.1
    · exact hs.2 a ha
  case ret =>
    split at h
    · cases h
    · rename_i a st hst
      cases h
      exact ⟨hs.2 a (by simp [hst]), fun x hx => hs.2 x (by simp [hst, hx])⟩
  all_goals (subst h; exact hs)

/-- One step of the open semantics of `P` from a state of its own functions is matched, under
the renumbering, by one step of the open semantics of `Q`. -/
theorem ostep (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {s s' : State}
    (hs : OwnState I s) (h : ostep costModel D P I oracle s = some s') :
    OwnState I s' ∧ ostep costModel D Q J oracle (s.ren renumbering) = some (s'.ren renumbering) := by
  unfold X64.ostep at h ⊢
  by_cases hw : s.world.halted = true
  · simp only [hw, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hs, by simp [Lin.State.ren, hw]⟩
  have hw' : s.world.halted = false := Bool.eq_false_iff.2 hw
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Lin.State.ren, hw, Bool.false_eq_true, ↓reduceIte]
  cases himp : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    rw [himp] at h
    cases h
    obtain ⟨fn, g, hf, hc, hI⟩ := impAt_eq_some.1 himp
    obtain ⟨n, hq⟩ := G.funs _ _ hs.1 hf
    have hJ : J (renumbering g) = some im := (G.calls _ _ hs.1 hf g args d (List.mem_of_getElem? hc)).trans hI
    have : impAt Q J { s with fn := renumbering s.fn, stack := s.stack.map (Lin.Act.ren renumbering) } =
        some (im, args, d) :=
      impAt_eq_some.2 ⟨_, renumbering g, hq, by simp [Lin.Fn.renN, hc, Lin.Instr.ren], hJ⟩
    rw [this]
    exact ⟨hs, rfl⟩
  | none =>
    rw [himp] at h
    obtain ⟨fn, i, hf, hi, hm, he⟩ := step_inv hw' h
    obtain ⟨n, hq⟩ := G.funs _ _ hs.1 hf
    have hcall : ∀ g args d, i = .call g args d → I g = none := by
      intro g args d hgi
      subst hgi
      cases hg : I g with
      | none => rfl
      | some im =>
        have := impAt_eq_some.2 ⟨fn, g, hf, hi, hg⟩
        rw [himp] at this; cases this
    have hq' : impAt Q J { s with fn := renumbering s.fn, stack := s.stack.map (Lin.Act.ren renumbering) } = none := by
      cases i with
      | call g args d =>
        have hJ : J (renumbering g) = none :=
          (G.calls _ _ hs.1 hf g args d (List.mem_of_getElem? hi)).trans (hcall g args d rfl)
        simp [impAt, hq, Lin.Fn.renN, hi, Lin.Instr.ren, hJ]
      | _ => simp [impAt, hq, Lin.Fn.renN, hi, Lin.Instr.ren]
    rw [hq']
    refine ⟨exec_own hs hcall he, ?_⟩
    have hstep := Lin.step_fetch (costModel := costModel) (D := D) (oracle := oracle)
      (s := s.ren renumbering) (fn := fn.renN renumbering n) (i := i.ren renumbering) hw' hq
      (by simp [Lin.Fn.renN, Lin.State.ren, hi])
      (by rw [Lin.Instr.memOk_ren, ← G.mem]; exact hm)
    simp only [Lin.State.ren] at hstep
    rw [hstep]
    have := Lin.exec_ren renumbering n costModel D oracle fn i s
    rw [he] at this
    exact this

/-- An open run of `P` from a state of its own functions is, renumbered, an open run of `Q`. -/
theorem orun (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} :
    ∀ (n : Nat) {s s' : State}, OwnState I s → (osem costModel D P I).run oracle s n = some s' →
      OwnState I s' ∧ (osem costModel D Q J).run oracle (s.ren renumbering) n = some (s'.ren renumbering)
  | 0, _, _, hs, h => by cases h; exact ⟨hs, rfl⟩
  | n + 1, s, s', hs, h => by
    rw [Sem.run_succ] at h ⊢
    cases h₁ : X64.ostep costModel D P I oracle s with
    | none => change (X64.ostep costModel D P I oracle s).bind _ = _ at h; rw [h₁] at h; cases h
    | some s₁ =>
      change (X64.ostep costModel D P I oracle s).bind _ = _ at h
      rw [h₁, Option.bind_some] at h
      obtain ⟨hs₁, hq⟩ := G.ostep hs h₁
      have hq' : (osem costModel D Q J).step oracle (s.ren renumbering) = some (s₁.ren renumbering) := hq
      rw [hq', Option.bind_some]
      exact G.orun n hs₁ h

/-- An open call of a function of `P` that returns is an open call of its function in `Q` that
returns with the same outcome and clock. -/
theorem oreturns (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {g : Nat} (hg : I g = none)
    {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (hr : OReturns costModel D P I oracle g f h w o clk) : OReturns costModel D Q J oracle (renumbering g) f h w o clk := by
  obtain ⟨n, s, hrun, hclk, hmem, hwo, hend⟩ := hr
  obtain ⟨hown, hq⟩ := G.orun n (s := linEntry g f h w) ⟨hg, by simp [linEntry]⟩ hrun
  refine ⟨n, s.ren renumbering, hq, hclk, hmem, hwo, ?_⟩
  rcases hend with hh | ⟨fn, hst, hf, hi, hrets⟩
  · exact .inl hh
  · obtain ⟨m, hq'⟩ := G.funs _ _ hown.1 hf
    refine .inr ⟨fn.renN renumbering m, by simp [Lin.State.ren, hst], hq', ?_, hrets⟩
    simp [Lin.Fn.renN, Lin.State.ren, hi, Lin.Instr.ren]


/-- The function at `renumbering i` in `Q` is the renamed function `i` of `P`, so a call there is a
renamed call of `P`. -/
theorem call_ren {i : Nat} {fn0 fn : Lin.Fn} {m : String} {renumbering : Nat → Nat} {Q : Lin.Prog}
    (hq : Q.funs[renumbering i]? = some (fn0.renN renumbering m)) (hf : Q.funs[renumbering i]? = some fn) {pc G' : Nat}
    {args : List Operand} {d : Nat} (hc : fn.code[pc]? = some (.call G' args d)) :
    ∃ g', fn0.code[pc]? = some (.call g' args d) ∧ renumbering g' = G' := by
  rw [hq] at hf; cases hf
  simp only [Lin.Fn.renN, List.getElem?_map, Option.map_eq_some_iff] at hc
  obtain ⟨i0, h0, he⟩ := hc
  cases i0 <;> simp [Lin.Instr.ren] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨_, h0, rfl⟩

/-- A running state that takes a step of the open semantics runs a function of the program. -/
theorem ostep_funs {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' : State} (hw : s.world.halted = false) (h : X64.ostep costModel D P I oracle s = some s') :
    ∃ fn, P.funs[s.fn]? = some fn := by
  unfold X64.ostep at h
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  cases himp : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    obtain ⟨fn, -, hf, -⟩ := impAt_eq_some.1 himp
    exact ⟨fn, hf⟩
  | none =>
    rw [himp] at h
    obtain ⟨fn, -, hf, -⟩ := step_inv hw h
    exact ⟨fn, hf⟩

/-- Every call of an import in the open run of `Q` from the renumbered entry of an open call of `P`
that returns is answered, when every call of an import in the open run of `P` is answered at its
renumbered callee. Up to the call's return the run of `Q` is the renumbered run of `P`, and
after it the run of `Q` takes no further step or stays halted. -/
theorem answered (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {g : Nat} (hg : I g = none)
    {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (hr : OReturns costModel D P I oracle g f h w o clk)
    (HV : ∀ k y fn g' args d im, (osem costModel D P I).run oracle (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    AnsweredFrom costModel D Q J oracle (linEntry (renumbering g) f h w) := by
  intro k x fn G' args d im hk hxw hf hc hJ
  obtain ⟨n, s, hrun, -, -, -, hend⟩ := hr
  have hent : (linEntry g f h w).ren renumbering = linEntry (renumbering g) f h w := by
    simp [linEntry, Lin.State.ren]
  have h0 : OwnState I (linEntry g f h w) := ⟨hg, by simp [linEntry]⟩
  -- the state `x` is a renamed state `y` of `P`'s run that steps, or the run's last state
  obtain ⟨k', y, hy, rfl, hstep⟩ : ∃ k' y, (osem costModel D P I).run oracle (linEntry g f h w) k' = some y ∧
      x = y.ren renumbering ∧ ((∃ y', X64.ostep costModel D P I oracle y = some y') ∨ y = s) := by
    rcases Nat.lt_or_ge k n with hkn | hnk
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
        (Sem.run_isSome_of_le (Nat.succ_le_of_lt hkn) (by rw [hrun]; rfl))
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, (osem costModel D P I).run oracle (linEntry g f h w) k = some y₁ :=
        Option.isSome_iff_exists.1 (Sem.run_isSome_of_le (Nat.le_succ k) (by rw [hy]; rfl))
      have hq := (G.orun k h0 hy₁).2
      rw [hent, hk] at hq
      refine ⟨k, y₁, hy₁, (Option.some.inj hq), .inl ?_⟩
      rw [Sem.run_succ_right, hy₁, Option.bind_some] at hy
      exact ⟨y, hy⟩
    · have hq := (G.orun n h0 hrun).2
      rw [hent] at hq
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [Sem.run_add_of hq] at hk
      have hfin : OFinal Q (s.ren renumbering) := by
        rcases hend with hh | ⟨fn1, hst, hf1, hi1, -⟩
        · exact .inl hh
        · obtain ⟨m, hq1⟩ := G.funs _ _ (G.orun n h0 hrun).1.1 hf1
          exact .inr ⟨_, by simp [Lin.State.ren, hst], hq1,
            by simp [Lin.Fn.renN, Lin.State.ren, hi1, Lin.Instr.ren]⟩
      exact ⟨n, s, hrun, orun_from_final hfin hk, .inr rfl⟩
  have hown := (G.orun k' h0 hy).1
  have hyw : y.world.halted = false := hxw
  obtain ⟨fn0, hf0⟩ : ∃ fn0, P.funs[y.fn]? = some fn0 := by
    rcases hstep with ⟨y', hy'⟩ | rfl
    · exact ostep_funs hyw hy'
    · rcases hend with hh | ⟨fn1, -, hf1, -⟩
      · rw [hh] at hyw; cases hyw
      · exact ⟨fn1, hf1⟩
  obtain ⟨m, hq0⟩ := G.funs _ _ hown.1 hf0
  obtain ⟨g', hc0, rfl⟩ := call_ren hq0 hf hc
  exact HV k' y fn0 g' args d im hy hyw hf0 hc0 hJ

/-- Every call of an import in the open run of `Q` from the renumbered entry of `P`'s open run is
answered before step `n`, when the open run of `P` takes `n` steps and every call of an import that
it makes before step `n` is answered at its renumbered callee. Before step `n` the run of `Q` is the
renumbered run of `P`. -/
theorem answered_below (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {g : Nat}
    (hg : I g = none) {f : Frame} {h : Heap} {w : World} {n : Nat} {s : State}
    (hrun : (osem costModel D P I).run oracle (linEntry g f h w) n = some s)
    (HV : ∀ k y fn g' args d im, k < n → (osem costModel D P I).run oracle (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    AnsweredBelow costModel D Q J oracle (linEntry (renumbering g) f h w) n := by
  intro k x fn G' args d im hkn hk hxw hf hc hJ
  have hent : (linEntry g f h w).ren renumbering = linEntry (renumbering g) f h w := by
    simp [linEntry, Lin.State.ren]
  have h0 : OwnState I (linEntry g f h w) := ⟨hg, by simp [linEntry]⟩
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1
    (Sem.run_isSome_of_le (Nat.succ_le_of_lt hkn) (by rw [hrun]; rfl))
  obtain ⟨y, hy⟩ : ∃ y, (osem costModel D P I).run oracle (linEntry g f h w) k = some y :=
    Option.isSome_iff_exists.1 (Sem.run_isSome_of_le (Nat.le_succ k) (by rw [hy']; rfl))
  obtain ⟨hown, hq⟩ := G.orun k h0 hy
  rw [hent, hk] at hq
  cases hq
  rw [Sem.run_succ_right, hy, Option.bind_some] at hy'
  have hyw : y.world.halted = false := hxw
  obtain ⟨fn0, hf0⟩ := ostep_funs hyw hy'
  obtain ⟨m, hq0⟩ := G.funs _ _ hown.1 hf0
  obtain ⟨g', hc0, rfl⟩ := call_ren hq0 hf hc
  exact HV k y fn0 g' args d im hkn hy hyw hf0 hc0 hJ

/-- Each state that the open run of `P` from one of its own functions reaches is, renumbered, a
state that the closed run of `Q` reaches, or both have halted alike, when every call of an import
in the open run of `P` is answered at its renumbered callee. -/
theorem orun_closed (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {g : Nat}
    (hg : I g = none) {f : Frame} {h : Heap} {w : World} {n : Nat} {s : State}
    (hrun : (osem costModel D P I).run oracle (linEntry g f h w) n = some s)
    (HV : ∀ k y fn g' args d im, (osem costModel D P I).run oracle (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    ∃ m t, (Lin.sem costModel D Q).run oracle (linEntry (renumbering g) f h w) m = some t ∧ Same (s.ren renumbering) t := by
  have hent : (linEntry g f h w).ren renumbering = linEntry (renumbering g) f h w := by
    simp [linEntry, Lin.State.ren]
  have hq := (G.orun n ⟨hg, by simp [linEntry]⟩ hrun).2
  rw [hent] at hq
  exact orun_closed_below (G.answered_below hg hrun fun k y fn g' args d im _ => HV k y fn g' args d im)
    n _ (Nat.le_refl n) hq

/-- A call of an import at the renumbered state of a state `s` of `P`'s own functions is answered
in `Q` when the call of `P` that it renames is answered at its renumbered callee. -/
theorem answeredAt (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {s : State}
    (hs : OwnState I s) (hf : ∃ fn, P.funs[s.fn]? = some fn)
    (HV : ∀ fn g' args d im, s.world.halted = false → P.funs[s.fn]? = some fn →
      fn.code[s.pc]? = some (.call g' args d) → J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval s.frame)) s.mem s.world) :
    ∀ fn G' args d im, (s.ren renumbering).world.halted = false → Q.funs[(s.ren renumbering).fn]? = some fn →
      fn.code[(s.ren renumbering).pc]? = some (.call G' args d) → J G' = some im →
      im.Answers costModel D Q oracle G' (args.map (Operand.eval (s.ren renumbering).frame)) (s.ren renumbering).mem
        (s.ren renumbering).world := by
  intro fn G' args d im hw hq hc hJ
  obtain ⟨fn0, hf0⟩ := hf
  obtain ⟨m, hq0⟩ := G.funs _ _ hs.1 hf0
  obtain ⟨g', hc0, rfl⟩ := call_ren hq0 hq hc
  exact HV fn0 g' args d im hw hf0 hc0 hJ

/-- One open step of `P` from a state of its own functions, whose renumbered state a closed state
`u` of `Q` shows the same, is matched by at least one closed step of `Q` from `u` to a state that
shows the same as the next open state renumbered, when a call of an import at the state is answered
at its renumbered callee. Every closed state strictly between has an activation suspended. -/
theorem ostep_align (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {s s' u : State}
    (hs : OwnState I s) (hst : Same (s.ren renumbering) u)
    (HV : ∀ fn g' args d im, s.world.halted = false → P.funs[s.fn]? = some fn →
      fn.code[s.pc]? = some (.call g' args d) → J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval s.frame)) s.mem s.world)
    (h : X64.ostep costModel D P I oracle s = some s') :
    ∃ j u', 0 < j ∧ (Lin.sem costModel D Q).run oracle u j = some u' ∧ Same (s'.ren renumbering) u' ∧
      ∀ i x, 0 < i → i < j → (Lin.sem costModel D Q).run oracle u i = some x → x.stack ≠ [] := by
  obtain ⟨-, hq⟩ := G.ostep hs h
  refine ostep_closed hst (fun fn G' args d im hw hf hc hJ => ?_) hq
  exact G.answeredAt hs (ostep_funs hw h) HV fn G' args d im hw hf hc hJ

/-- A running state of `P`'s own functions that runs a function of `P` steps in the open
semantics of `P` when its renumbered state steps in the closed semantics of `Q`. -/
theorem ostep_isSome (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle}
    {s : State} (hs : OwnState I s) (hf : ∃ fn, P.funs[s.fn]? = some fn)
    (hq : (Lin.step costModel D Q oracle (s.ren renumbering)).isSome) : (X64.ostep costModel D P I oracle s).isSome := by
  unfold X64.ostep
  split
  · rfl
  rename_i hw
  split
  · rfl
  obtain ⟨fn, hf⟩ := hf
  obtain ⟨n, hqf⟩ := G.funs _ _ hs.1 hf
  have hw' : s.world.halted = false := Bool.eq_false_iff.2 hw
  cases hi : fn.code[s.pc]? with
  | none =>
    exfalso
    simp [Lin.step, Lin.State.ren, hw', hqf, Lin.Fn.renN, hi] at hq
  | some i =>
    have hc : (fn.renN renumbering n).code[(s.ren renumbering).pc]? = some (i.ren renumbering) := by
      simp [Lin.Fn.renN, Lin.State.ren, hi]
    by_cases hmo : i.memOk D P.mem s.frame = true
    · rw [Lin.step_fetch hw' hf hi hmo]
      rw [Lin.step_fetch (s := s.ren renumbering) hw' hqf hc (by rw [Lin.Instr.memOk_ren, ← G.mem]; exact hmo),
        Lin.exec_ren] at hq
      simpa using hq
    · exfalso
      have hw2 : (s.ren renumbering).world.halted = false := hw'
      simp only [Lin.step, hw2, Bool.false_eq_true, ↓reduceIte] at hq
      simp only [Lin.State.ren] at hq
      simp [hqf, Lin.Fn.renN, hi, Lin.Instr.memOk_ren, ← G.mem, hmo] at hq

end Glued

/-- The running function and every suspended function of `s` are functions of `P`. -/
def FnsIn (P : Lin.Prog) (s : State) : Prop :=
  s.fn < P.funs.length ∧ ∀ a ∈ s.stack, a.fn < P.funs.length

/-- An open step from a state of a module's own functions keeps every function of the state a
function of the module, because a function of the module calls only functions before it. -/
theorem ostep_fnsIn {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {oracle : Oracle}
    (hd : CallsDownOpen P I) {s s' : State} (hs : FnsIn P s) (ho : I.length ≤ s.fn)
    (h : X64.ostep costModel D P I oracle s = some s') : FnsIn P s' := by
  unfold X64.ostep at h
  split at h
  · cases h; exact hs
  split at h
  · cases h; exact hs
  rename_i hw _ _
  obtain ⟨fn, i, hf, hi, -, he⟩ := step_inv (Bool.eq_false_iff.2 hw) h
  cases i <;> simp only [Lin.exec, Option.some.injEq] at he
  case call g args d =>
    subst he
    have h1 := hd s.fn fn ho hf g args d (List.mem_of_getElem? hi)
    refine ⟨by have := hs.1; simp only; omega, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hs.1
    · exact hs.2 a ha
  case ret =>
    split at he
    · cases he
    · rename_i a st hst
      cases he
      exact ⟨hs.2 a (by simp [hst]), fun x hx => hs.2 x (by simp [hst, hx])⟩
  all_goals (subst he; exact hs)

/-- The open run of `P` with the imports from `s₀` follows the closed run of `Q` under the
renumbering `renumbering`, both with the data region at `D` (proof-only). Each open step from a
state that the run reaches, whose renumbered state a closed state shows the same, is matched by at
least one closed step to a state that shows the same as the next open state renumbered, and every
closed state strictly between has an activation suspended. -/
def Follows (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) (Q : Lin.Prog)
    (renumbering : Nat → Nat) (oracle : Oracle) (s₀ : State) : Prop :=
  ∀ n s s' u, (osem costModel D P I).run oracle s₀ n = some s → X64.ostep costModel D P I oracle s = some s' →
    Same (s.ren renumbering) u →
    ∃ j u', 0 < j ∧ (Lin.sem costModel D Q).run oracle u j = some u' ∧ Same (s'.ren renumbering) u' ∧
      ∀ i x, 0 < i → i < j → (Lin.sem costModel D Q).run oracle u i = some x → x.stack ≠ []

namespace Glued

variable {P Q : Lin.Prog} {I : List Imp} {J : ImpMap} {renumbering : Nat → Nat} {D : UInt64}

/-- The open run of `P` from the entry of one of its own functions follows the closed run of `Q`,
when every call of an import in the open run of `P` is answered at its renumbered callee. -/
theorem follows (G : Glued P Q I J renumbering) {costModel : CostModel} {oracle : Oracle} {g : Nat}
    (hg : I.length ≤ g) {f : Frame} {h : Heap} {w : World}
    (HV : ∀ k y fn g' args d im, (osem costModel D P I).run oracle (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    Follows costModel D P I Q renumbering oracle (linEntry g f h w) := by
  intro n s s' u hn hs hst
  have hgI : Imp.ofList I g = none := by simpa using hg
  exact G.ostep_align (G.orun n ⟨hgI, by simp [linEntry]⟩ hn).1 hst (HV n s · · · · · hn) hs

/-- Every state of the open run of `P` from the entry of one of its functions runs and suspends
functions of `P` that are not imports, when every function of `P` calls only functions before
it. -/
theorem orun_fnsIn (G : Glued P Q I J renumbering) (hd : CallsDownOpen P I) {costModel : CostModel}
    {oracle : Oracle} {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length) {f : Frame} {h : Heap}
    {w : World} : ∀ n s, (osem costModel D P I).run oracle (linEntry g f h w) n = some s →
      FnsIn P s ∧ OwnState I s := by
  have hgI : Imp.ofList I g = none := by simpa using hg
  intro n
  induction n with
  | zero =>
    intro s hs; cases hs
    exact ⟨⟨hgl, by simp [linEntry]⟩, hgI, by simp [linEntry]⟩
  | succ n ih =>
    intro s' hs'
    rw [Sem.run_succ_right] at hs'
    cases hn : (osem costModel D P I).run oracle (linEntry g f h w) n with
    | none => simp [hn] at hs'
    | some s =>
      rw [hn, Option.bind_some] at hs'
      obtain ⟨h1, h2⟩ := ih s hn
      exact ⟨ostep_fnsIn hd h1 (by simpa using h2.1) hs', (G.ostep h2 hs').1⟩

/-- Each state of the open run of `P` from the entry of one of its functions runs a function of
`P` that `Q` holds renumbered at its number. -/
theorem orun_funs (G : Glued P Q I J renumbering) (hd : CallsDownOpen P I) {costModel : CostModel}
    {oracle : Oracle} {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length) {f : Frame} {h : Heap}
    {w : World} {n : Nat} {s : State} (hn : (osem costModel D P I).run oracle (linEntry g f h w) n = some s) :
    ∃ fn m, P.funs[s.fn]? = some fn ∧ Q.funs[renumbering s.fn]? = some (fn.renN renumbering m) := by
  obtain ⟨hF, hO⟩ := G.orun_fnsIn hd hg hgl n s hn
  obtain ⟨m, hm⟩ := G.funs _ _ hO.1 (List.getElem?_eq_getElem hF.1)
  exact ⟨_, m, List.getElem?_eq_getElem hF.1, hm⟩

/-- The open run of `P` from the entry of one of its functions never gets stuck when the closed
run of `Q` from the renumbered entry never does, every
function of `P` calls only functions before it, and every call of an import in the open run of
`P` is answered at its renumbered callee. Each state of the open run runs functions of `P`, so
when it is stuck its renumbered state, which the closed run reaches, is stuck as well. -/
theorem neverStuck (G : Glued P Q I J renumbering) (hd : CallsDownOpen P I)
    {costModel : CostModel} {oracle : Oracle} {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length)
    {f : Frame} {h : Heap} {w : World}
    (HV : ∀ k y fn g' args d im, (osem costModel D P I).run oracle (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval y.frame)) y.mem y.world)
    (hN : (Lin.sem costModel D Q).NeverStuck oracle (linEntry (renumbering g) f h w)) :
    (osem costModel D P I).NeverStuck oracle (linEntry g f h w) := by
  have hgI : Imp.ofList I g = none := by simpa using hg
  have hinv := G.orun_fnsIn hd hg hgl (costModel := costModel) (D := D) (oracle := oracle) (f := f) (h := h) (w := w)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Sem.run_succ_right]
    obtain ⟨s, hn⟩ := Option.isSome_iff_exists.1 ih
    rw [hn, Option.bind_some]
    obtain ⟨hF, hO⟩ := hinv n s hn
    obtain ⟨m, u, hm', hst⟩ := G.orun_closed hgI hn HV
    show (X64.ostep costModel D P I oracle s).isSome
    by_cases hw : s.world.halted = true
    · simp [X64.ostep, hw]
    · obtain rfl : u = s.ren renumbering := hst.resolve_right fun ⟨hh, _⟩ => hw hh
      have hq := hN (m + 1)
      rw [Sem.run_succ_right, hm', Option.bind_some] at hq
      exact G.ostep_isSome hO ⟨_, List.getElem?_eq_getElem hF.1⟩ hq

end Glued

/-- An open call that returns is the Lin call of the same function, with the same outcome and
clock, when every call of an import that it makes is answered by the imported function's Lin
call. -/
theorem oreturns_closed {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {J : ImpMap} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (H : AnsweredFrom costModel D Q J oracle (linEntry g f h w)) (hr : OReturns costModel D Q J oracle g f h w o clk) :
    LinReturns costModel D Q oracle g f h w o clk := by
  obtain ⟨n, s, hrun, hclk, hmem, hwo, hend⟩ := hr
  obtain ⟨m, t, hm, hst⟩ := orun_closed H n s hrun
  rcases hst with rfl | ⟨hh, htw, htm, htc⟩
  · exact ⟨m, t, hm, hclk, hmem, hwo, hend⟩
  · exact ⟨m, t, hm, htc.trans hclk, htm.trans hmem, htw.trans hwo, .inl (by rw [htw]; exact hh)⟩

/-- An open call of function `g` that returns from frame `f`, and whose calls of imports meet
their preconditions, returns with the same outcome and clock from every frame that agrees with `f`
on the locations live at `g`'s entry, and its calls of imports from that frame meet their
preconditions, when each import reads only its live argument words and returns its stub's number of
words. -/
theorem oreturns_move {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp}
    {lf : RegAlloc.LiveFn} {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv)
    (hI : ImpsFlex P lf I) {oracle : Oracle} {g : Nat} {f f' : Frame}
    (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Heap} {w : World} {o : Outcome}
    {clk : Nat} (h1 : OReturns costModel D P I oracle g f h w o clk)
    (hC : CallsMeet costModel D P I oracle (linEntry g f h w)) :
    OReturns costModel D P I oracle g f' h w o clk ∧ CallsMeet costModel D P I oracle (linEntry g f' h w) := by
  obtain ⟨n, s, hr, hclk, hmem, hwo, hend⟩ := h1
  have hfs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  refine ⟨?_, callsMeet_flex hI (orel_entry hlv hag h w) hC hr hfs⟩
  obtain ⟨u, hu, hR⟩ := orun_flex hI n (orel_entry hlv hag h w) hC hr
  have hRw : u.world = s.world ∧ u.mem = s.mem ∧ u.clock = s.clock := by
    rcases hR with hR | ⟨-, hw, hm, hc⟩
    · obtain ⟨-, -, hwu⟩ := (RegAlloc.Live.flex P lf).same hR
      exact ⟨hwu, (R_mem hR).1, (R_mem hR).2⟩
    · exact ⟨hw, hm, hc⟩
  have hc : u.clock = clk := by rw [hRw.2.2, hclk]
  have hm : u.mem = o.bytes := by rw [hRw.2.1, hmem]
  have hwu : u.world = o.world := by rw [hRw.1, hwo]
  by_cases hh : u.world.halted = true
  · exact ⟨n, u, hu, hc, hm, hwu, .inl hh⟩
  obtain ⟨fn, hst, hf, hi⟩ := (hR.final hfs).resolve_left hh
  have h2 : OReturns costModel D P I oracle g f' h w ⟨fn.ret.map (·.eval u.frame), o.bytes, o.world⟩ clk :=
    ⟨n, u, hu, hc, hm, hwu, .inr ⟨fn, hst, hf, hi, rfl⟩⟩
  have hrets := (oreturns_flex hlv hI hag ⟨n, s, hr, hclk, hmem, hwo, hend⟩ hC h2).2.2.2
    (by rw [← hwu]; exact Bool.eq_false_iff.2 hh)
  exact ⟨n, u, hu, hc, hm, hwu, .inr ⟨fn, hst, hf, hi, hrets.symm⟩⟩

end Millipede.Comp.X64
