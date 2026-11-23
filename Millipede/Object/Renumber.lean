import Millipede.RegAlloc.Lock

/-!
# Renumbering the functions of a Lin program

A program compiled module by module places its functions in another order than the whole-program
compile, so function `i` of the linearized program becomes function `π i` of the program that the
modules make together, and every call names the callee's new number. `Renum P Q π` states this:
`Q` holds each function of `P` at its new number with its calls renamed and under any name, the
entry and the data region are kept, and a call still goes to a function with a smaller number. `Q`
may hold further functions, which `P`'s functions never call. `Renum.lock` is the lock-step
refinement of `P` by a well-formed `Q`, whose relation renames the running function and the
function of every suspended activation. `Renum.check` decides `Renum`. The stack bound of `Q` equals
that of `P`, because a function's need is its frame plus the largest need of its callees, which
the renaming keeps.
-/

namespace Millipede.Lin

open Flat (Operand)

/-- The instruction with a call's callee `g` renamed to `π g`. -/
def Instr.ren (π : Nat → Nat) : Instr → Instr
  | .call g args d => .call (π g) args d
  | i => i

/-- The function with every call renamed by `π`. -/
def Fn.ren (π : Nat → Nat) (fn : Fn) : Fn := { fn with code := fn.code.map (Instr.ren π) }

/-- The function with every call renamed by `π` and the name `n`, which no step reads. -/
def Fn.renN (π : Nat → Nat) (n : String) (fn : Fn) : Fn :=
  { fn with name := n, code := fn.code.map (Instr.ren π) }

/-- The activation with its function renamed by `π`. -/
def Act.ren (π : Nat → Nat) (a : Act) : Act := { a with fn := π a.fn }

/-- The state with its running function and every suspended function renamed by `π`. -/
def State.ren (π : Nat → Nat) (s : State) : State :=
  { s with fn := π s.fn, stack := s.stack.map (Act.ren π) }

@[simp] theorem Instr.memOk_ren (π : Nat → Nat) (M : Nat) (fr : Flat.Frame) (i : Instr) :
    (i.ren π).memOk M fr = i.memOk M fr := by
  cases i <;> rfl

/-- Executing a renamed instruction of a renamed function in a renamed state renames the result. -/
theorem exec_ren (π : Nat → Nat) (n : String) (κ : CostModel) (ω : Oracle) (fn : Fn) (i : Instr)
    (s : State) : exec κ ω (fn.renN π n) (i.ren π) (s.ren π) = (exec κ ω fn i s).map (State.ren π) := by
  cases i with
  | ret =>
    simp only [exec, State.ren, Instr.ren, Fn.renN]
    cases s.stack <;> rfl
  | _ => rfl

/-- `Q` holds each function `i` of `P` at number `π i`, with its calls renamed and under any name,
the entry and the data region are kept, and a call goes to a smaller number in both. -/
structure Renum (P Q : Prog) (π : Nat → Nat) : Prop where
  funs : ∀ i fn, P.funs[i]? = some fn → ∃ n, Q.funs[π i]? = some (fn.renN π n)
  main : Q.main = π P.main
  mem : Q.mem = P.mem
  down : ∀ i fn, P.funs[i]? = some fn → ∀ g a d, Instr.call g a d ∈ fn.code → g < i ∧ π g < π i
  mainLt : P.main < P.funs.length

namespace Renum

variable {P Q : Prog} {π : Nat → Nat}

theorem step_ren (h : Renum P Q π) {κ : CostModel} {ω : Oracle} {s s' : State}
    (hs : Lin.step κ P ω s = some s') : Lin.step κ Q ω (s.ren π) = some (s'.ren π) := by
  unfold Lin.step at hs ⊢
  by_cases hw : s.world.halted = true
  · simp only [hw, ↓reduceIte, Option.some.injEq] at hs
    subst hs; simp [State.ren, hw]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hs
    simp only [State.ren, hw, Bool.false_eq_true, ↓reduceIte]
    cases hf : P.funs[s.fn]? with
    | none => rw [hf] at hs; cases hs
    | some fn =>
      simp only [hf] at hs
      obtain ⟨n, hq⟩ := h.funs _ _ hf
      rw [hq]
      simp only [Fn.renN, List.getElem?_map]
      cases hc : fn.code[s.pc]? with
      | none => simp only [hc] at hs; cases hs
      | some i =>
        simp only [hc] at hs
        simp only [Option.map_some, Instr.memOk_ren]
        rw [h.mem]
        split at hs
        · rename_i hm
          simp only [hm, ↓reduceIte]
          have := exec_ren π n κ ω fn i s
          simp only [State.ren, Fn.renN] at this
          rw [this, hs]; rfl
        · cases hs

/-! ### The stack bound -/

/-- `callMax` over a prefix of the needs that holds every callee is `callMax` over all of them. -/
theorem callMax_take (acc : List Nat) (i : Nat) : ∀ code : List Instr,
    (∀ g a d, Instr.call g a d ∈ code → g < i) → callMax (acc.take i) code = callMax acc code
  | [], _ => rfl
  | x :: xs, h => by
    have ih := callMax_take acc i xs fun g a d hm => h g a d (List.mem_cons_of_mem _ hm)
    cases x with
    | call g a d =>
      have hg := h g a d List.mem_cons_self
      simp only [callMax, ih, List.getD_eq_getElem?_getD, List.getElem?_take, hg, ↓reduceIte]
    | _ => simpa only [callMax] using ih

/-- `callMax` of renamed code against needs that agree at the renamed callees. -/
theorem callMax_ren (accP accQ : List Nat) : ∀ code : List Instr,
    (∀ g a d, Instr.call g a d ∈ code → accQ.getD (π g) 0 = accP.getD g 0) →
    callMax accQ (code.map (Instr.ren π)) = callMax accP code
  | [], _ => rfl
  | x :: xs, h => by
    have ih := callMax_ren accP accQ xs fun g a d hm => h g a d (List.mem_cons_of_mem _ hm)
    cases x with
    | call g a d =>
      simp only [List.map_cons, Instr.ren, callMax, ih, h g a d List.mem_cons_self]
    | _ => simpa only [List.map_cons, Instr.ren, callMax] using ih

/-- In a program whose calls go down, a function's need is its frame plus the largest need of its
callees. -/
theorem need_eq {φ : FrameModel} {fs : List Fn} {i : Nat} {fn : Fn} (hf : fs[i]? = some fn)
    (hd : ∀ g a d, Instr.call g a d ∈ fn.code → g < i) :
    (needs φ fs).getD i 0 = φ.frame fn.frame + callMax (needs φ fs) fn.code := by
  rw [List.getD_eq_getElem?_getD, needs_get φ fs i fn hf, Option.getD_some, fnNeed,
    callMax_take _ _ _ hd]

theorem needs_ren (h : Renum P Q π) (φ : FrameModel) :
    ∀ n i fn, i < n → P.funs[i]? = some fn →
      (needs φ Q.funs).getD (π i) 0 = (needs φ P.funs).getD i 0
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, fn, hi, hf => by
    obtain ⟨nm, hq⟩ := h.funs i fn hf
    rw [need_eq hf (fun g a d hm => (h.down i fn hf g a d hm).1),
      need_eq hq (fun g a d hm => by
        simp only [Fn.renN, List.mem_map] at hm
        obtain ⟨x, hx, he⟩ := hm
        cases x <;> simp only [Instr.ren, reduceCtorEq, Instr.call.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact (h.down i fn hf _ _ _ hx).2)]
    simp only [Fn.renN]
    congr 1
    apply callMax_ren
    intro g a d hm
    have hg := (h.down i fn hf g a d hm).1
    have hgl : g < P.funs.length := Nat.lt_trans hg (List.getElem?_eq_some_iff.1 hf).1
    exact needs_ren h φ n g P.funs[g] (by omega) (List.getElem?_eq_getElem hgl)

theorem stackBytes_eq (h : Renum P Q π) (φ : FrameModel) : Q.stackBytes φ = P.stackBytes φ := by
  unfold Prog.stackBytes
  rw [h.main]
  exact needs_ren h φ (P.main + 1) P.main (P.funs[P.main]'h.mainLt) (Nat.lt_succ_self _)
    (List.getElem?_eq_getElem h.mainLt)

/-! ### Well-formedness -/

/-- `Q` is well formed when `P` is and every function of `Q` is one of `P`'s. -/
theorem wf (h : Renum P Q π)
    (onto : ∀ j fn', Q.funs[j]? = some fn' → ∃ i, π i = j ∧ ∃ fn, P.funs[i]? = some fn)
    (hP : P.Wf) : Q.Wf := by
  refine ⟨?_, fun j fn' hj => ?_⟩
  · rw [h.main]
    obtain ⟨nm, hq⟩ := h.funs _ _ (List.getElem?_eq_getElem h.mainLt)
    exact (List.getElem?_eq_some_iff.1 hq).1
  · obtain ⟨i, rfl, fn, hf⟩ := onto j fn' hj
    obtain ⟨nm, hq⟩ := h.funs i fn hf
    rw [hq] at hj
    cases hj
    obtain ⟨hret, hins⟩ := hP.2 i fn hf
    refine ⟨hret, fun ins hm => ?_⟩
    simp only [Fn.renN, List.mem_map] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    have hw := hins x hx
    simp only [Fn.renN, List.length_map]
    cases x with
    | call g a d =>
      obtain ⟨-, hops, gf, hgf, hl, hd⟩ := hw
      obtain ⟨ng, hqg⟩ := h.funs g gf hgf
      exact ⟨(h.down i fn hf g a d hx).2, hops, gf.renN π ng, hqg, hl, hd⟩
    | _ => exact hw

/-! ### The refinement -/

/-- The lock-step refinement of `P` by its renumbering `Q`, which is well formed when `P` is. -/
def lock (h : Renum P Q π) (hwf : P.Wf → Q.Wf) : RegAlloc.Lock P Q 0 0 := RegAlloc.LockStep.lock
  { R := fun s t => t = s.ren π
    init := by simp [Prog.init, State.ren, h.main]
    step := fun hR hs => ⟨_, hR ▸ h.step_ren hs, rfl⟩
    world := fun hR => hR ▸ rfl
    clock := fun hR => hR ▸ rfl
    boundary := fun {s t} hR hst ⟨fn, l, hf, hc⟩ => by
      subst hR
      obtain ⟨nm, hq⟩ := h.funs _ _ hf
      refine ⟨by simp [State.ren, hst], fn.renN π nm, l, hq, ?_⟩
      simp only [Fn.renN, List.getElem?_map, State.ren, hc, Option.map_some, Instr.ren]
    stackBytes := fun φ => by rw [FrameModel.words_zero, h.stackBytes_eq]; exact Nat.le_refl _
    wf := hwf }

/-! ### The check -/

/-- The calls of `code` go below `i`, and below `π i` once renamed. -/
def callsDownOk (π : Nat → Nat) (i : Nat) (code : List Instr) : Bool :=
  code.all fun | .call g _ _ => decide (g < i) && decide (π g < π i) | _ => true

/-- `Renum P Q π`, decided. -/
def check (P Q : Prog) (π : Nat → Nat) : Bool :=
  let pa := P.funs.toArray
  let qa := Q.funs.toArray
  decide (Q.main = π P.main) && decide (Q.mem = P.mem) && decide (P.main < P.funs.length) &&
  (List.range P.funs.length).all (fun i => match pa[i]?, qa[π i]? with
     | some fn, some fn' => fn'.frame == fn.frame && fn'.code == fn.code.map (Instr.ren π) &&
         fn'.ret == fn.ret && callsDownOk π i fn.code
     | _, _ => false)

theorem of_check (h : check P Q π = true) : Renum P Q π := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.getElem?_toArray] at h
  obtain ⟨⟨⟨hm, hmem⟩, hlt⟩, hf⟩ := h
  have hfun : ∀ i fn, P.funs[i]? = some fn → ∃ fn', Q.funs[π i]? = some fn' ∧
      fn'.frame = fn.frame ∧ fn'.code = fn.code.map (Instr.ren π) ∧ fn'.ret = fn.ret ∧
      callsDownOk π i fn.code = true := by
    intro i fn hi
    have hil : i < P.funs.length := (List.getElem?_eq_some_iff.1 hi).1
    have := hf i hil
    rw [hi] at this
    cases hq : Q.funs[π i]? with
    | none => rw [hq] at this; simp at this
    | some fn' =>
      rw [hq] at this
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨fn', rfl, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  refine ⟨fun i fn hi => ?_, hm, hmem, fun i fn hi g a d hc => ?_, hlt⟩
  · obtain ⟨fn', hq, h1, h2, h3, -⟩ := hfun i fn hi
    refine ⟨fn'.name, ?_⟩
    rw [hq]; cases fn'; simp_all [Fn.renN]
  · obtain ⟨-, -, -, -, -, hd⟩ := hfun i fn hi
    simp only [callsDownOk, List.all_eq_true] at hd
    simpa using hd _ hc

end Renum

end Millipede.Lin
