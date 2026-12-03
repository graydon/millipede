module

public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# Renumbering the functions of a Lin program

A program compiled module by module places its functions in another order than the whole-program
compile, so function `i` of the linearized program becomes function `π i` of the program that the
modules make together, and every call names the callee's new number. `Renum P Q π` states this:
`Q` holds each function of `P` at its new number with its calls renamed and under any name, the
entry is kept, and a call still goes to a function with a smaller number. `Q`
may hold further functions, which `P`'s functions never call. `Renum.lockStep` is the lock-step
refinement of `P` by a well-formed `Q`, whose relation renames the running function and the
function of every suspended activation. `Renum.check` decides `Renum`. The stack bound of `Q` equals
that of `P`, because a function's need is its frame plus the largest need of its callees, which
the renaming keeps.

`Renum P Q π keep` renumbers only the functions that `keep` keeps, when `main` is kept and every
kept function calls only kept functions. A program that drops the functions `main` never reaches is
such a renumbering, and the relation of its refinement also says that the running function and
every suspended one are kept.

Read backwards, `Renum P Q π keep` lets `P` hold several copies of one function of `Q`, which `π`
sends to it, as when a module holds a private copy of a function of another module.
`Renum.lockBack` is then the lock-step refinement of `Q` by `P`, whose relation renames `P`'s
state into `Q`'s; a step of `P` renames into a step of `Q` and each is stuck when the other is
(`Renum.step_ren_eq`).
-/

namespace Millipede.Lin

open Flat (Operand)

/-- The instruction with a call's callee `g` renamed to `renumbering g`. -/
def Instr.ren (renumbering : Nat → Nat) : Instr → Instr
  | .call g args d => .call (renumbering g) args d
  | i => i

/-- The function with every call renamed by `renumbering`. -/
def Fn.ren (renumbering : Nat → Nat) (fn : Fn) : Fn := { fn with code := fn.code.map (Instr.ren renumbering) }

/-- The function with every call renamed by `renumbering` and the name `n`, which no step reads. -/
def Fn.renN (renumbering : Nat → Nat) (n : String) (fn : Fn) : Fn :=
  { fn with name := n, code := fn.code.map (Instr.ren renumbering) }

/-- The activation with its function renamed by `renumbering`. -/
def Act.ren (renumbering : Nat → Nat) (a : Act) : Act := { a with fn := renumbering a.fn }

/-- The state with its running function and every suspended function renamed by `renumbering`. -/
def State.ren (renumbering : Nat → Nat) (s : State) : State :=
  { s with fn := renumbering s.fn, stack := s.stack.map (Act.ren renumbering) }

@[simp] theorem Instr.memOk_ren (renumbering : Nat → Nat) (b : Blocks) (fr : Flat.Frame) (i : Instr) :
    (i.ren renumbering).memOk b fr = i.memOk b fr := by
  cases i <;> rfl

/-- Executing a renamed instruction of a renamed function in a renamed state renames the result,
when a call's callee has the same block size in both programs. -/
theorem exec_ren (renumbering : Nat → Nat) (n : String) (costModel : CostModel) (oracle : Oracle)
    {P Q : Prog} (fn : Fn) (i : Instr) (s : State)
    (hdata : ∀ g a d, i = .call g a d →
      (Q.funs[renumbering g]?.map (·.data)).getD 0 = (P.funs[g]?.map (·.data)).getD 0) :
    exec costModel oracle Q (fn.renN renumbering n) (i.ren renumbering) (s.ren renumbering) =
      (exec costModel oracle P fn i s).map (State.ren renumbering) := by
  cases i with
  | ret =>
    simp only [exec, State.ren, Instr.ren, Fn.renN]
    cases s.stack <;> rfl
  | call g a d =>
    simp only [exec, Instr.ren, hdata g a d rfl]; rfl
  | _ => rfl

/-- `Q` holds each function `i` of `P` that `keep` keeps at number `renumbering i`, with its calls
renamed and under any name, the entry is kept, and a call of a kept function
goes to a kept function with a smaller number in both. With the default `keep`, every function is
kept. -/
structure Renum (P Q : Prog) (renumbering : Nat → Nat) (keep : Nat → Bool := fun _ => true) : Prop where
  funs : ∀ i fn, keep i = true → P.funs[i]? = some fn → ∃ n, Q.funs[renumbering i]? = some (fn.renN renumbering n)
  main : Q.main = renumbering P.main
  down : ∀ i fn, keep i = true → P.funs[i]? = some fn → ∀ g a d, Instr.call g a d ∈ fn.code →
    g < i ∧ renumbering g < renumbering i ∧ keep g = true
  mainLt : P.main < P.funs.length
  mainKeep : keep P.main = true

/-- The running function and every suspended function of `s` are kept. -/
def Kept (keep : Nat → Bool) (s : State) : Prop :=
  keep s.fn = true ∧ ∀ a ∈ s.stack, keep a.fn = true

namespace Renum

variable {P Q : Prog} {renumbering : Nat → Nat} {keep : Nat → Bool}

/-- A step from a state whose functions are kept leads to such a state. -/
theorem step_kept (h : Renum P Q renumbering keep) {costModel : CostModel} {oracle : Oracle} {s s' : State}
    (hk : Kept keep s) (hs : Lin.step costModel P oracle s = some s') : Kept keep s' := by
  unfold Lin.step at hs
  split at hs
  · cases hs; exact hk
  cases hf : P.funs[s.fn]? with
  | none => simp [hf] at hs
  | some fn =>
    cases hc : fn.code[s.pc]? with
    | none => simp [hf, hc] at hs
    | some i =>
      simp only [hf, hc] at hs
      split at hs
      · cases i with
        | call g a d =>
          simp only [exec, Option.some.injEq] at hs; subst hs
          refine ⟨(h.down _ fn hk.1 hf g a d (List.mem_of_getElem? hc)).2.2, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hk.1
          · exact hk.2 x hx
        | ret =>
          simp only [exec] at hs
          split at hs
          · cases hs
          · rename_i a st hst
            simp only [Option.some.injEq] at hs; subst hs
            exact ⟨hk.2 a (by simp [hst]), fun x hx => hk.2 x (by simp [hst, hx])⟩
        | _ => simp only [exec, Option.some.injEq] at hs; subst hs; exact hk
      · cases hs

/-- A renumbering keeps the size of `main`'s block, because it keeps `main` and its data. -/
theorem mainData_eq (h : Renum P Q renumbering keep) : Q.mainData = P.mainData := by
  obtain ⟨n, hq⟩ := h.funs _ _ h.mainKeep (List.getElem?_eq_getElem h.mainLt)
  simp [Prog.mainData, h.main, hq, Fn.renN, List.getElem?_eq_getElem h.mainLt]

/-- A kept function of `P` that exists runs in `Q` as in `P`: a step of `Q` from the renamed state
is the renamed step of `P`, and either both are stuck or neither is. -/
theorem step_ren_eq (h : Renum P Q renumbering keep) {costModel : CostModel} {oracle : Oracle} {s : State}
    (hk : keep s.fn = true) (hf : (P.funs[s.fn]?).isSome = true) :
    Lin.step costModel Q oracle (s.ren renumbering) = (Lin.step costModel P oracle s).map (State.ren renumbering) := by
  unfold Lin.step
  by_cases hw : s.world.halted = true
  · simp [State.ren, hw]
  · simp only [State.ren, hw, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨n, hq⟩ := h.funs _ _ hk hfn
    rw [hq, hfn]
    simp only [Fn.renN, List.getElem?_map]
    cases hc : fn.code[s.pc]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some, Instr.memOk_ren]
      split
      · have hdata : ∀ g a d, i = .call g a d →
            (Q.funs[renumbering g]?.map (·.data)).getD 0 = (P.funs[g]?.map (·.data)).getD 0 := by
          rintro g a d rfl
          obtain ⟨-, -, hkg⟩ := h.down _ fn hk hfn g a d (List.mem_of_getElem? hc)
          obtain ⟨gf, hgf⟩ : ∃ gf, P.funs[g]? = some gf := by
            have := (h.down _ fn hk hfn g a d (List.mem_of_getElem? hc)).1
            exact ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hfn).1; omega)⟩
          obtain ⟨ng, hqg⟩ := h.funs g gf hkg hgf
          simp [hgf, hqg, Fn.renN]
        have := exec_ren renumbering n costModel oracle fn i s hdata
        simp only [State.ren, Fn.renN] at this
        exact this
      · rfl

theorem step_ren (h : Renum P Q renumbering keep) {costModel : CostModel} {oracle : Oracle} {s s' : State}
    (hk : keep s.fn = true)
    (hs : Lin.step costModel P oracle s = some s') : Lin.step costModel Q oracle (s.ren renumbering) = some (s'.ren renumbering) := by
  by_cases hw : s.world.halted = true
  · simp only [Lin.step, hw, ↓reduceIte, Option.some.injEq] at hs
    subst hs; simp [Lin.step, State.ren, hw]
  · have hf : (P.funs[s.fn]?).isSome = true := by
      cases hfn : P.funs[s.fn]? with
      | none => simp [Lin.step, hw, hfn] at hs
      | some _ => rfl
    rw [h.step_ren_eq hk hf, hs]; rfl

/-! ### The stack bound -/

/-- `callMax` of renamed code against needs that agree at the renamed callees. -/
theorem callMax_ren (accP accQ : List Nat) : ∀ code : List Instr,
    (∀ g a d, Instr.call g a d ∈ code → accQ.getD (renumbering g) 0 = accP.getD g 0) →
    callMax accQ (code.map (Instr.ren renumbering)) = callMax accP code
  | [], _ => rfl
  | x :: xs, h => by
    have ih := callMax_ren accP accQ xs fun g a d hm => h g a d (List.mem_cons_of_mem _ hm)
    cases x with
    | call g a d =>
      simp only [List.map_cons, Instr.ren, callMax, ih, h g a d List.mem_cons_self]
    | ext => simp only [List.map_cons, Instr.ren, callMax, ih]
    | _ => simpa only [List.map_cons, Instr.ren, callMax] using ih

/-- In a program whose calls go down, a function's need is its frame and data block plus the largest
need of its callees. -/
theorem need_eq {frameModel : FrameModel} {fs : List Fn} {i : Nat} {fn : Fn} (hf : fs[i]? = some fn)
    (hd : ∀ g a d, Instr.call g a d ∈ fn.code → g < i) :
    (needs frameModel fs).getD i 0 = frameModel.frame fn.frame + 8 * fn.dataW + callMax (needs frameModel fs) fn.code := by
  rw [List.getD_eq_getElem?_getD, needs_get frameModel fs i fn hf, Option.getD_some, fnNeed,
    callMax_take _ _ _ hd]

theorem needs_ren (h : Renum P Q renumbering keep) (frameModel : FrameModel) :
    ∀ n i fn, i < n → keep i = true → P.funs[i]? = some fn →
      (needs frameModel Q.funs).getD (renumbering i) 0 = (needs frameModel P.funs).getD i 0
  | 0, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, fn, hi, hki, hf => by
    obtain ⟨nm, hq⟩ := h.funs i fn hki hf
    rw [need_eq hf (fun g a d hm => (h.down i fn hki hf g a d hm).1),
      need_eq hq (fun g a d hm => by
        simp only [Fn.renN, List.mem_map] at hm
        obtain ⟨x, hx, he⟩ := hm
        cases x <;> simp only [Instr.ren, reduceCtorEq, Instr.call.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact (h.down i fn hki hf _ _ _ hx).2.1)]
    simp only [Fn.renN]
    congr 1
    apply callMax_ren
    intro g a d hm
    obtain ⟨hg, -, hkg⟩ := h.down i fn hki hf g a d hm
    have hgl : g < P.funs.length := Nat.lt_trans hg (List.getElem?_eq_some_iff.1 hf).1
    exact needs_ren h frameModel n g P.funs[g] (by omega) hkg (List.getElem?_eq_getElem hgl)

theorem stackBytes_eq (h : Renum P Q renumbering keep) (frameModel : FrameModel) :
    Q.stackBytes frameModel = P.stackBytes frameModel := by
  unfold Prog.stackBytes
  rw [h.main]
  exact needs_ren h frameModel (P.main + 1) P.main (P.funs[P.main]'h.mainLt) (Nat.lt_succ_self _)
    h.mainKeep (List.getElem?_eq_getElem h.mainLt)

/-! ### Well-formedness -/

/-- `Q` is well formed when `P` is and every function of `Q` is a kept one of `P`'s. -/
theorem wf (h : Renum P Q renumbering keep)
    (onto : ∀ j fn', Q.funs[j]? = some fn' →
      ∃ i, renumbering i = j ∧ keep i = true ∧ ∃ fn, P.funs[i]? = some fn)
    (hP : P.Wf) : Q.Wf := by
  refine ⟨?_, fun j fn' hj => ?_⟩
  · rw [h.main]
    obtain ⟨nm, hq⟩ := h.funs _ _ h.mainKeep (List.getElem?_eq_getElem h.mainLt)
    exact (List.getElem?_eq_some_iff.1 hq).1
  · obtain ⟨i, rfl, hki, fn, hf⟩ := onto j fn' hj
    obtain ⟨nm, hq⟩ := h.funs i fn hki hf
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
      obtain ⟨-, hlt, hkg⟩ := h.down i fn hki hf g a d hx
      obtain ⟨ng, hqg⟩ := h.funs g gf hkg hgf
      exact ⟨hlt, hops, gf.renN renumbering ng, hqg, hl, hd⟩
    | _ => exact hw

/-! ### The refinement -/

/-- The lock-step refinement of `P` by its renumbering `Q`, which is well formed when `P` is. Its
relation also says that every function of the state of `P` is kept. -/
def lockStep (h : Renum P Q renumbering keep) (hwf : P.Wf → Q.Wf) : RegAlloc.LockStep P Q 0 0 :=
  { R := fun s t => t = s.ren renumbering ∧ Kept keep s
    init _ := ⟨by simp [Prog.init, State.ren, h.main], h.mainKeep, by simp [Prog.init]⟩
    step := fun hR hs => ⟨_, hR.1 ▸ h.step_ren hR.2.1 hs, rfl, h.step_kept hR.2 hs⟩
    world := fun hR => hR.1 ▸ rfl
    clock := fun hR => hR.1 ▸ rfl
    blocks := fun hR => hR.1 ▸ rfl
    boundary := fun {s t} hR hst ⟨fn, l, hf, hc⟩ => by
      obtain ⟨rfl, hk, -⟩ := hR
      obtain ⟨nm, hq⟩ := h.funs _ _ hk hf
      refine ⟨by simp [State.ren, hst], fn.renN renumbering nm, l, hq, ?_⟩
      simp only [Fn.renN, List.getElem?_map, State.ren, hc, Option.map_some, Instr.ren]
    stackBytes := fun frameModel => by rw [FrameModel.words_zero, h.stackBytes_eq]; exact Nat.le_refl _
    wf := hwf
    mainData := h.mainData_eq }

/-- The lock-step refinement of `Q` by `P` when `P` renumbers into `Q`, read backwards: `P` may hold
several copies of one function of `Q` under different numbers, which `renumbering` sends to that
function, so a run of `Q` is followed by the run of `P` whose state `renumbering` renames into it.
Its relation also says that every function of the state of `P` is kept, and `hin` that every kept
function exists. -/
def lockBack (h : Renum P Q renumbering keep) (hin : ∀ i, keep i = true → i < P.funs.length) (hwf : P.Wf) :
    RegAlloc.LockStep Q P 0 0 :=
  { R := fun u s => u = s.ren renumbering ∧ Kept keep s
    init _ := ⟨by simp [Prog.init, State.ren, h.main], h.mainKeep, by simp [Prog.init]⟩
    step := fun {_ _ u s u'} hR hs => by
      obtain ⟨rfl, hk⟩ := hR
      rw [h.step_ren_eq hk.1 (by simp [hin _ hk.1])] at hs
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hs
      exact ⟨s', hs', rfl, h.step_kept hk hs'⟩
    world := fun hR => hR.1 ▸ rfl
    clock := fun hR => hR.1 ▸ rfl
    blocks := fun hR => hR.1 ▸ rfl
    boundary := fun {u s} hR hst ⟨fnQ, l, hfQ, hc⟩ => by
      obtain ⟨rfl, hk, -⟩ := hR
      have hil := hin _ hk
      obtain ⟨nm, hq⟩ := h.funs _ _ hk (List.getElem?_eq_getElem hil)
      refine ⟨by simpa [State.ren] using hst, _, l, List.getElem?_eq_getElem hil, ?_⟩
      simp only [State.ren] at hfQ hc
      rw [hq] at hfQ; cases hfQ
      simp only [Fn.renN, List.getElem?_map, Option.map_eq_some_iff] at hc
      obtain ⟨x, hx, he⟩ := hc
      cases x <;> simp_all [Instr.ren]
    stackBytes := fun frameModel => by rw [FrameModel.words_zero, h.stackBytes_eq]; exact Nat.le_refl _
    wf := fun _ => hwf
    mainData := h.mainData_eq.symm }

/-- `lockStep` as a refinement. -/
def lock (h : Renum P Q renumbering keep) (hwf : P.Wf → Q.Wf) : RegAlloc.Lock P Q 0 0 :=
  (h.lockStep hwf).lock

/-- A refinement of `P0` by `P` followed by the renumbering `Q` of `P` is a refinement of `P0` by
`Q`. The renumbering keeps the frames, so the stack bound in the words of `(k, c)` carries over. -/
def lockAfter {P0 : Prog} {k c : Nat} (L : RegAlloc.Lock P0 P k c) (h : Renum P Q renumbering keep)
    (hwf : P.Wf → Q.Wf) : RegAlloc.Lock P0 Q k c where
  Idx := L.Idx
  lt := L.lt
  ltWf := L.ltWf
  R i s u := ∃ t, L.R i s t ∧ (h.lockStep hwf).R t u
  init start := let ⟨i, hi⟩ := L.init start; ⟨i, _, hi, (h.lockStep hwf).init start⟩
  step {_ _ _ _ _ _} hR hs := by
    obtain ⟨t, h₁, h₂⟩ := hR
    rcases L.step h₁ hs with ⟨j, t', n, hn, ht, h₁', hc⟩ | ⟨j, hlt, h₁'⟩
    · obtain ⟨u', hu, h₂'⟩ := (h.lockStep hwf).run n h₂ ht
      refine .inl ⟨j, u', n, hn, hu, ⟨t', h₁', h₂'⟩, ?_⟩
      rw [(h.lockStep hwf).clock h₂', (h.lockStep hwf).clock h₂]; exact hc
    · exact .inr ⟨j, hlt, t, h₁', h₂⟩
  world hR := by
    obtain ⟨t, h₁, h₂⟩ := hR; rw [(h.lockStep hwf).world h₂, L.world h₁]
  blocks hR := by
    obtain ⟨t, h₁, h₂⟩ := hR; rw [(h.lockStep hwf).blocks h₂, L.blocks h₁]
  boundary hR h1 h2 := by
    obtain ⟨t, h₁, h₂⟩ := hR
    obtain ⟨ht1, ht2⟩ := L.boundary h₁ h1 h2
    exact (h.lockStep hwf).boundary h₂ ht1 ht2
  stackBytes frameModel := by rw [h.stackBytes_eq]; exact L.stackBytes frameModel
  wf hw := hwf (L.wf hw)
  mainData := h.mainData_eq.trans L.mainData

/-! ### The check -/

/-- The calls of `code` go below `i`, and below `renumbering i` once renamed, to functions that
`keep` keeps. -/
def callsDownOk (renumbering : Nat → Nat) (keep : Nat → Bool) (i : Nat) (code : List Instr) : Bool :=
  code.all fun | .call g _ _ => decide (g < i) && decide (renumbering g < renumbering i) && keep g | _ => true

/-- `Renum P Q renumbering keep`, decided. -/
def check (P Q : Prog) (renumbering : Nat → Nat) (keep : Nat → Bool := fun _ => true) : Bool :=
  let pa := P.funs.toArray
  let qa := Q.funs.toArray
  decide (Q.main = renumbering P.main) && decide (P.main < P.funs.length) &&
  keep P.main &&
  (List.range P.funs.length).all (fun i => !keep i || match pa[i]?, qa[renumbering i]? with
     | some fn, some fn' => fn'.frame == fn.frame && fn'.data == fn.data && fn'.code == fn.code.map (Instr.ren renumbering) &&
         fn'.ret == fn.ret && callsDownOk renumbering keep i fn.code
     | _, _ => false)

theorem of_check (h : check P Q renumbering keep = true) : Renum P Q renumbering keep := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.getElem?_toArray] at h
  obtain ⟨⟨⟨hm, hlt⟩, hkm⟩, hf⟩ := h
  have hfun : ∀ i fn, keep i = true → P.funs[i]? = some fn → ∃ fn', Q.funs[renumbering i]? = some fn' ∧
      fn'.frame = fn.frame ∧ fn'.data = fn.data ∧ fn'.code = fn.code.map (Instr.ren renumbering) ∧ fn'.ret = fn.ret ∧
      callsDownOk renumbering keep i fn.code = true := by
    intro i fn hk hi
    have hil : i < P.funs.length := (List.getElem?_eq_some_iff.1 hi).1
    have := hf i hil
    rw [hi, hk] at this
    cases hq : Q.funs[renumbering i]? with
    | none => rw [hq] at this; simp at this
    | some fn' =>
      rw [hq] at this
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨fn', rfl, this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  refine ⟨fun i fn hk hi => ?_, hm, fun i fn hk hi g a d hc => ?_, hlt, hkm⟩
  · obtain ⟨fn', hq, h1, h0, h2, h3, -⟩ := hfun i fn hk hi
    refine ⟨fn'.name, ?_⟩
    rw [hq]; cases fn'; simp_all [Fn.renN]
  · obtain ⟨-, -, -, -, -, -, hd⟩ := hfun i fn hk hi
    simp only [callsDownOk, List.all_eq_true] at hd
    simpa [and_assoc] using hd _ hc

end Renum

end Millipede.Lin
