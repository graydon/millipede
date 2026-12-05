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
may hold further functions, which `P`'s functions never call. `exec_ren` runs a renamed
instruction, and `Renum.check` decides `Renum` (`of_check`).

`Renum P Q π keep` renumbers only the functions that `keep` keeps, when `main` is kept and every
kept function calls only kept functions.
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

namespace Renum

variable {P Q : Prog} {renumbering : Nat → Nat} {keep : Nat → Bool}

/-! ### The stack bound -/

/-! ### Well-formedness -/

/-! ### The refinement -/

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
