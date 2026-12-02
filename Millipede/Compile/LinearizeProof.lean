module

public import Millipede.Compile.Linearize
public import Millipede.Top.Statement

@[expose] public section

/-!
# Correctness of `linearize`

This module proves that `linearize` is a forward simulation from Flat to Lin with factor 1. For
every cost model `costModel`, oracle `oracle` and Flat program `fp`,
`linearize_sim fp M oracle costModel` relates `fp.init` to `(linearize fp M).init`. Related states
have equal frames, memories, worlds and clocks, so the traces agree at every matched point and Lin
takes exactly Flat's ticks.

The matching relation is built from four predicates. `CodeAt P f pc is` says that function `f` of
`P` exists and its code has `is` at position `pc`. `Compiled P f pc s` says that the code of `s`
sits at `(f, pc)`, hoisted against some table of functions whose extension by the callees of `s`
agrees with `P`, which means that each function of the table has the frame, return operands and
compiled code of the Lin function at its index.
`MatchK P f k pc stk` says that running Lin from position `pc` of `f` with stack `stk` does what the
Flat continuation `k` does, possibly after a chain of jumps. `Rel P s t` says that the data are
equal, `s.cur` is compiled at `(t.fn, t.pc)` and `s.kont` is matched at the end of it.

Flat steps that Lin does not need, which are entering a `seq`, falling into the next statement and
entering a `while`, are matched by zero Lin steps, and the measure `measure s`, the size of the
current statement plus the pending `seq` statements, then strictly decreases. Every other Flat
step is matched by one Lin instruction, possibly preceded by jumps.

Lin's `load` and `store` are stuck outside a program's data region, while Flat's are not. The step
lemma `sim_step` therefore asks that the Flat state's access lie in the region, and
`linSimI P oracle costModel Inv` is the simulation along Flat states satisfying an invariant `Inv`
that is closed under steps and implies it. `linearize_sim` instantiates `Inv` with reachability.
`sim_step_path` also says that the Lin steps matching one Flat step make no call (`NoCall`) unless
the Flat step is a call, which a module's open semantics needs to run calls of imports apart.

The module also proves that linearized programs have no recursion, that they are well formed when
every slot, jump target, argument count and result range of the Flat program fits the declared
frames, and that the static Lin stack bound is exactly `frameModel.frame fp.frame` plus the Flat
call measure.

See doc/design/compiler.md.
-/

namespace Millipede.Lin

open Flat (Stmt Kont Operand)
open Flat.Tab (hoistS hoistS_prefix addFn addFn_get addFn_prefix addFn_cases addFn_down)

/-! ## Code placement -/

/-- Function `f` of `P` exists and has the instructions `is` at position `pc`. -/
def CodeAt (P : Prog) (f pc : Nat) (is : List Instr) : Prop :=
  ∃ fn, P.funs[f]? = some fn ∧ ∃ post, fn.code.drop pc = is ++ post

theorem CodeAt.append {P : Prog} {f pc : Nat} {a b : List Instr} (h : CodeAt P f pc (a ++ b)) :
    CodeAt P f pc a ∧ CodeAt P f (pc + a.length) b := by
  obtain ⟨fn, hf, post, hp⟩ := h
  refine ⟨⟨fn, hf, b ++ post, by rw [hp, List.append_assoc]⟩, fn, hf, post, ?_⟩
  rw [← List.drop_drop, hp, List.append_assoc, List.drop_left' rfl]

theorem CodeAt.fetch {P : Prog} {f pc : Nat} {i : Instr} {rest : List Instr}
    (h : CodeAt P f pc (i :: rest)) : ∃ fn, P.funs[f]? = some fn ∧ fn.code[pc]? = some i := by
  obtain ⟨fn, hf, post, hp⟩ := h
  refine ⟨fn, hf, ?_⟩
  rw [← List.head?_drop, hp]; rfl

theorem CodeAt.fetch1 {P : Prog} {f pc : Nat} {i : Instr}
    (h : CodeAt P f pc [i]) : ∃ fn, P.funs[f]? = some fn ∧ fn.code[pc]? = some i := h.fetch

theorem CodeAt.valid {P : Prog} {f pc : Nat} {is : List Instr} (h : CodeAt P f pc is) :
    ∃ fn, P.funs[f]? = some fn := by obtain ⟨fn, hf, _⟩ := h; exact ⟨fn, hf⟩

theorem CodeAt.nil {P : Prog} {f : Nat} (h : ∃ fn, P.funs[f]? = some fn) (pc : Nat) :
    CodeAt P f pc [] := by
  obtain ⟨fn, hf⟩ := h; exact ⟨fn, hf, _, rfl⟩

/-- The Lin function name `fnName` names a hoisted function named `callee`: it is `callee`, or
`callee` followed by a `#` suffix, which the table's naming adds to a name two functions share. -/
def NameOf (callee fnName : String) : Prop :=
  fnName = callee ∨ (callee ++ "#").toList <+: fnName.toList

/-- The table's naming gives each hoisted function a name that names it (`NameOf`). -/
theorem nameFns_nameOf {fs : List Flat.Tab.Fn} {i : Nat} {e : Flat.Tab.Fn} (h : fs[i]? = some e) :
    ∃ n, (Flat.Tab.nameFns fs)[i]? = some { e with name := n } ∧ NameOf e.name n := by
  refine ⟨(Flat.Tab.fnNames fs)[i]?.getD e.name, by simp [Flat.Tab.nameFns, List.getElem?_mapIdx, h], ?_⟩
  have hi : i < fs.length := (List.getElem?_eq_some_iff.1 h).1
  have he : fs[i] = e := (List.getElem?_eq_some_iff.1 h).2
  simp only [Flat.Tab.fnNames, Array.getElem?_mapIdx, List.getElem?_toArray, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, he]
  split
  · exact Or.inr ⟨String.toList (String.ofList (Nat.toDigits 16 ((Flat.Tab.fnHashes fs)[i]?.getD 0).toNat)), by simp [String.toList_append]⟩
  · exact Or.inl rfl

/-- The functions `fs` agree with `P` index by index: function `i` of `P` has the frame, the return
operands and the compiled code of function `i` of `fs`, and a name that names it (`NameOf`). -/
def Agrees (fs : List Flat.Tab.Fn) (P : Prog) : Prop :=
  ∀ (i : Nat) (e : Flat.Tab.Fn), fs[i]? = some e → ∃ fn, P.funs[i]? = some fn ∧
    fn.frame = e.frame ∧ fn.code = linT e.body 0 ++ [.ret] ∧ fn.ret = e.ret ∧ NameOf e.name fn.name ∧
    fn.data = e.data

theorem Agrees.mono {fs fs' : List Flat.Tab.Fn} {P : Prog} (h : fs <+: fs') (h' : Agrees fs' P) :
    Agrees fs P := fun i e hi => h' i e (getElem?_of_prefix h hi)

/-- The code of `s` sits at `(f, pc)` of `P`, hoisted against some function list whose extension
by `s`'s callees agrees with `P`. -/
def Compiled (P : Prog) (f pc : Nat) (s : Stmt) : Prop :=
  ∃ fs, Agrees (hoistS s fs).2 P ∧ CodeAt P f pc (linT (hoistS s fs).1 pc)

theorem Compiled.valid {P : Prog} {f pc : Nat} {s : Stmt} (h : Compiled P f pc s) :
    ∃ fn, P.funs[f]? = some fn := by obtain ⟨_, _, hc⟩ := h; exact hc.valid

theorem Compiled.skip {P : Prog} {f : Nat} (h : ∃ fn, P.funs[f]? = some fn) (pc : Nat) :
    Compiled P f pc .skip := ⟨[], fun _ _ h => by simp [hoistS] at h, CodeAt.nil h pc⟩

theorem Compiled.seq {P : Prog} {f pc : Nat} {a b : Stmt} (h : Compiled P f pc (.seq a b)) :
    Compiled P f pc a ∧ Compiled P f (pc + Stmt.len a) b := by
  obtain ⟨fs, hp, hc⟩ := h
  simp only [hoistS, linT, len_hoistS] at hp hc
  have hc' := hc.append
  rw [linT_length, len_hoistS] at hc'
  exact ⟨⟨fs, hp.mono (hoistS_prefix b _), hc'.1⟩, ⟨_, hp, hc'.2⟩⟩

theorem Compiled.ite {P : Prog} {f pc : Nat} {c : Operand} {t e : Stmt}
    (h : Compiled P f pc (.ite c t e)) :
    CodeAt P f pc [.jz c (pc + Stmt.len t + 2)] ∧ Compiled P f (pc + 1) t ∧
    CodeAt P f (pc + 1 + Stmt.len t) [.jmp (pc + Stmt.len t + 2 + Stmt.len e)] ∧
    Compiled P f (pc + Stmt.len t + 2) e := by
  obtain ⟨fs, hp, hc⟩ := h
  simp only [hoistS, linT, len_hoistS] at hp hc
  obtain ⟨h₁, h₂⟩ := hc.append
  obtain ⟨h₃, h₄⟩ := h₁.append
  obtain ⟨h₅, h₆⟩ := h₃.append
  simp only [List.length_append, List.length_singleton, linT_length, len_hoistS] at h₂ h₄ h₆
  rw [← Nat.add_assoc] at h₄
  rw [show pc + (1 + Stmt.len t + 1) = pc + Stmt.len t + 2 by omega] at h₂
  exact ⟨h₅, ⟨fs, hp.mono (hoistS_prefix e _), h₆⟩, h₄, ⟨_, hp, h₂⟩⟩

theorem Compiled.while {P : Prog} {f L : Nat} {pre : Stmt} {c : Operand} {body : Stmt}
    (h : Compiled P f L (.while pre c body)) :
    Compiled P f L pre ∧
    CodeAt P f (L + Stmt.len pre) [.jz c (L + Stmt.len (.while pre c body))] ∧
    Compiled P f (L + Stmt.len pre + 1) body ∧
    CodeAt P f (L + Stmt.len pre + 1 + Stmt.len body) [.jmp L] := by
  obtain ⟨fs, hp, hc⟩ := h
  simp only [hoistS, linT, len_hoistS] at hp hc
  obtain ⟨h₁, h₂⟩ := hc.append
  obtain ⟨h₃, h₄⟩ := h₁.append
  obtain ⟨h₅, h₆⟩ := h₃.append
  simp only [List.length_append, List.length_singleton, linT_length, len_hoistS] at h₂ h₄ h₆
  refine ⟨⟨fs, hp.mono (hoistS_prefix body _), h₅⟩, ?_, ⟨_, hp, h₄⟩, ?_⟩
  · simp only [Stmt.len]; rw [show L + (Stmt.len pre + Stmt.len body + 2) =
      L + Stmt.len pre + Stmt.len body + 2 by omega]; exact h₆
  · rw [show L + Stmt.len pre + 1 + Stmt.len body = L + (Stmt.len pre + 1 + Stmt.len body) by
      omega]; exact h₂

/-- A one-instruction statement sits at `(f, pc)` as that instruction. -/
theorem Compiled.single {P : Prog} {f pc : Nat} {s : Stmt} {i : Instr}
    (hs : ∀ fs, linT (hoistS s fs).1 pc = [i]) (h : Compiled P f pc s) : CodeAt P f pc [i] := by
  obtain ⟨fs, _, hc⟩ := h; rw [hs] at hc; exact hc

theorem Compiled.call {P : Prog} {f pc : Nat} {name : String} {fr mem : Nat} {body : Stmt}
    {ret args : List Operand} {d data : Nat} (h : Compiled P f pc (.call name fr mem body ret args d data)) :
    ∃ g fn, CodeAt P f pc [.call g args d] ∧ P.funs[g]? = some fn ∧ fn.ret = ret ∧
      Compiled P g 0 body ∧ CodeAt P g (Stmt.len body) [.ret] ∧ fn.data = data := by
  obtain ⟨fs, hp, hc⟩ := h
  simp only [hoistS, linT] at hp hc
  obtain ⟨fn, hg, -, hcode, hret, -, hdata⟩ :=
    hp _ _ (addFn_get ⟨name, fr, mem, (hoistS body fs).1, ret, args.length, data⟩ _)
  refine ⟨_, fn, hc, hg, hret, ⟨fs, hp.mono (addFn_prefix _ _), fn, hg, [.ret], by simp [hcode]⟩,
    ⟨fn, hg, [], ?_⟩, hdata⟩
  rw [hcode, List.append_nil, ← len_hoistS body fs, ← linT_length _ 0]
  exact List.drop_left' rfl

/-- The function that the call instruction of a compiled call calls has a name that names the
call's callee (`NameOf`). -/
theorem Compiled.call_name {P : Prog} {f pc : Nat} {name : String} {fr mem : Nat} {body : Stmt}
    {ret args : List Operand} {d data g : Nat} {args' : List Operand} {d' : Nat}
    (h : Compiled P f pc (.call name fr mem body ret args d data)) (hc : CodeAt P f pc [.call g args' d']) :
    ∃ fn, P.funs[g]? = some fn ∧ NameOf name fn.name := by
  obtain ⟨fs, hp, hc'⟩ := h
  simp only [hoistS, linT] at hp hc'
  obtain ⟨fn, hg, -, -, -, hname, -⟩ :=
    hp _ _ (addFn_get ⟨name, fr, mem, (hoistS body fs).1, ret, args.length, data⟩ _)
  obtain ⟨fa, hfa, hia⟩ := hc.fetch1
  obtain ⟨fb, hfb, hib⟩ := hc'.fetch1
  rw [hfa] at hfb; cases hfb
  rw [hia] at hib; cases hib
  exact ⟨fn, hg, hname⟩

/-! ## Continuations -/

/-- Lin from `(f, pc)` with stack `stk` matches the Flat continuation `k`. -/
inductive MatchK (P : Prog) : Nat → List Kont → Nat → List Act → Prop
  /-- The end of `main` is a self-jump, at which the finished Flat program stutters. -/
  | stop {f pc : Nat} : CodeAt P f pc [.jmp pc] → MatchK P f [] pc []
  /-- Next, run `b`, which is compiled here. -/
  | seq {f pc : Nat} {b : Stmt} {k : List Kont} {stk : List Act} :
      Compiled P f pc b → MatchK P f k (pc + Stmt.len b) stk → MatchK P f (.seq b :: k) pc stk
  /-- The `pre` of the `while` compiled at `L` has run, and its test comes next. -/
  | loop {f pc L : Nat} {pre : Stmt} {c : Operand} {body : Stmt} {k : List Kont}
      {stk : List Act} : pc = L + Stmt.len pre → Compiled P f L (.while pre c body) →
      MatchK P f k (L + Stmt.len (.while pre c body)) stk →
      MatchK P f (.loop pre c body :: k) pc stk
  /-- The callee's body has finished, and it returns. -/
  | ret {f pc g rpc : Nat} {fn : Fn} {ops : List Operand} {d : Nat} {saved : Flat.Frame}
      {k : List Kont} {stk : List Act} : P.funs[f]? = some fn → fn.ret = ops →
      CodeAt P f pc [.ret] → MatchK P g k rpc stk →
      MatchK P f (.ret ops d saved :: k) pc (⟨g, rpc, saved, d⟩ :: stk)
  /-- A jump comes first. -/
  | jmp {f pc l : Nat} {k : List Kont} {stk : List Act} :
      CodeAt P f pc [.jmp l] → MatchK P f k l stk → MatchK P f k pc stk

theorem MatchK.valid {P : Prog} {f : Nat} {k : List Kont} {pc : Nat} {stk : List Act}
    (h : MatchK P f k pc stk) : ∃ fn, P.funs[f]? = some fn := by
  cases h with
  | stop h => exact h.valid
  | seq h _ => exact h.valid
  | loop _ h _ => exact h.valid
  | ret h _ _ _ => exact ⟨_, h⟩
  | jmp h _ => exact h.valid

/-- What `MatchK` says once the leading jumps have been taken. -/
def Head (P : Prog) (f : Nat) : List Kont → Nat → List Act → Prop
  | [], pc, stk => stk = [] ∧ CodeAt P f pc [.jmp pc]
  | .seq b :: k, pc, stk => Compiled P f pc b ∧ MatchK P f k (pc + Stmt.len b) stk
  | .loop pre c body :: k, pc, stk => ∃ L, pc = L + Stmt.len pre ∧
      Compiled P f L (.while pre c body) ∧ MatchK P f k (L + Stmt.len (.while pre c body)) stk
  | .ret ops d saved :: k, pc, stk => ∃ fn g rpc st, P.funs[f]? = some fn ∧ fn.ret = ops ∧
      CodeAt P f pc [.ret] ∧ stk = ⟨g, rpc, saved, d⟩ :: st ∧ MatchK P g k rpc st

/-! ## Running Lin -/

section Run

variable {costModel : CostModel} {D : UInt64} {P : Prog} {oracle : Oracle}

/-- `t'` is reached from `t` in exactly `n` Lin steps. -/
abbrev Steps (costModel : CostModel) (D : UInt64) (P : Prog) (oracle : Oracle) (t : State) (n : Nat) (t' : State) : Prop :=
  (sem costModel D P).run oracle t n = some t'

theorem Steps.trans {t₁ t₂ t₃ : State} {m n : Nat} (h₁ : Steps costModel D P oracle t₁ m t₂)
    (h₂ : Steps costModel D P oracle t₂ n t₃) : Steps costModel D P oracle t₁ (m + n) t₃ := by
  unfold Steps at *; rw [Sem.run_add_of h₁]; exact h₂

theorem Steps.one {t t' : State} (h : step costModel D P oracle t = some t') : Steps costModel D P oracle t 1 t' :=
  Sem.run_one h

/-- Lin state `u` is at a call instruction. -/
def AtCall (P : Prog) (u : State) : Prop := ∃ g args d, CodeAt P u.fn u.pc [.call g args d]

/-- No running state that the first `n` Lin steps from `t` step from is at a call instruction, so
those steps make no call. -/
def NoCall (costModel : CostModel) (D : UInt64) (P : Prog) (oracle : Oracle) (t : State) (n : Nat) :
    Prop :=
  ∀ m u, m < n → Steps costModel D P oracle t m u → u.world.halted = false → ¬ AtCall P u

theorem NoCall.zero {t : State} : NoCall costModel D P oracle t 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- A state at an instruction other than a call makes no call in one step. -/
theorem NoCall.at {u : State} {i : Instr} (hc : CodeAt P u.fn u.pc [i])
    (hi : ∀ g args d, i ≠ .call g args d) : NoCall costModel D P oracle u 1 := by
  intro m x hm hx _ ⟨g, args, d, hcall⟩
  have hm0 : m = 0 := by omega
  subst hm0
  have hxu : u = x := Option.some.inj hx
  subst hxu
  obtain ⟨fn, hf, hi1⟩ := hc.fetch1
  obtain ⟨fn', hf', hi2⟩ := hcall.fetch1
  rw [hf] at hf'; cases hf'
  rw [hi1] at hi2; cases hi2
  exact hi g args d rfl

theorem NoCall.trans {t₁ t₂ : State} {m n : Nat} (h₁ : NoCall costModel D P oracle t₁ m)
    (hs : Steps costModel D P oracle t₁ m t₂) (h₂ : NoCall costModel D P oracle t₂ n) :
    NoCall costModel D P oracle t₁ (m + n) := by
  intro k u hk hu hw
  by_cases hkm : k < m
  · exact h₁ k u hkm hu hw
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkm)
    have hu2 : Steps costModel D P oracle t₂ j u := by
      unfold Steps at hu ⊢; rw [Sem.run_add_of hs] at hu; exact hu
    exact h₂ j u (by omega) hu2 hw

/-- Takes the leading jumps of a matched continuation. -/
theorem MatchK.unjmp {f : Nat} {k : List Kont} {pc : Nat} {stk : List Act}
    (h : MatchK P f k pc stk) :
    ∀ t : State, t.fn = f → t.pc = pc → t.stack = stk → t.world.halted = false →
      ∃ n pc', Steps costModel D P oracle t n { t with pc := pc' } ∧ NoCall costModel D P oracle t n ∧
        Head P f k pc' stk := by
  induction h with
  | stop h =>
    intro t _ hp _ _; exact ⟨0, t.pc, rfl, NoCall.zero, rfl, by rw [hp]; exact h⟩
  | seq h₁ h₂ =>
    intro t _ hp _ _; exact ⟨0, t.pc, rfl, NoCall.zero, by rw [hp]; exact ⟨h₁, h₂⟩⟩
  | loop h₀ h₁ h₂ =>
    intro t _ hp _ _; exact ⟨0, t.pc, rfl, NoCall.zero, _, by rw [hp]; exact h₀, h₁, h₂⟩
  | ret h₀ h₁ h₂ h₃ =>
    intro t _ hp _ _
    exact ⟨0, t.pc, rfl, NoCall.zero, _, _, _, _, h₀, h₁, by rw [hp]; exact h₂, rfl, h₃⟩
  | @jmp f pc l k stk hc _ ih =>
    intro t hf hp hs hw
    obtain ⟨fn, hfn, hi⟩ := hc.fetch1
    have h1 : step costModel D P oracle t = some { t with pc := l } := by
      rw [step_fetch hw (by rw [hf]; exact hfn) (by rw [hp]; exact hi) rfl]; rfl
    obtain ⟨n, pc', hn, hnc, hh⟩ := ih { t with pc := l } hf rfl hs hw
    have hj : NoCall costModel D P oracle t 1 :=
      NoCall.at (by rw [hf, hp]; exact hc) (by intro _ _ _ h; cases h)
    exact ⟨1 + n, pc', (Steps.one h1).trans hn, hj.trans (Steps.one h1) hnc, hh⟩

theorem step_single {t : State} {i : Instr} (hw : t.world.halted = false)
    (hc : CodeAt P t.fn t.pc [i]) (hm : i.memOk t.blocks t.frame = true) :
    ∃ fn, step costModel D P oracle t = exec costModel D oracle P fn i t := by
  obtain ⟨fn, hf, hi⟩ := hc.fetch1
  exact ⟨fn, step_fetch hw hf hi hm⟩

end Run

/-! ## The simulation relation -/

/-- The size of a Flat statement, for the stuttering measure. -/
def Stmt.size : Stmt → Nat
  | .seq a b => Stmt.size a + Stmt.size b + 1
  | .ite _ t e => Stmt.size t + Stmt.size e + 1
  | .while pre _ body => Stmt.size pre + Stmt.size body + 2
  | _ => 1

/-- Sizes of the statements still pending in `seq` continuations. -/
def kontSize : List Kont → Nat
  | [] => 0
  | .seq b :: k => Stmt.size b + kontSize k
  | _ :: k => kontSize k

/-- The stuttering measure: it decreases on every Flat step that Lin matches with no step. -/
def measure (s : Flat.State) : Nat := Stmt.size s.cur + kontSize s.kont

/-- Flat state `s` is matched by Lin state `t` in program `P` when their data are equal, `s.cur` is
compiled at `(t.fn, t.pc)` and `s.kont` is matched after it. -/
structure Rel (P : Prog) (s : Flat.State) (t : State) : Prop where
  frame : t.frame = s.frame
  mem : t.mem = s.mem
  world : t.world = s.world
  clock : t.clock = s.clock
  blocks : t.blocks = s.blocks
  cur : Compiled P t.fn t.pc s.cur
  kont : MatchK P t.fn s.kont (t.pc + Stmt.len s.cur) t.stack

/-- The extern buffers of `args` lie in `[D, D + M)`. -/
def extInData (D : UInt64) (M : Nat) (fr : Flat.Frame) : List Flat.ExtArg → Bool
  | [] => true
  | .mem a n :: as => inDataN D M (a.eval fr) (n.eval fr).toNat && extInData D M fr as
  | .outMem a n :: as => inDataN D M (a.eval fr) (n.eval fr).toNat && extInData D M fr as
  | .wordOut a :: as => inDataN D M (a.eval fr) 8 && extInData D M fr as
  | _ :: as => extInData D M fr as

/-- The memory access that Flat state `s` is about to make, if any, lies in the data region
`[D, D + M)`. -/
def MemIn (D : UInt64) (M : Nat) (s : Flat.State) : Prop :=
  match s.cur with
  | .load w _ a off => inData D M (a.eval s.frame + off) w = true
  | .store w a off _ => inData D M (a.eval s.frame + off) w = true
  | .ext _ _ _ args _ => extInData D M s.frame args = true
  | _ => True

/-- The outermost live block is `[D, D + M)`. -/
def RootAt (D : UInt64) (M : Nat) (b : Blocks) : Prop := b.bottom.base = D ∧ b.bottom.size = M

/-- An access inside `[D, D + M)` is allowed when the outermost block is `[D, D + M)`. -/
theorem holds_of_inDataN {b : Blocks} {D : UInt64} {M : Nat} {a : UInt64} {n : Nat}
    (hb : RootAt D M b) (h : inDataN D M a n = true) : b.holds a n = true :=
  Blocks.holds_of_bottom (by rw [hb.1, hb.2]; exact h)

/-- Extern buffers inside `[D, D + M)` are allowed when the outermost block is `[D, D + M)`. -/
theorem extMemOk_of_extInData {b : Blocks} {D : UInt64} {M : Nat} {fr : Flat.Frame} (hb : RootAt D M b) :
    ∀ {args : List Flat.ExtArg}, extInData D M fr args = true → extMemOk b fr args = true
  | [], _ => rfl
  | .word _ :: _, h | .bytes _ :: _, h | .out _ :: _, h =>
    by simpa [extInData, extMemOk] using extMemOk_of_extInData hb (by simpa [extInData] using h)
  | .mem _ _ :: _, h | .outMem _ _ :: _, h | .wordOut _ :: _, h => by
    simp only [extInData, extMemOk, Bool.and_eq_true] at h ⊢
    exact ⟨holds_of_inDataN hb h.1, extMemOk_of_extInData hb h.2⟩

/-- The claim of `sim_step_path` for a Flat state `s` whose successor is `next`: from the Lin state
`t`, Lin takes `n` steps to a state related to `next`, the measure decreases if `n = 0`, and Lin makes
no call on the way unless `s` is a call, which Lin matches by one instruction. -/
def StepMatch (costModel : CostModel) (D : UInt64) (oracle : Oracle) (P : Prog) (s next : Flat.State)
    (t : State) : Prop :=
  ∃ n t', Steps costModel D P oracle t n t' ∧ Rel P next t' ∧
    (0 < n ∨ measure next < measure s) ∧
    (NoCall costModel D P oracle t n ∨
      (∃ name fr mem body ret args d data, s.cur = .call name fr mem body ret args d data) ∧ n = 1)

/-- A Flat `skip` is matched. Lin jumps to the code of the continuation's next frame and, when
that frame ends the function, a loop's iteration or a call, runs its one instruction: the stop, the
loop's test or the return. -/
theorem sim_step_skip (costModel : CostModel) (D : UInt64) (oracle : Oracle) (P : Prog)
    {kont : List Kont} {fn pc : Nat} {tframe : Flat.Frame} {stk : List Act} {tmem : Flat.Heap}
    {tworld : World} {tclock : Nat} {tblk : Blocks} (hh : tworld.halted = false) (hv : ∃ f, P.funs[fn]? = some f)
    (hk : MatchK P fn kont (pc + Stmt.len Stmt.skip) stk) :
    StepMatch costModel D oracle P ⟨.skip, kont, tframe, tmem, tworld, tclock, tblk⟩
      (Flat.exec1 costModel D oracle ⟨.skip, kont, tframe, tmem, tworld, tclock, tblk⟩)
      ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ := by
  have stepAt' : ∀ {pc' : Nat} {stk' : List Act} {i : Instr}, CodeAt P fn pc' [i] →
      i.memOk tblk tframe = true →
      ∃ fnr, step costModel D P oracle ⟨fn, pc', tframe, stk', tmem, tworld, tclock, tblk⟩ =
        exec costModel D oracle P fnr i ⟨fn, pc', tframe, stk', tmem, tworld, tclock, tblk⟩ :=
    fun hc hm => step_single (t := ⟨fn, _, tframe, _, tmem, tworld, tclock, tblk⟩) hh hc hm
  unfold StepMatch
  cases kont with
  | nil =>
    obtain ⟨n, pc', hn, hnc, hstk, hj⟩ := 
      hk.unjmp (costModel := costModel) (D := D) (oracle := oracle) ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ rfl rfl rfl
        hh
    subst hstk
    obtain ⟨fnr, hs⟩ := stepAt' (stk' := []) hj rfl
    refine ⟨n + 1, _, hn.trans (Steps.one (by rw [hs]; rfl)), ?_, Or.inl (Nat.succ_pos _),
      Or.inl (hnc.trans hn (NoCall.at hj (by intro _ _ _ h; cases h)))⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, Compiled.skip hv _, MatchK.stop hj⟩
  | cons k₀ k =>
    cases k₀ with
    | seq b =>
      obtain ⟨n, pc', hn, hnc, hb, hk'⟩ := 
        hk.unjmp (costModel := costModel) (D := D) (oracle := oracle) ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ rfl rfl rfl
          hh
      refine ⟨n, _, hn, ⟨rfl, rfl, rfl, rfl, rfl, hb, hk'⟩, Or.inr ?_, Or.inl hnc⟩
      simp only [Flat.exec1, measure, kontSize, Stmt.size]; omega
    | loop pre c body =>
      obtain ⟨n, pc', hn, hnc, L, hpc, hW, hk'⟩ := 
        hk.unjmp (costModel := costModel) (D := D) (oracle := oracle) ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ rfl rfl rfl
          hh
      obtain ⟨_, hjz, hbody, hjmp⟩ := hW.while
      rw [← hpc] at hjz
      obtain ⟨fnr, hs⟩ := stepAt' hjz rfl
      refine ⟨n + 1, _, hn.trans (Steps.one (by rw [hs]; rfl)), ?_, Or.inl (Nat.succ_pos _),
        Or.inl (hnc.trans hn (NoCall.at hjz (by intro _ _ _ h; cases h)))⟩
      simp only [Flat.exec1]
      by_cases hc0 : c.eval tframe = 0
      · simp only [hc0, ite_true]
        exact ⟨rfl, rfl, rfl, rfl, rfl, Compiled.skip hv _, hk'⟩
      · simp only [hc0, ite_false]
        refine ⟨rfl, rfl, rfl, rfl, rfl, by rw [hpc]; exact hbody, ?_⟩
        refine MatchK.jmp (l := L) (by rw [hpc]; exact hjmp) (MatchK.seq hW hk')
    | ret ops d saved =>
      obtain ⟨n, pc', hn, hnc, fnr, g, rpc, st, hfn, hret, hcode, hstk, hk'⟩ :=
        hk.unjmp (costModel := costModel) (D := D) (oracle := oracle) ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ rfl rfl
          rfl hh
      subst hstk
      obtain ⟨fn', hfn', hi⟩ := hcode.fetch1
      rw [hfn] at hfn'; cases hfn'
      have hs := step_fetch (costModel := costModel) (D := D) (oracle := oracle) 
        (s := ⟨fn, pc', tframe, ⟨g, rpc, saved, d⟩ :: st, tmem, tworld, tclock, tblk⟩)
        hh hfn hi rfl
      refine ⟨n + 1, _, hn.trans (Steps.one (by rw [hs]; rfl)), ?_, Or.inl (Nat.succ_pos _),
        Or.inl (hnc.trans hn (NoCall.at hcode (by intro _ _ _ h; cases h)))⟩
      simp only [Flat.exec1]
      exact ⟨by simp [hret], rfl, rfl, rfl, rfl, Compiled.skip hk'.valid _, hk'⟩

/-- One Flat step is matched. From related states, Lin takes `n` steps to a state related to
Flat's successor, and if `n = 0` the measure decreases. The Flat state's memory access, if any,
must lie in `P`'s data region. Lin makes no call on the way unless the Flat step is a call, which
Lin matches by the one call instruction. -/
theorem sim_step_path (costModel : CostModel) (D : UInt64) (oracle : Oracle) (P : Prog) (s : Flat.State)
    (t : State) (h : Rel P s t) (hmi : MemIn D P.mem s) (hroot : RootAt D P.mem s.blocks) :
    ∃ n t', Steps costModel D P oracle t n t' ∧ Rel P (Flat.next costModel D oracle s) t' ∧
      (0 < n ∨ measure (Flat.next costModel D oracle s) < measure s) ∧
      (NoCall costModel D P oracle t n ∨
        (∃ name fr mem body ret args d data, s.cur = .call name fr mem body ret args d data) ∧ n = 1) := by
  obtain ⟨cur, kont, frame, mem, world, clock, blk⟩ := s
  obtain ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ := t
  obtain ⟨hf, hm, hw, hc, hb, hcur, hk⟩ := h
  simp only at hf hm hw hc hb hcur hk hroot
  subst hf hm hw hc hb
  cases hh : tworld.halted with
  | true =>
    refine ⟨1, _, Steps.one (step_halted costModel D P oracle _ hh), ?_, Or.inl Nat.one_pos,
      Or.inl fun m u hm hu hw => ?_⟩
    rotate_left
    · have hm0 : m = 0 := by omega
      subst hm0
      have hxu := Option.some.inj hu
      subst hxu
      simp [hh] at hw
    simp only [Flat.next, hh, ite_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hcur, hk⟩
  | false =>
  simp only [Flat.next, hh, Bool.false_eq_true, ite_false]
  have hv := hcur.valid
  have stepAt' : ∀ {pc' : Nat} {stk' : List Act} {i : Instr}, CodeAt P fn pc' [i] →
      i.memOk tblk tframe = true →
      ∃ fnr, step costModel D P oracle ⟨fn, pc', tframe, stk', tmem, tworld, tclock, tblk⟩ =
        exec costModel D oracle P fnr i ⟨fn, pc', tframe, stk', tmem, tworld, tclock, tblk⟩ :=
    fun hc hm => step_single (t := ⟨fn, _, tframe, _, tmem, tworld, tclock, tblk⟩) hh hc hm
  cases cur with
  | skip =>
    exact sim_step_skip costModel D oracle P hh hv hk
  | seq a b =>
    obtain ⟨ha, hb⟩ := hcur.seq
    refine ⟨0, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, ha, MatchK.seq hb ?_⟩, Or.inr ?_, Or.inl NoCall.zero⟩
    · simp only [Stmt.len] at hk; rw [Nat.add_assoc]; exact hk
    · simp only [Flat.exec1, measure, kontSize, Stmt.size]; omega
  | mov _ _ | bin _ _ _ _ | load _ _ _ _ | store _ _ _ _ | ext _ _ _ _ _ | tick _ | base _ | block _ =>
    have hsc := hcur.single (fun _ => rfl)
    obtain ⟨fnr, hs⟩ := stepAt' hsc (by first | rfl | exact holds_of_inDataN hroot hmi | exact extMemOk_of_extInData hroot hmi)
    exact ⟨1, _, Steps.one (by rw [hs]; rfl), ⟨rfl, rfl, rfl, rfl, rfl, Compiled.skip hv _, hk⟩,
      Or.inl Nat.one_pos, Or.inl (NoCall.at hsc (by intro _ _ _ h; cases h))⟩
  | ite c a b =>
    obtain ⟨hjz, ha, hjmp, hb⟩ := hcur.ite
    obtain ⟨fnr, hs⟩ := stepAt' hjz rfl
    refine ⟨1, _, Steps.one (by rw [hs]; rfl), ?_, Or.inl Nat.one_pos,
      Or.inl (NoCall.at hjz (by intro _ _ _ h; cases h))⟩
    simp only [Flat.exec1]
    have hk2 : MatchK P fn kont (pc + Stmt.len a + 2 + Stmt.len b) stk := by
      simp only [Stmt.len] at hk
      rw [show pc + Stmt.len a + 2 + Stmt.len b = pc + (Stmt.len a + Stmt.len b + 2) by omega]
      exact hk
    by_cases hc0 : c.eval tframe = 0
    · simp only [hc0, ite_true]
      exact ⟨rfl, rfl, rfl, rfl, rfl, hb, hk2⟩
    · simp only [hc0, ite_false]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ha, MatchK.jmp hjmp hk2⟩
  | «while» pre c body =>
    have ⟨hpre, _⟩ := hcur.while
    refine ⟨0, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, hpre, MatchK.loop rfl hcur hk⟩, Or.inr ?_, Or.inl NoCall.zero⟩
    simp only [Flat.exec1, measure, kontSize, Stmt.size]; omega
  | call name fr body ret args d data =>
    obtain ⟨g, fng, hcall, hg, hret, hbody, hretc, hdata⟩ := hcur.call
    obtain ⟨fnr, hs⟩ := stepAt' hcall rfl
    refine ⟨1, _, Steps.one (by rw [hs]; rfl), ⟨rfl, by simp [Flat.exec1, hg, hdata], rfl, rfl,
      by simp [Flat.exec1, hg, hdata], hbody, ?_⟩,
      Or.inl Nat.one_pos, Or.inr ⟨⟨_, _, _, _, _, _, _, _, rfl⟩, rfl⟩⟩
    exact MatchK.ret hg hret (by simp only [Flat.exec1, Nat.zero_add]; exact hretc) hk

/-- One Flat step is matched. From related states, Lin takes `n` steps to a state related to
Flat's successor, and if `n = 0` the measure decreases. The Flat state's memory access, if any,
must lie in `P`'s data region. -/
theorem sim_step (costModel : CostModel) (D : UInt64) (oracle : Oracle) (P : Prog) (s : Flat.State) (t : State)
    (h : Rel P s t) (hmi : MemIn D P.mem s) (hroot : RootAt D P.mem s.blocks) :
    ∃ n t', Steps costModel D P oracle t n t' ∧ Rel P (Flat.next costModel D oracle s) t' ∧
      (0 < n ∨ measure (Flat.next costModel D oracle s) < measure s) := by
  obtain ⟨n, t', hn, hr, hd, -⟩ := sim_step_path costModel D oracle P s t h hmi hroot
  exact ⟨n, t', hn, hr, hd⟩

/-! ## The forward simulation -/

/-- The forward simulation from Flat to Lin with factor 1, for any Lin program `P`, along Flat
states that satisfy an invariant `Inv`. `Inv` must be closed under Flat steps and put every memory
access in `P`'s data region. The index is the stuttering measure and the relation is `Rel P`
together with `Inv`. -/
def linSimI (P : Prog) (D : UInt64) (oracle : Oracle) (costModel : CostModel) (Inv : Flat.State → Prop)
    (hinv : ∀ s, Inv s → Inv (Flat.next costModel D oracle s))
    (hmem : ∀ s, Inv s → MemIn D P.mem s ∧ RootAt D P.mem s.blocks) :
    FwdSim (Flat.sem costModel D) (Lin.sem costModel D P) oracle where
  Idx := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  R i s t := i = measure s ∧ Rel P s t ∧ Inv s
  factor := 1
  events_eq := by
    intro _ s t h
    show s.world.events = t.world.events
    rw [h.2.1.world]
  step := by
    intro i s t s' h hs
    cases hs
    obtain ⟨n, t', hn, hR, hd⟩ := sim_step costModel D oracle P s t h.2.1 (hmem s h.2.2).1 (hmem s h.2.2).2
    refine ⟨measure (Flat.next costModel D oracle s), t', n, hn, ⟨rfl, hR, hinv s h.2.2⟩, ?_, ?_⟩
    · rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (h.1 ▸ hd)
    · show t'.clock + 1 * s.clock ≤ t.clock + 1 * (Flat.next costModel D oracle s).clock
      rw [hR.clock, h.2.1.clock]; omega

/-- The functions hoisted from `fp.main` agree with the linearization of `fp`. -/
theorem agrees_hoist (fp : Flat.Prog) (M : Nat) :
    Agrees (hoistS fp.main []).2 (linearize fp M) := by
  intro i e hi
  obtain ⟨n, hn, hname⟩ := nameFns_nameOf hi
  have hl : i < (Flat.Tab.nameFns (hoistS fp.main []).2).length :=
    (List.getElem?_eq_some_iff.1 hn).1
  refine ⟨linFn { e with name := n }, ?_, rfl, rfl, rfl, hname, rfl⟩
  simp only [linearize, linearizeTab, Flat.hoist]
  rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hn]; rfl

/-- The main function of the linearization of `fp`. -/
theorem linearize_main (fp : Flat.Prog) (M : Nat) :
    (linearize fp M).funs[(linearize fp M).main]? =
      some ⟨"main", fp.frame, linT (hoistS fp.main []).1 0 ++ [.jmp (Stmt.len fp.main)], [], 0⟩ := by
  simp [linearize, linearizeTab, Flat.hoist, len_hoistS]

theorem linearize_main_eq (fp : Flat.Prog) (M : Nat) :
    (linearize fp M).main = (hoistS fp.main []).2.length := by
  simp [linearize, linearizeTab, Flat.hoist, Flat.Tab.nameFns_length]

/-- The initial states of a Flat program and of its linearization are related. -/
theorem rel_init (fp : Flat.Prog) (M : Nat) (start : Start) :
    Rel (linearize fp M) (fp.init start) ((linearize fp M).init start) := by
  have hmain := linearize_main fp M
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], agrees_hoist fp M, _, hmain, _, rfl⟩, ?_⟩
  refine MatchK.stop ⟨_, hmain, [], ?_⟩
  simp only [Flat.Prog.init, Prog.init, Nat.zero_add, List.append_nil]
  rw [← len_hoistS fp.main [], ← linT_length _ 0]; exact List.drop_left' rfl

/-! ## No recursion -/

/-- The calls of the code of a statement whose calls name functions below `n` go below `n`. -/
theorem linT_calls {n : Nat} : ∀ (s : Flat.Tab.Stmt) (pc : Nat), s.CallsBelow n →
    ∀ g a d, Instr.call g a d ∈ linT s pc → g < n
  | .seq a b, pc, h, g, x, d, hm => by
    simp only [linT, List.mem_append] at hm
    exact hm.elim (linT_calls a _ h.1 g x d) (linT_calls b _ h.2 g x d)
  | .ite _ a b, pc, h, g, x, d, hm | .while a _ b, pc, h, g, x, d, hm => by
    simp only [linT, List.mem_append, List.mem_singleton, reduceCtorEq, or_false,
      false_or] at hm
    rcases hm with hm | hm
    · exact linT_calls a _ h.1 g x d hm
    · exact linT_calls b _ h.2 g x d hm
  | .call g' _ _, _, h, g, x, d, hm => by
    simp only [linT, List.mem_singleton, Instr.call.injEq] at hm
    rw [hm.1]; exact h
  | .skip, _, _, _, _, _, hm | .mov .., _, _, _, _, _, hm | .bin .., _, _, _, _, _, hm
  | .load .., _, _, _, _, _, hm | .store .., _, _, _, _, _, hm | .ext .., _, _, _, _, _, hm
  | .tick _, _, _, _, _, _, hm | .base _, _, _, _, _, _, hm
  | .block _, _, _, _, _, _, hm => by simp [linT] at hm

/-- A program in table form whose functions come before their callers compiles to a Lin program
in which every call goes to a function with a smaller index. -/
theorem linearizeTab_callsDown (tp : Flat.Tab.Prog) (M : Nat) (h : tp.Down) :
    (linearizeTab tp M).CallsDown := by
  intro i fn hi g x d hm
  simp only [linearizeTab] at hi
  rw [List.getElem?_append] at hi
  split at hi
  · rename_i hlt
    simp only [List.getElem?_map, List.length_map] at hi hlt
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hi
    simp only [linFn, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
    exact linT_calls _ _ (h.1 i e he) g x d hm
  · rename_i hlt
    simp only [List.getElem?_singleton, List.length_map] at hi hlt
    split at hi
    · cases hi
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
      have := linT_calls _ _ h.2 g x d hm; omega
    · cases hi

/-- In a linearized program every call goes to a function with a smaller index, so there is no
recursion. -/
theorem linearize_callsDown (fp : Flat.Prog) (M : Nat) : (linearize fp M).CallsDown :=
  linearizeTab_callsDown _ M (Flat.Tab.hoist_down fp)

/-! ## Frame sizes -/

/-- The callee need of the code of a hoisted statement is the Flat call measure of the
statement. -/
theorem hoist_callMax (frameModel : FrameModel) (P : Prog) : ∀ (s : Stmt) (pc : Nat) (fs : List Flat.Tab.Fn),
    Flat.Tab.Down fs → Agrees (hoistS s fs).2 P →
    callMax (needs frameModel P.funs) (linT (hoistS s fs).1 pc) = Stmt.callBytes frameModel s
  | .seq a b, pc, fs, hd, h => by
    simp only [hoistS, linT, callMax_append, Stmt.callBytes, len_hoistS] at h ⊢
    rw [hoist_callMax frameModel P a pc fs hd (h.mono (hoistS_prefix b _)),
      hoist_callMax frameModel P b _ _ (Flat.Tab.hoistS_down a fs hd).1 h]
  | .ite c t e, pc, fs, hd, h => by
    simp only [hoistS, linT, callMax_append, Stmt.callBytes, len_hoistS] at h ⊢
    rw [hoist_callMax frameModel P t _ fs hd (h.mono (hoistS_prefix e _)),
      hoist_callMax frameModel P e _ _ (Flat.Tab.hoistS_down t fs hd).1 h]
    simp only [callMax]; omega
  | .while pre c body, pc, fs, hd, h => by
    simp only [hoistS, linT, callMax_append, Stmt.callBytes, len_hoistS] at h ⊢
    rw [hoist_callMax frameModel P pre _ fs hd (h.mono (hoistS_prefix body _)),
      hoist_callMax frameModel P body _ _ (Flat.Tab.hoistS_down pre fs hd).1 h]
    simp only [callMax]; omega
  | .call name fr mem body ret args d data, _, fs, hd, h => by
    simp only [hoistS, linT, Stmt.callBytes] at h ⊢
    have hb := Flat.Tab.hoistS_down body fs hd
    have ha := addFn_down ⟨name, fr, mem, (hoistS body fs).1, ret, args.length, data⟩ _ hb.1 hb.2
    obtain ⟨fn, hg, hfr, hcode, -, -, hdata⟩ := h _ _ (addFn_get ⟨name, fr, mem, (hoistS body fs).1, ret, args.length, data⟩ _)
    have hc : ∀ g' a d, Instr.call g' a d ∈ linT (hoistS body fs).1 0 ++ [.ret] →
        g' < (addFn ⟨name, fr, mem, (hoistS body fs).1, ret, args.length, data⟩ (hoistS body fs).2).1 := by
      intro g' a d hm
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
      exact linT_calls _ _ ha.2.1 g' a d hm
    simp only [callMax, List.getD_eq_getElem?_getD, needs_get frameModel _ _ _ hg, Option.getD_some,
      fnNeed, callMax_take _ _ _ hc, hfr, hcode, callMax_append, Fn.dataW, hdata,
      hoist_callMax frameModel P body 0 fs hd (h.mono (addFn_prefix _ _))]
    omega
  | .ext .., _, _, _, _ => by simp [hoistS, linT, callMax, Stmt.callBytes]
  | .skip, _, _, _, _ | .mov .., _, _, _, _ | .bin .., _, _, _, _ | .load .., _, _, _, _
  | .store .., _, _, _, _ | .tick _, _, _, _, _ | .base _, _, _, _, _
  | .block _, _, _, _, _ => rfl

/-- The static stack bound of a linearized program is exactly the main frame plus the Flat call
measure, in which every callee is counted with its declared frame. -/
theorem linearize_stackBytes (frameModel : FrameModel) (fp : Flat.Prog) (M : Nat) :
    (linearize fp M).stackBytes frameModel = frameModel.frame fp.frame + Stmt.callBytes frameModel fp.main := by
  have hd := Flat.Tab.hoistS_down fp.main [] (fun _ _ h => by simp at h)
  have hc : ∀ g' a d, Instr.call g' a d ∈
      linT (hoistS fp.main []).1 0 ++ [.jmp (Stmt.len fp.main)] → g' < (linearize fp M).main := by
    intro g' a d hm
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
    rw [linearize_main_eq]; exact linT_calls _ _ hd.2 g' a d hm
  simp only [Prog.stackBytes, List.getD_eq_getElem?_getD]
  rw [needs_get frameModel _ _ _ (linearize_main fp M)]
  simp only [Option.getD_some, fnNeed, callMax_take _ _ _ hc, callMax_append, Fn.dataW,
    hoist_callMax frameModel _ fp.main 0 [] (fun _ _ h => by simp at h) (agrees_hoist fp M)]
  simp only [callMax]; omega

/-! ## Well-formedness of linearized code -/

/-- Lin's and Flat's `OpsBelow` are the same predicate. -/
theorem opsBelow_flat (ops : List Operand) (n : Nat) : OpsBelow ops n = Flat.OpsBelow ops n :=
  rfl

/-- Linearized code is well formed when the Flat statement stays within its frame. Every
instruction of the code, placed in function `i` with frame `fr` and code length `len`, and every
function that hoisting creates satisfy the Lin well-formedness conditions. -/
theorem hoist_wf (P : Prog) : ∀ (s : Stmt) (pc : Nat) (fs : List Flat.Tab.Fn) (i fr len : Nat),
    s.Within fr → Agrees (hoistS s fs).2 P → (hoistS s fs).2.length ≤ i →
    pc + Stmt.len s < len →
    (∀ ins ∈ linT (hoistS s fs).1 pc, ins.Wf P i fr len) ∧
    (∀ (j : Nat) (fn : Fn), fs.length ≤ j → j < (hoistS s fs).2.length →
      P.funs[j]? = some fn → fn.Wf P j)
  | .seq a b, pc, fs, i, fr, len, hw, hp, hi, hl => by
    have hpb := hoistS_prefix b (hoistS a fs).2
    simp only [hoistS, linT, Stmt.len, len_hoistS] at hp hi hl ⊢
    have := hoist_wf P a pc fs i fr len hw.1 (hp.mono hpb) (Nat.le_trans hpb.length_le hi)
      (by omega)
    have := hoist_wf P b (pc + Stmt.len a) _ i fr len hw.2 hp hi (by omega)
    grind
  | .ite c t e, pc, fs, i, fr, len, hw, hp, hi, hl => by
    have hpe := hoistS_prefix e (hoistS t fs).2
    simp only [hoistS, linT, Stmt.len, len_hoistS] at hp hi hl ⊢
    have := hoist_wf P t (pc + 1) fs i fr len hw.2.1 (hp.mono hpe)
      (Nat.le_trans hpe.length_le hi) (by omega)
    have := hoist_wf P e (pc + Stmt.len t + 2) _ i fr len hw.2.2 hp hi (by omega)
    simp only [Stmt.Within] at hw
    grind [Instr.Wf, opsBelow_flat]
  | .while pre c body, pc, fs, i, fr, len, hw, hp, hi, hl => by
    have hpb := hoistS_prefix body (hoistS pre fs).2
    simp only [hoistS, linT, Stmt.len, len_hoistS] at hp hi hl ⊢
    have := hoist_wf P pre pc fs i fr len hw.1 (hp.mono hpb) (Nat.le_trans hpb.length_le hi)
      (by omega)
    have := hoist_wf P body (pc + Stmt.len pre + 1) _ i fr len hw.2.2 hp hi (by omega)
    simp only [Stmt.Within] at hw
    grind [Instr.Wf, opsBelow_flat]
  | .mov .., _, _, _, _, _, hw, _, _, _ | .bin .., _, _, _, _, _, hw, _, _, _
  | .load .., _, _, _, _, _, hw, _, _, _ | .store .., _, _, _, _, _, hw, _, _, _
  | .ext .., _, _, _, _, _, hw, _, _, _ | .tick _, _, _, _, _, _, hw, _, _, _
  | .base _, _, _, _, _, _, hw, _, _, _ | .block _, _, _, _, _, _, hw, _, _, _
  | .skip, _, _, _, _, _, hw, _, _, _ => by
    simp only [hoistS, linT, Stmt.Within, List.mem_singleton, forall_eq] at *
    grind [Instr.Wf, opsBelow_flat]
  | .call name fr' mem body ret args d data, pc, fs, i, fr, len, hw, hp, hi, hl => by
    obtain ⟨hwb, hret, hargs, hargsb, hdst⟩ := hw
    simp only [hoistS, linT] at hp hi ⊢
    have hlt := (List.getElem?_eq_some_iff.1
      (addFn_get ⟨name, fr', mem, (hoistS body fs).1, ret, args.length, data⟩ (hoistS body fs).2)).1
    obtain ⟨fn, hg, hfr, hcode, hret', -⟩ := hp _ _ (addFn_get _ _)
    have ih := hoist_wf P body 0 fs (hoistS body fs).2.length fr' (Stmt.len body + 1) hwb
      (hp.mono (addFn_prefix _ _)) (Nat.le_refl _) (by omega)
    refine ⟨fun ins hm => ?_, fun j f hj1 hj2 hjf => ?_⟩
    · simp only [List.mem_singleton] at hm; subst hm
      exact ⟨by omega, hargsb, _, hg, by rw [hfr]; exact hargs, by rw [hret']; exact hdst⟩
    · rcases addFn_cases ⟨name, fr', mem, (hoistS body fs).1, ret, args.length, data⟩ (hoistS body fs).2 with
        ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [h1] at hj2; exact ih.2 j f hj1 hj2 hjf
      · rw [h1, List.length_append, List.length_singleton] at hj2
        rcases Nat.lt_or_ge j (hoistS body fs).2.length with h' | h'
        · exact ih.2 j f hj1 h' hjf
        · obtain rfl : j = (hoistS body fs).2.length := by omega
          rw [h2] at hg; rw [hg] at hjf; cases hjf
          refine ⟨by rw [hfr, hret']; exact hret, fun ins hm => ?_⟩
          rw [hfr, hcode]
          simp only [List.length_append, List.length_singleton, linT_length, len_hoistS]
          rw [hcode] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact ih.1 ins hm
          · simp only [List.mem_singleton] at hm; subst hm; trivial

/-- A linearized program is well formed when the Flat main statement stays within the declared main
frame. Its slots, jump targets, callee indices, argument counts and result ranges then all fit the
declared frames, and calls go only to smaller indices. -/
theorem linearize_wf (fp : Flat.Prog) (M : Nat) (h : fp.main.Within fp.frame) :
    (linearize fp M).Wf := by
  have hg := linearize_main fp M
  have hm := linearize_main_eq fp M
  obtain ⟨ia, fa⟩ := hoist_wf (linearize fp M) fp.main 0 [] (hoistS fp.main []).2.length
    fp.frame (Stmt.len fp.main + 1) h (agrees_hoist fp M) (Nat.le_refl _) (by omega)
  have hlen : (linearize fp M).funs.length = (hoistS fp.main []).2.length + 1 := by
    simp [linearize, linearizeTab, Flat.hoist, Flat.Tab.nameFns_length]
  refine ⟨by omega, fun j fn hj => ?_⟩
  have hjl : j < (linearize fp M).funs.length := (List.getElem?_eq_some_iff.1 hj).1
  rcases Nat.lt_or_ge j (hoistS fp.main []).2.length with h' | h'
  · exact fa j fn (Nat.zero_le _) h' hj
  · have hj' : j = (linearize fp M).main := by omega
    subst hj'
    rw [hg] at hj; cases hj
    refine ⟨fun x hx => by simp at hx, fun ins hm => ?_⟩
    simp only [List.length_append, List.length_singleton, linT_length, len_hoistS]
    rcases List.mem_append.1 hm with hm | hm
    · rw [linearize_main_eq]; exact ia ins hm
    · simp only [List.mem_singleton] at hm; subst hm; show _ < _; omega

/-! ## The data region of a lowered program

The lowering `lower` keeps every Core value in byte memory at addresses
`[D, D + Program.memBytes)`, with the root at `D` and every activation's values above it. Its Lin
image `linearize fp M` has that data region, so Lin's `load` and `store` outside `[D, D + M)` are
stuck, which lets `select` keep Lin's memory in a machine region of exactly `M` bytes.

`InBounds costModel D oracle fp M` states that every Flat state reachable from `fp.init` accesses
memory only in `[D, D + M)`. Under it, `linearize_sim` is the simulation from Flat to Lin with the
data region. The decidable check `withinB` decides `Flat.Stmt.Within`, so that the lowering can
prove its code stays within its frames and its linearization is therefore well formed.
-/

/-! ## The bounds hypothesis -/

/-- Every Flat state reachable from `fp.init` under `costModel`, `D` and `oracle` makes its memory
access, if any, inside `[D, D + M)`. -/
def InBounds (costModel : CostModel) (D : UInt64) (oracle : Oracle) (fp : Flat.Prog) (M : Nat)
    (start : Start) : Prop :=
  ∀ s, Flat.Reach costModel D oracle (fp.init start) s → MemIn D M s

/-- A Flat step keeps the outermost block. -/
theorem bottom_next (costModel : CostModel) (D : UInt64) (oracle : Oracle) (s : Flat.State) :
    (Flat.next costModel D oracle s).blocks.bottom = s.blocks.bottom := by
  unfold Flat.next Flat.exec1
  split <;> (try split) <;> (try split) <;> simp

/-- Every state reached from `s₀` has the outermost block of `s₀`. -/
theorem bottom_reach {costModel : CostModel} {D : UInt64} {oracle : Oracle} {s₀ s : Flat.State}
    (h : Flat.Reach costModel D oracle s₀ s) : s.blocks.bottom = s₀.blocks.bottom := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing s₀ with
  | zero => rfl
  | succ n ih => rw [Flat.nextN, ih, bottom_next]

/-! ## The simulation -/

theorem reach_next {costModel : CostModel} {D : UInt64} {oracle : Oracle} {s₀ s : Flat.State} (h : Flat.Reach costModel D oracle s₀ s) :
    Flat.Reach costModel D oracle s₀ (Flat.next costModel D oracle s) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, by rw [Flat.nextN_add]; rfl⟩

/-- The forward simulation from Flat to Lin with a data region, with factor 1, along the Flat states
reachable from `fp.init`, provided every such state accesses only `[D, D + M)`. -/
def linearize_sim (fp : Flat.Prog) (M : Nat) (D : UInt64) (oracle : Oracle) (costModel : CostModel)
    (start : Start) (hroot : start.root.base = D ∧ start.root.size = M)
    (hB : InBounds costModel D oracle fp M start) :
    FwdSim (Flat.sem costModel D) (Lin.sem costModel D (linearize fp M)) oracle :=
  linSimI (linearize fp M) D oracle costModel (Flat.Reach costModel D oracle (fp.init start))
    (fun _ h => reach_next h) (fun s h => ⟨hB s h, by
      show s.blocks.bottom.base = D ∧ s.blocks.bottom.size = M
      rw [bottom_reach h]; exact hroot⟩)

theorem linearize_sim_init (fp : Flat.Prog) (M : Nat) (D : UInt64) (oracle : Oracle) (costModel : CostModel)
    (start : Start) (hroot : start.root.base = D ∧ start.root.size = M)
    (hB : InBounds costModel D oracle fp M start) :
    (linearize_sim fp M D oracle costModel start hroot hB).R (measure (fp.init start)) (fp.init start)
      ((linearize fp M).init start) :=
  ⟨rfl, rel_init fp M start, Flat.Reach.refl _⟩

/-- `linearize` is correct. It is a forward simulation with factor 1 from Flat to Lin with the data
region, relating the initial states. -/
theorem linearize_sound (fp : Flat.Prog) (M : Nat) (D : UInt64) (oracle : Oracle) (costModel : CostModel)
    (start : Start) (hroot : start.root.base = D ∧ start.root.size = M)
    (hB : InBounds costModel D oracle fp M start) :
    ∃ sim : FwdSim (Flat.sem costModel D) (Lin.sem costModel D (linearize fp M)) oracle, sim.factor = 1 ∧
      ∃ i, sim.R i (fp.init start) ((linearize fp M).init start) :=
  ⟨linearize_sim fp M D oracle costModel start hroot hB, rfl, _,
    linearize_sim_init fp M D oracle costModel start hroot hB⟩

/-! ## A decidable frame check -/

/-- A decidable form of `OpsBelow`. -/
def opsBelowB (ops : List Operand) (n : Nat) : Bool :=
  ops.all fun o => match o with
    | .slot x => decide (x < n)
    | .imm _ => true

theorem opsBelowB_spec {ops : List Operand} {n : Nat} (h : opsBelowB ops n = true) :
    Flat.OpsBelow ops n := by
  intro x hx
  have := List.all_eq_true.1 h _ hx
  simpa using this

/-- A decidable form of `Flat.Stmt.Within`, by structural recursion. -/
def withinB : Stmt → Nat → Bool
  | .skip, _ => true
  | .seq a b, n => withinB a n && withinB b n
  | .mov x a, n => decide (x < n) && opsBelowB [a] n
  | .bin _ x a b, n => decide (x < n) && opsBelowB [a, b] n
  | .load _ x a _, n => decide (x < n) && opsBelowB [a] n
  | .store _ a _ b, n => opsBelowB [a, b] n
  | .ite c a b, n => opsBelowB [c] n && withinB a n && withinB b n
  | .while p c b, n => withinB p n && opsBelowB [c] n && withinB b n
  | .call _ fr _ body ret args d _, n =>
    withinB body fr && opsBelowB ret fr && decide (args.length ≤ fr) && opsBelowB args n &&
      decide (d + ret.length ≤ n)
  | .ext _ _ x args _, n =>
    decide (x < n) && (args.all fun a => match a with
      | .word o => opsBelowB [o] n
      | .bytes _ => true
      | .mem a l => opsBelowB [a, l] n
      | .out _ => true
      | .outMem a l => opsBelowB [a, l] n
      | .wordOut a => opsBelowB [a] n)
  | .tick _, _ => true
  | .base x, n | .block x, n => decide (x < n)

theorem withinB_spec : ∀ (s : Stmt) (n : Nat), withinB s n = true → s.Within n
  | .skip, _, _ => trivial
  | .seq a b, n, h => by
    simp only [withinB, Bool.and_eq_true] at h
    exact ⟨withinB_spec a n h.1, withinB_spec b n h.2⟩
  | .mov x a, n, h => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, opsBelowB_spec h.2⟩
  | .bin _ x a b, n, h => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, opsBelowB_spec h.2⟩
  | .load _ x a _, n, h => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, opsBelowB_spec h.2⟩
  | .store _ a _ b, n, h => opsBelowB_spec h
  | .ite c a b, n, h => by
    simp only [withinB, Bool.and_eq_true] at h
    exact ⟨opsBelowB_spec h.1.1, withinB_spec a n h.1.2, withinB_spec b n h.2⟩
  | .while p c b, n, h => by
    simp only [withinB, Bool.and_eq_true] at h
    exact ⟨withinB_spec p n h.1.1, opsBelowB_spec h.1.2, withinB_spec b n h.2⟩
  | .call _ fr _ body ret args d _, n, h => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨withinB_spec body fr h.1.1.1.1, opsBelowB_spec h.1.1.1.2, h.1.1.2,
      opsBelowB_spec h.1.2, h.2⟩
  | .ext _ _ x args _, n, h => by
    simp only [withinB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, fun o ho => ?_, fun a l ha => ?_, fun a l ha => ?_⟩
    · have := List.all_eq_true.1 h.2 _ ho
      exact opsBelowB_spec (by simpa using this)
    · have := List.all_eq_true.1 h.2 _ ha
      exact opsBelowB_spec (by simpa using this)
    · have := List.all_eq_true.1 h.2 _ ha
      exact opsBelowB_spec (by simpa using this)
  | .tick _, _, _ => trivial
  | .base _, _, h | .block _, _, h => by simpa [withinB, Stmt.Within] using h

end Millipede.Lin
