module

public import Millipede.Target.SelRun
public import Millipede.RegAlloc.Lock
public import Millipede.Target.Budget
public import Millipede.Compile.LinearizeProof

@[expose] public section

/-!
# The simulation skeleton of instruction selection

The only part of the correctness of `select` that depends on the ISA is one Lin step: from
related states, the selected code takes the machine to a state related to the next Lin state.
An ISA supplies its relation and that lemma as a `SimPkg` with `SimPkg.Laws`, which has these
parts:

* `Match s m` relates a running Lin state to a machine state.
* `Init m` is what the loader must establish, which includes an empty world and the stack bound.
* `SpOk m` says the stack pointer is within the static bound.
* `counts` gives the number of machine instructions of each Lin step.
* `root` says that from an `Init` state Lin's root block is `main`'s block and does not wrap, and
  `nested` that the live blocks of a matched Lin state are nested in a stack below `2 ^ 64`, so
  `SimR.sep` gives separate blocks at every related state.
* `entry` says that from an `Init` state, `main`'s entry sequence of at least one instruction
  reaches a state related to `P.init S.start`, with `SpOk` throughout.
* `step` says that from related states a Lin step is matched by at most `counts.ins` machine
  steps, to related states or to halted states with equal worlds. A step takes no machine
  instruction only when `ticksAt` decreases, and `SpOk` holds on every intermediate state.

This module proves the parts that every run of the package shares: the measure of stuttering
steps `ticksAt`, the machine semantics `Mu` that counts its steps, and the potential `pot` of a
Lin state, out of which each Lin step pays for its machine instructions.

See doc/design/compiler.md.
-/

namespace Millipede.Sel

open Flat (Operand)

/-! ## Ticks -/

/-- The selection options that `compile` exposes. -/
structure Flags where
  /-- select a jump whose target the code reaches by falling through silent instructions as no
  code (`Compile.Options.jumps`) -/
  jumps : Bool := true
deriving DecidableEq, Repr

/-- Whether instruction `i` at position `p` is silent, given that `r` silent instructions follow
it. A `tick` and a move of a location to itself are silent, and so is a jump forward to a position
at most `r` past the next one, which falling through the silent instructions after it reaches. -/
def silentHead : Lin.Instr → Nat → Nat → Bool
  | .tick _, _, _ => true
  | .mov x (.slot y), _, _ => x == y
  | .jmp l, p, r => decide (p < l ∧ l ≤ p + 1 + r)
  | .jz _ l, p, r => decide (p < l ∧ l ≤ p + 1 + r)
  | .jcmp _ l, p, r => decide (p < l ∧ l ≤ p + 1 + r)
  | _, _, _ => false

/-- The number of silent instructions at the start of the code list `is`, which starts at position
`p` of its function. It is the measure of stuttering steps. -/
def tickPrefix : List Lin.Instr → Nat → Nat
  | [], _ => 0
  | i :: is, p => if silentHead i p (tickPrefix is (p + 1)) then tickPrefix is (p + 1) + 1 else 0

/-- Whether the instruction at position `p` of `code` is silent. -/
def silentAt (code : List Lin.Instr) (p : Nat) : Bool := 0 < tickPrefix (code.drop p) p

/-- Whether a jump at position `p` of `code` to `l` is silent: `l` lies after `p` and at most at the
end of the silent instructions after `p`, so that the code of position `p + 1` falls through to
the code of `l` when those instructions have none. -/
def jumpSilent (code : List Lin.Instr) (p l : Nat) : Bool :=
  decide (p < l ∧ l ≤ p + 1 + tickPrefix (code.drop (p + 1)) (p + 1))

/-- The number of consecutive silent instructions from the running position, each of which may
take no machine step. -/
def ticksAt (P : Lin.Prog) (s : Lin.State) : Nat :=
  match P.funs[s.fn]? with
  | some fn => tickPrefix (fn.code.drop s.pc) s.pc
  | none => 0

/-! `jumpSilent` computes the tick prefix after the jump, which takes time proportional to the rest
of the code, at every jump. Compiled selection and counting instead compute the tick prefixes of
every position of a function in one backward pass and read them from an array. -/

/-- The tick prefixes of the code list `is` starting at position `p`, at each of its positions and
at its end, so that entry `j` is `tickPrefix (is.drop j) (p + j)`. -/
def tickPrefixes : List Lin.Instr → Nat → List Nat
  | [], _ => [0]
  | i :: is, p =>
    let r := tickPrefixes is (p + 1)
    (if silentHead i p (r.headD 0) then r.headD 0 + 1 else 0) :: r

theorem tickPrefixes_get : ∀ (is : List Lin.Instr) (p j : Nat),
    (tickPrefixes is p)[j]?.getD 0 = tickPrefix (is.drop j) (p + j)
  | [], _, j => by cases j <;> simp [tickPrefixes, tickPrefix]
  | i :: is, p, 0 => by
    have := tickPrefixes_get is (p + 1) 0
    cases h : tickPrefixes is (p + 1) with
    | nil => simp [h] at this; simp [tickPrefixes, tickPrefix, h, ← this]
    | cons t r => simp [h] at this; simp [tickPrefixes, tickPrefix, h, this]
  | i :: is, p, j + 1 => by
    simp only [tickPrefixes, List.getElem?_cons_succ, List.drop_succ_cons, tickPrefixes_get is (p + 1) j]
    rw [show p + 1 + j = p + (j + 1) by omega]

/-- The tick prefixes of every function of `P`, by function and position. -/
def ticksOf (P : Lin.Prog) : Array (Array Nat) :=
  (P.funs.map fun fn => (tickPrefixes fn.code 0).toArray).toArray

/-- `jumpSilent` for a jump of function `i`, with the tick prefix read from the table `T`. -/
def jumpSilentAt (T : Array (Array Nat)) (i p l : Nat) : Bool :=
  decide (p < l ∧ l ≤ p + 1 + ((T[i]?).bind (·[p + 1]?)).getD 0)

theorem jumpSilentAt_eq {P : Lin.Prog} {i : Nat} {fn : Lin.Fn} (h : P.funs[i]? = some fn)
    (p l : Nat) : jumpSilentAt (ticksOf P) i p l = jumpSilent fn.code p l := by
  have := tickPrefixes_get fn.code 0 (p + 1)
  simp only [Nat.zero_add] at this
  simp [jumpSilentAt, ticksOf, h, jumpSilent, ← this]

/-- The target of a jump. -/
def jumpLabel : Lin.Instr → Option Nat
  | .jmp l | .jz _ l | .jcmp _ l => some l
  | _ => none

theorem pc_lt {fn : Lin.Fn} {pc : Nat} {ins : Lin.Instr} (h : fn.code[pc]? = some ins) :
    pc < fn.code.length := by
  rcases Nat.lt_or_ge pc fn.code.length with h' | h'
  · exact h'
  · simp [List.getElem?_eq_none h'] at h

/-- A `tick` decreases `ticksAt`. -/
theorem ticksAt_tick {P : Lin.Prog} {costModel : CostModel} {oracle : Oracle} {s : Lin.State} {fn : Lin.Fn}
    {t : Flat.Tick} (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some (.tick t)) :
    ticksAt P ((Lin.exec costModel oracle P fn (.tick t) s).getD s) < ticksAt P s := by
  have hd : fn.code.drop s.pc = .tick t :: fn.code.drop (s.pc + 1) := by
    rw [List.drop_eq_getElem_cons (pc_lt hi)]
    simp only [List.getElem?_eq_getElem (pc_lt hi), Option.some.injEq] at hi
    rw [hi]
  simp [ticksAt, Lin.exec, hf, hd, tickPrefix, silentHead]

/-- A move of a location to itself decreases `ticksAt`. -/
theorem ticksAt_self {P : Lin.Prog} {costModel : CostModel} {oracle : Oracle} {s : Lin.State} {fn : Lin.Fn}
    {x : Nat} (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some (.mov x (.slot x))) :
    ticksAt P ((Lin.exec costModel oracle P fn (.mov x (.slot x)) s).getD s) < ticksAt P s := by
  have hd : fn.code.drop s.pc = .mov x (.slot x) :: fn.code.drop (s.pc + 1) := by
    rw [List.drop_eq_getElem_cons (pc_lt hi)]
    simp only [List.getElem?_eq_getElem (pc_lt hi), Option.some.injEq] at hi
    rw [hi]
  simp [ticksAt, Lin.exec, hf, hd, tickPrefix, silentHead]

/-- The code from position `p` is the instruction there followed by the code from `p + 1`. -/
theorem drop_cons {code : List Lin.Instr} {p : Nat} {i : Lin.Instr} (h : code[p]? = some i) :
    code.drop p = i :: code.drop (p + 1) := by
  rw [List.drop_eq_getElem_cons (by
    rcases Nat.lt_or_ge p code.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h)]
  simp only [List.getElem?_eq_getElem (by
    rcases Nat.lt_or_ge p code.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h), Option.some.injEq] at h
  rw [h]

/-- Inside a run of `r` silent instructions from `p`, the run from `p + d` has `r - d` of them,
and each position before its end holds an instruction. -/
theorem tickPrefix_drop (code : List Lin.Instr) (p : Nat) :
    ∀ d, d ≤ tickPrefix (code.drop p) p →
      tickPrefix (code.drop (p + d)) (p + d) = tickPrefix (code.drop p) p - d ∧
      (d < tickPrefix (code.drop p) p → ∃ i, code[p + d]? = some i)
  | 0, _ => by
    refine ⟨by simp, fun h => ?_⟩
    cases hc : code[p]? with
    | some i => exact ⟨i, by simpa using hc⟩
    | none =>
      rw [List.drop_eq_nil_of_le (by simpa [List.getElem?_eq_none_iff] using hc)] at h
      simp [tickPrefix] at h
  | d + 1, hd => by
    obtain ⟨ih, hi⟩ := tickPrefix_drop code p d (by omega)
    obtain ⟨i, hc⟩ := hi (by omega)
    have hsplit := drop_cons hc
    have hpos : 0 < tickPrefix (code.drop (p + d)) (p + d) := by omega
    rw [hsplit] at hpos ih
    simp only [tickPrefix] at hpos ih
    by_cases hh : silentHead i (p + d) (tickPrefix (code.drop (p + d + 1)) (p + d + 1)) = true
    · simp only [hh, ite_true] at ih
      refine ⟨by rw [← Nat.add_assoc]; omega, fun h => ?_⟩
      cases hc' : code[p + (d + 1)]? with
      | some i' => exact ⟨i', rfl⟩
      | none =>
        rw [List.drop_eq_nil_of_le (by simpa [List.getElem?_eq_none_iff, Nat.add_assoc] using hc')] at ih
        simp [tickPrefix] at ih; omega
    · simp [hh] at hpos

/-- Instruction `i` is a jump to `l`: `jmp l`, `jz o l` or `jcmp cs l`. -/
abbrev IsJump (i : Lin.Instr) (l : Nat) : Prop :=
  i = .jmp l ∨ (∃ o, i = .jz o l) ∨ ∃ cs, i = .jcmp cs l

/-- A silent jump from `p` to `l` or to `p + 1` lands inside the run of silent instructions from
`p`, at a position with a smaller run. -/
theorem jumpSilent_lt {code : List Lin.Instr} {p l t : Nat} {i : Lin.Instr} (hc : code[p]? = some i)
    (hj : IsJump i l) (hs : jumpSilent code p l = true) (ht : t = l ∨ t = p + 1) :
    p < t ∧ t ≤ p + tickPrefix (code.drop p) p ∧
      tickPrefix (code.drop t) t < tickPrefix (code.drop p) p := by
  simp only [jumpSilent, decide_eq_true_eq] at hs
  have hr : tickPrefix (code.drop p) p = tickPrefix (code.drop (p + 1)) (p + 1) + 1 := by
    rw [drop_cons hc]
    rcases hj with rfl | ⟨o, rfl⟩ | ⟨cs, rfl⟩ <;> simp [tickPrefix, silentHead, hs]
  obtain ⟨e, -⟩ := tickPrefix_drop code p (t - p) (by omega)
  rw [show p + (t - p) = t by omega] at e
  omega
theorem step_fetch_inv {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s s' : Lin.State}
    {fn : Lin.Fn} (hh : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hs : Lin.step costModel P oracle s = some s') :
    ∃ ins, fn.code[s.pc]? = some ins ∧ ins.memOk s.blocks s.frame = true ∧
      Lin.exec costModel oracle P fn ins s = some s' := by
  simp only [Lin.step, hh, Bool.false_eq_true, ite_false, hf] at hs
  cases hi : fn.code[s.pc]? with
  | none => rw [hi] at hs; cases hs
  | some ins =>
    rw [hi] at hs
    cases h : ins.memOk s.blocks s.frame
    · simp [h] at hs
    · simp only [h, ite_true] at hs; exact ⟨ins, rfl, h, hs⟩

/-! ## The package -/

variable {A : Asm.Arch} {abi : Abi A.isa}

/-- What an ISA supplies about its selected code for the Lin program `P`: the relation, the
loader's start states, the stack bound and the instruction counts. -/
structure SimPkg (abi : Abi A.isa) (P : Lin.Prog) where
  /-- The relation of a Lin state to a machine state and its clock, in the run under a world
  oracle from a machine start state. -/
  Match : Oracle → MState A.isa.Regs → Lin.State → (M abi).State → Prop
  Init : MState A.isa.Regs → Prop
  SpOk : MState A.isa.Regs → Prop
  counts : Counts
  /-- The oracles under which the selected code runs as Lin does. -/
  Q : Oracle → Prop := fun _ => True
  /-- Lin's start for the run under a world oracle from a machine start state. -/
  start : Oracle → MState A.isa.Regs → Start := fun _ _ => ⟨StackOracle.zero, fun _ => 0, ⟨0, P.mainData, 0⟩⟩


/-! ## The forward simulation -/

variable (abi) in
/-- The machine without its instruction counter. -/
abbrev Mu : Sem where
  State := (M abi).State
  step := (M abi).step
  events := (M abi).events
  clock _ := 0

theorem Mu_run (oracle : Oracle) : ∀ (n : Nat) (t : (M abi).State), (Mu abi).run oracle t n = (M abi).run oracle t n
  | 0, _ => rfl
  | n + 1, t => by
    show ((M abi).step oracle t).bind (fun s' => (Mu abi).run oracle s' n) =
      ((M abi).step oracle t).bind (fun s' => (M abi).run oracle s' n)
    congr 1; funext t'; exact Mu_run oracle n t'

variable {P : Lin.Prog} (S : SimPkg abi P)


variable {S}

/-- A Lin step that halts a running state keeps its blocks, because only `ext` changes the world
and it leaves the blocks alone. -/
theorem _root_.Millipede.Lin.step_halt_blocks {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle}
    {s s' : Lin.State} (h : Lin.step costModel P oracle s = some s') (hh : s.world.halted = false)
    (hh' : s'.world.halted = true) : s'.blocks = s.blocks := by
  -- every instruction keeps the blocks or the world
  have key : ∀ fn i, Lin.exec costModel oracle P fn i s = some s' →
      s'.blocks = s.blocks ∨ s'.world = s.world := by
    intro fn i he
    cases i <;> simp only [Lin.exec] at he <;> (try split at he) <;> (try split at he) <;>
      (try cases he) <;> simp
  simp only [Lin.step, hh, Bool.false_eq_true, ↓reduceIte] at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rcases key _ _ h with e | e
    · exact e
    · rw [e, hh] at hh'; cases hh'
  · cases h


theorem Mu_mono (hl : A.isa.Laws) : (Mu abi).Mono where
  events oracle s s' h := (M_mono abi hl).events oracle s s' h
  clock _ _ _ _ := Nat.le_refl _

theorem Mu_traceAt (oracle : Oracle) (t : (M abi).State) (n : Nat) :
    (Mu abi).traceAt oracle t n = (M abi).traceAt oracle t n := by
  unfold Sem.traceAt
  have h := Mu_run (abi := abi) oracle n t
  revert h
  generalize (Mu abi).run oracle t n = x
  intro h
  subst h
  cases (M abi).run oracle t n <;> rfl


/-! ## The stack bound on every machine state -/


/-! ## Instructions per reactor step -/

theorem codeOk_spec {C : Counts} {costModel : CostModel} {P : Lin.Prog} {N : Cert} {i : Nat} {fn : Lin.Fn} :
    ∀ (code : List Lin.Instr) (pc0 : Nat), codeOk (C.ins P) (RegAlloc.retLen P) costModel N i fn pc0 code = true →
      ∀ k ins, code[k]? = some ins → ∀ v, N i (pc0 + k) = some v →
        instrOk (C.ins P) (RegAlloc.retLen P) costModel N i (pc0 + k) fn v ins = true
  | [], _, _, k, ins, h, _, _ => by simp at h
  | ins' :: rest, pc0, h, k, ins, hk, v, hv => by
    simp only [codeOk, Bool.and_eq_true] at h
    cases k with
    | zero => grind
    | succ k =>
      have := codeOk_spec rest (pc0 + 1) h.2 k ins (by simpa using hk) v (by grind)
      grind

theorem funsOk_spec {C : Counts} {costModel : CostModel} {P : Lin.Prog} {N : Cert} :
    ∀ (fs : List Lin.Fn) (i0 : Nat), funsOk (C.ins P) (RegAlloc.retLen P) costModel N i0 fs = true →
      ∀ k fn, fs[k]? = some fn → codeOk (C.ins P) (RegAlloc.retLen P) costModel N (i0 + k) fn 0 fn.code = true
  | [], _, _, k, fn, hk => by simp at hk
  | f :: fs, i0, h, k, fn, hk => by
    simp only [funsOk, Bool.and_eq_true] at h
    cases k with
    | zero => grind
    | succ k => have := funsOk_spec fs (i0 + 1) h.2 k fn (by simpa using hk); grind

/-- When the local checks of every function pass, every certified position passes its local
check. -/
theorem funsOk_local {C : Counts} {costModel : CostModel} {P : Lin.Prog} {N : Cert}
    (h : funsOk (C.ins P) (RegAlloc.retLen P) costModel N 0 P.funs = true) :
    ∀ i fn, P.funs[i]? = some fn → ∀ pc ins, fn.code[pc]? = some ins → ∀ v, N i pc = some v →
      instrOk (C.ins P) (RegAlloc.retLen P) costModel N i pc fn v ins = true := by
  intro i fn hf pc ins hi v hv
  have h1 := funsOk_spec P.funs 0 h i fn hf
  rw [Nat.zero_add] at h1
  have := codeOk_spec fn.code 0 h1 pc ins hi v (by rw [Nat.zero_add]; exact hv)
  rwa [Nat.zero_add] at this


section Pot
variable (P : Lin.Prog) (N : Cert)

/-- The potential of the suspended activations `st`, the topmost of which called function `g`.
Each activation contributes the certificate of its return position and the result stores that
run after the return. -/
def stackPot : Nat → List Lin.Act → Int
  | _, [] => 0
  | g, a :: st => (RegAlloc.retLen P g : Int) + (N a.fn a.pc).getD 0 + stackPot a.fn st

/-- Every suspended activation's return position is certified, and its share of the potential
is not negative. -/
def StackOk : Nat → List Lin.Act → Prop
  | _, [] => True
  | g, a :: st => (∃ v, N a.fn a.pc = some v ∧ 0 ≤ (RegAlloc.retLen P g : Int) + v) ∧ StackOk a.fn st

/-- The potential of a Lin state. -/
def pot (s : Lin.State) : Int := (N s.fn s.pc).getD 0 + stackPot P N s.fn s.stack

/-- The state's position and all return positions are certified. -/
def PotOk (s : Lin.State) : Prop := (N s.fn s.pc).isSome ∧ StackOk P N s.fn s.stack

end Pot

theorem stackPot_nonneg {P : Lin.Prog} {N : Cert} :
    ∀ (g : Nat) (st : List Lin.Act), StackOk P N g st → 0 ≤ stackPot P N g st
  | _, [], _ => by simp [stackPot]
  | g, a :: st, ⟨⟨v, hv, hle⟩, h⟩ => by
    have := stackPot_nonneg a.fn st h
    simp only [stackPot, hv, Option.getD_some]
    omega

theorem pot_eq {P : Lin.Prog} {N : Cert} {s : Lin.State} {v : Int} (hv : N s.fn s.pc = some v) :
    pot P N s = v + stackPot P N s.fn s.stack := by
  simp [pot, hv]

/-- One Lin step pays for its machine instructions out of the potential and the advance of the
Lin clock, using only the local checks of the functions. A step that halts the world, such as an
`exit`, needs no potential afterwards. -/
theorem pot_step {C : Counts} {costModel : CostModel} {P : Lin.Prog} {N : Cert}
    (hb : funsOk (C.ins P) (RegAlloc.retLen P) costModel N 0 P.funs = true) {oracle : Oracle} {s s' : Lin.State} {fn : Lin.Fn}
    {ins : Lin.Instr} (hh : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some ins) (hp : PotOk P N s)
    (hs : Lin.exec costModel oracle P fn ins s = some s') :
    (s'.world.halted = true → (C.ins P s.fn s.pc fn ins : Int) + s.clock ≤ pot P N s + s'.clock) ∧
    (s'.world.halted = false → PotOk P N s' ∧
      (C.ins P s.fn s.pc fn ins : Int) + pot P N s' + s.clock ≤ pot P N s + s'.clock) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
  have hok := funsOk_local hb s.fn fn hf s.pc ins hi v hv
  have := stackPot_nonneg s.fn s.stack hp.2
  have hrl : RegAlloc.retLen P s.fn = fn.ret.length := by simp [RegAlloc.retLen, hf]
  cases ins
  case jz o l =>
    cases o <;> grind [Lin.exec, pot, stackPot, PotOk, instrOk, succOk, Operand.eval]
  case ext sym nr x args _ =>
    have := Flat.extRun_halted oracle sym nr args s.frame s.mem hh
    cases nr <;> grind [Lin.exec, pot, stackPot, PotOk, StackOk, instrOk, RegAlloc.retLen, succOk]
  all_goals grind [Lin.exec, pot, stackPot, PotOk, StackOk, instrOk, RegAlloc.retLen, succOk]

section Rc
variable {N : Cert}

variable (S N) in
/-- Running states related by `Match` with potential `q`, or halted states with equal worlds and
potential 0. -/
def RcRun (oracle : Oracle) (m₀ : MState A.isa.Regs) (s : Lin.State) (t : (M abi).State) (q : Int) : Prop :=
  (S.Match oracle m₀ s t ∧ PotOk P N s ∧ q = pot P N s) ∨
    (s.world.halted = true ∧ t.1.world = s.world ∧ q = 0)

variable (S N) in


/-- Inversion for a run of `n + 1` steps: a first step, then `n`. -/
theorem _root_.Millipede.Sem.run_succ_some {S : Sem} {oracle : Oracle} {s s' : S.State} {n : Nat}
    (h : S.run oracle s (n + 1) = some s') : ∃ s₁, S.step oracle s = some s₁ ∧ S.run oracle s₁ n = some s' := by
  rw [Sem.run_succ] at h
  cases hs : S.step oracle s <;> simp_all


end Rc

end Millipede.Sel
