module

public import Millipede.Target.SelRun
public import Millipede.RegAlloc.Lock
public import Millipede.Target.Budget
public import Millipede.Compile.LinearizeProof
public import Millipede.Compile.LowerStack
public import Millipede.Compile.LinearizeLower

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
* `entry` says that from an `Init` state, `main`'s entry sequence of at least one instruction
  reaches a state related to `P.init S.start`, with `SpOk` throughout.
* `step` says that from related states a Lin step is matched by at most `counts.ins` machine
  steps, to related states or to halted states with equal worlds. A step takes no machine
  instruction only when `ticksAt` decreases, and `SpOk` holds on every intermediate state.

Everything else is proved here once for every ISA. `selectSim` makes `select` a forward
simulation of Lin by the machine without its clock, and `select_sound` and `select_stack` follow:
when Lin never gets stuck, neither does the machine, the traces are equal, and every state the
machine reaches satisfies `SpOk`. The cost argument gives each Lin state a potential `pot` and
shows that each Lin step pays for its machine instructions out of it. Composed with the lowering,
`select_lower_sound` and `select_lower_cost` state these results from the source program.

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
theorem ticksAt_tick {P : Lin.Prog} {costModel : CostModel} {D : UInt64} {oracle : Oracle} {s : Lin.State} {fn : Lin.Fn}
    {t : Flat.Tick} (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some (.tick t)) :
    ticksAt P ((Lin.exec costModel D oracle P fn (.tick t) s).getD s) < ticksAt P s := by
  have hd : fn.code.drop s.pc = .tick t :: fn.code.drop (s.pc + 1) := by
    rw [List.drop_eq_getElem_cons (pc_lt hi)]
    simp only [List.getElem?_eq_getElem (pc_lt hi), Option.some.injEq] at hi
    rw [hi]
  simp [ticksAt, Lin.exec, hf, hd, tickPrefix, silentHead]

/-- A move of a location to itself decreases `ticksAt`. -/
theorem ticksAt_self {P : Lin.Prog} {costModel : CostModel} {D : UInt64} {oracle : Oracle} {s : Lin.State} {fn : Lin.Fn}
    {x : Nat} (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some (.mov x (.slot x))) :
    ticksAt P ((Lin.exec costModel D oracle P fn (.mov x (.slot x)) s).getD s) < ticksAt P s := by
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
theorem step_fetch_inv {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle} {s s' : Lin.State}
    {fn : Lin.Fn} (hh : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hs : Lin.step costModel D P oracle s = some s') :
    ∃ ins, fn.code[s.pc]? = some ins ∧ ins.memOk s.blocks s.frame = true ∧
      Lin.exec costModel D oracle P fn ins s = some s' := by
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
  /-- The address at which Lin's data region starts. -/
  D : UInt64 := 0
  /-- The oracles under which the selected code runs as Lin does. -/
  Q : Oracle → Prop := fun _ => True
  /-- Lin's start for the run under a world oracle from a machine start state. -/
  start : Oracle → MState A.isa.Regs → Start := fun _ _ => ⟨StackOracle.zero, fun _ => 0, ⟨D, P.mem, D⟩⟩

/-- The laws of a `SimPkg`. -/
structure SimPkg.Laws {P : Lin.Prog} (S : SimPkg abi P) : Prop where
  run : ∀ oracle m₀ s t, S.Match oracle m₀ s t → s.world.halted = false ∧ t.1.world = s.world
  init_world : ∀ m, S.Init m → m.world = World.init
  init_sp : ∀ m, S.Init m → S.SpOk m
  /-- Lin's start has its root block at the data region `[D, D + P.mem)` -/
  root : ∀ oracle m₀, (S.start oracle m₀).root.base = S.D ∧ (S.start oracle m₀).root.size = P.mem
  entry : ∀ oracle m₀, S.Init m₀ → ∃ m₁, (M abi).run oracle (m₀, 0) (S.counts.entry P) =
      some (m₁, S.counts.entry P) ∧ S.Match oracle m₀ (P.init (S.start oracle m₀)) (m₁, S.counts.entry P) ∧
      RunAll abi oracle S.SpOk (m₀, 0) (S.counts.entry P)
  step : ∀ oracle m₀ costModel s s' m c, S.Q oracle → S.Match oracle m₀ s (m, c) →
    Lin.step costModel S.D P oracle s = some s' →
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      (S.Match oracle m₀ s' (m', c + n) ∨ (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle S.SpOk (m, c) n ∧
      ∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins → n ≤ S.counts.ins P s.fn s.pc fn ins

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

/-- The simulation relation holds between running states related by `Match`, with the index
counting the silent instructions ahead, between halted states with equal worlds, and at the
start, where the machine at its start state `m₀` has `main`'s entry sequence still to run before
Lin's start and the index exceeds the start's, so that an empty entry sequence still makes
progress. The run is under the world oracle `oracle`. -/
def SimR (oracle : Oracle) (m₀ : MState A.isa.Regs) (i : Nat) (s : Lin.State) (t : (Mu abi).State) : Prop :=
  (S.Match oracle m₀ s t ∧ i = ticksAt P s) ∨ (s.world.halted = true ∧ t.1.world = s.world) ∨
    (s = P.init (S.start oracle m₀) ∧ t = (m₀, 0) ∧ S.Init m₀ ∧ ticksAt P (P.init (S.start oracle m₀)) < i)

variable {S}

/-- `select` is a forward simulation of Lin by the machine without its instruction counter. -/
def selectSim (hS : S.Laws) (oracle : Oracle) (m₀ : MState A.isa.Regs) (hQ : S.Q oracle) (costModel : CostModel) :
    FwdSim (Lin.sem costModel S.D P) (Mu abi) oracle where
  Idx := Nat
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  R := SimR S oracle m₀
  factor := 0
  events_eq := by
    intro i s t h
    rcases h with ⟨hM, _⟩ | ⟨_, hw⟩ | ⟨rfl, rfl, hI, -⟩
    · show s.world.events = t.1.world.events; rw [(hS.run _ _ _ _ hM).2]
    · show s.world.events = t.1.world.events; rw [hw]
    · show (P.init (S.start oracle m₀)).world.events = m₀.world.events; rw [hS.init_world _ hI]; rfl
  step := by
    intro i s t s' hR hs
    change Lin.step costModel S.D P oracle s = some s' at hs
    obtain ⟨m, c⟩ := t
    rcases hR with ⟨hM, hi⟩ | ⟨hh, hw⟩ | ⟨rfl, ht, hI, hi⟩
    · obtain ⟨n, m', hrun, hout, hn, -, -⟩ := hS.step oracle m₀ costModel s s' m c hQ hM hs
      refine ⟨ticksAt P s', (m', c + n), n, (Mu_run oracle n (m, c)).trans hrun, ?_, ?_, by simp⟩
      · rcases hout with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr (Or.inl h)
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact Or.inr (hi ▸ hn h0)
        · exact Or.inl h0
    · have hs' : s' = s := by
        rw [show Lin.step costModel S.D P oracle s = some s from Lin.step_halted costModel S.D P oracle s hh] at hs
        exact (Option.some.inj hs).symm
      subst hs'
      have hm : (M abi).step oracle (m, c) = some (m, c) :=
        M_step_halted abi (by show m.world.halted = true; rw [hw]; exact hh)
      exact ⟨i, (m, c), 1, (Mu_run oracle 1 (m, c)).trans (Sem.run_one hm),
        Or.inr (Or.inl ⟨hh, hw⟩), Or.inl Nat.one_pos, by simp⟩
    · cases ht
      obtain ⟨m₁, hst, hM, -⟩ := hS.entry oracle m₀ hI
      obtain ⟨n, m', hrun, hout, hn, -, -⟩ := hS.step oracle m₀ costModel _ s' m₁ _ hQ hM hs
      refine ⟨ticksAt P s', (m', (S.counts.entry P) + n), (S.counts.entry P) + n, ?_, ?_,
        ?_, by simp⟩
      · refine (Mu_run oracle _ (m₀, 0)).trans ?_
        rw [Sem.run_add_of hst]
        exact hrun
      · rcases hout with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr (Or.inl h)
      · by_cases h0 : S.counts.entry P + n = 0
        · exact Or.inr (Nat.lt_trans (hn (by omega)) hi)
        · exact Or.inl (by omega)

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

/-- When the Lin program never gets stuck, the machine started from an `Init` state never gets
stuck either and produces the same trace. -/
theorem select_sound (hl : A.isa.Laws) (hS : S.Laws) (oracle : Oracle) (hQ : S.Q oracle) (costModel : CostModel)
    {m₀ : MState A.isa.Regs} (hI : S.Init m₀)
    (hs : (Lin.sem costModel S.D P).NeverStuck oracle (P.init (S.start oracle m₀))) :
    (M abi).NeverStuck oracle (m₀, 0) ∧
      TraceEq ((Lin.sem costModel S.D P).traceAt oracle (P.init (S.start oracle m₀)))
        ((M abi).traceAt oracle (m₀, 0)) := by
  have hR : (selectSim hS oracle m₀ hQ costModel).R (ticksAt P (P.init (S.start oracle m₀)) + 1)
      (P.init (S.start oracle m₀)) ((m₀, 0) : (Mu abi).State) :=
    show SimR S oracle m₀ _ _ (m₀, 0) from Or.inr (Or.inr ⟨rfl, rfl, hI, Nat.lt_succ_self _⟩)
  refine ⟨fun n => ?_, ?_⟩
  · have := (selectSim hS oracle m₀ hQ costModel).neverStuck hR hs n
    exact (Mu_run oracle n (m₀, 0)) ▸ this
  · have := (selectSim hS oracle m₀ hQ costModel).traceEq (Mu_mono hl) hR hs
    have e : (Mu abi).traceAt oracle ((m₀, 0) : (M abi).State) = (M abi).traceAt oracle ((m₀, 0) : (M abi).State) :=
      funext fun n => Mu_traceAt oracle _ n
    exact e ▸ this

/-! ## The stack bound on every machine state -/

/-- From a reachable Lin state related to the machine state, or from a halted machine state
within the bound, every machine state the run reaches satisfies `SpOk`. The proof is by strong
induction on the number of machine steps, and inside it on `ticksAt`, because a silent
instruction may take no machine step. -/
theorem spOk_run (hS : S.Laws) {oracle : Oracle} {m₀ : MState A.isa.Regs} (hQ : S.Q oracle)
    {costModel : CostModel} (hns : (Lin.sem costModel S.D P).NeverStuck oracle (P.init (S.start oracle m₀))) :
    ∀ (k T r : Nat) (s : Lin.State) (t : (M abi).State), ticksAt P s ≤ T →
      (Lin.sem costModel S.D P).run oracle (P.init (S.start oracle m₀)) r = some s →
      (S.Match oracle m₀ s t ∨ (t.1.world.halted = true ∧ S.SpOk t.1)) →
      ∀ t', (M abi).run oracle t k = some t' → S.SpOk t'.1 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro T
  induction T using Nat.strongRecOn with
  | _ T ihT =>
  intro r s t hT hr hG t' ht
  rcases hG with hM | ⟨hh, hb⟩
  · obtain ⟨m, c⟩ := t
    have hstep : ∃ s', Lin.step costModel S.D P oracle s = some s' := by
      have h1 := hns (r + 1)
      rw [Sem.run_add_of hr 1] at h1
      cases h2 : Lin.step costModel S.D P oracle s with
      | none =>
        have h3 : (Lin.sem costModel S.D P).run oracle s 1 = none := by
          rw [Sem.run_succ]; show (Lin.step costModel S.D P oracle s).bind _ = none; rw [h2]; rfl
        rw [h3] at h1; cases h1
      | some s' => exact ⟨s', rfl⟩
    obtain ⟨s', hs⟩ := hstep
    obtain ⟨n, m', hrun, hout, hn, hall, -⟩ := hS.step oracle m₀ costModel s s' m c hQ hM hs
    by_cases hkn : k ≤ n
    · exact hall k hkn t' ht
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hkn)
      rw [Sem.run_add_of hrun] at ht
      have hr' : (Lin.sem costModel S.D P).run oracle (P.init (S.start oracle m₀)) (r + 1) = some s' := by
        rw [Sem.run_add_of hr 1]; exact Sem.run_one (S := Lin.sem costModel S.D P) hs
      have hG' : S.Match oracle m₀ s' (m', c + n) ∨
          ((m', c + n).1.world.halted = true ∧ S.SpOk (m', c + n).1) := by
        rcases hout with h | ⟨hh, hw⟩
        · exact Or.inl h
        · exact Or.inr ⟨by show m'.world.halted = true; rw [hw]; exact hh,
            hall n (Nat.le_refl _) _ hrun⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · have hlt := hn h0
        subst h0
        exact ihT (ticksAt P s') (by omega) (r + 1) s' _ (Nat.le_refl _) hr' hG' t'
          (by rw [Nat.zero_add]; exact ht)
      · exact ihk d (by omega) (ticksAt P s') (r + 1) s' _ (Nat.le_refl _) hr' hG' t' ht
  · rw [M_run_halted abi hh k] at ht
    cases ht; exact hb

/-- When the Lin program never gets stuck, every state the machine reaches from an `Init` state
satisfies `SpOk`, including the states inside call and return sequences. -/
theorem select_stack (hS : S.Laws) {m₀ : MState A.isa.Regs} (hI : S.Init m₀) (oracle : Oracle) (hQ : S.Q oracle)
    (costModel : CostModel) (hns : (Lin.sem costModel S.D P).NeverStuck oracle (P.init (S.start oracle m₀)))
    (n : Nat) (t : (M abi).State) (h : (M abi).run oracle (m₀, 0) n = some t) : S.SpOk t.1 := by
  obtain ⟨m₁, hst, hM, hall⟩ := hS.entry oracle m₀ hI
  by_cases hn : n ≤ (S.counts.entry P)
  · exact hall n hn t h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn)
    rw [Sem.run_add_of hst] at h
    exact spOk_run hS hQ hns d _ 0 (P.init (S.start oracle m₀)) _ (Nat.le_refl _) rfl (Or.inl hM) t h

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

/-- The budget check passes the local checks of every function. -/
theorem budgetOk_funs {C : Counts} {costModel : CostModel} {P : Lin.Prog} {N : Cert}
    (h : budgetOk C costModel P N = true) : funsOk (C.ins P) (RegAlloc.retLen P) costModel N 0 P.funs = true := by
  simp only [budgetOk, Bool.and_eq_true] at h
  exact h.2

/-- When `budgetOk` holds, `main`'s first position has a certified potential `v ≤ -entry`, and
every certified position passes its local check. -/
theorem budgetOk_spec {C : Counts} {costModel : CostModel} {P : Lin.Prog} {N : Cert}
    (h : budgetOk C costModel P N = true) :
    (∃ v, N P.main 0 = some v ∧ (C.entry P : Int) + v ≤ 0) ∧
      ∀ i fn, P.funs[i]? = some fn → ∀ pc ins, fn.code[pc]? = some ins → ∀ v, N i pc = some v →
        instrOk (C.ins P) (RegAlloc.retLen P) costModel N i pc fn v ins = true := by
  simp only [budgetOk, Bool.and_eq_true] at h
  refine ⟨?_, funsOk_local h.2⟩
  have h1 := h.1
  split at h1
  · rename_i v hv; exact ⟨v, hv, by simpa using h1⟩
  · cases h1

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
theorem pot_step {C : Counts} {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {N : Cert}
    (hb : funsOk (C.ins P) (RegAlloc.retLen P) costModel N 0 P.funs = true) {oracle : Oracle} {s s' : Lin.State} {fn : Lin.Fn}
    {ins : Lin.Instr} (hh : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some ins) (hp : PotOk P N s)
    (hs : Lin.exec costModel D oracle P fn ins s = some s') :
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
/-- `RcRun`, or the start, where the Lin state is Lin's start and the machine is at its start state
`m₀`, which satisfies `Init`, with the entry sequence still to run, at potential `entry` plus the
start's potential. -/
def Rc (oracle : Oracle) (m₀ : MState A.isa.Regs) (s : Lin.State) (t : (M abi).State) (q : Int) : Prop :=
  RcRun S N oracle m₀ s t q ∨
    (s = P.init (S.start oracle m₀) ∧ t = (m₀, 0) ∧ S.Init m₀ ∧ PotOk P N s ∧ q = (S.counts.entry P) + pot P N s)

/-- Related states have the same world. -/
theorem Rc.world (hS : S.Laws) {oracle : Oracle} {m₀ : MState A.isa.Regs} {s : Lin.State} {t : (M abi).State} {q : Int}
    (h : Rc S N oracle m₀ s t q) : t.1.world = s.world := by
  rcases h with (⟨hM, _⟩ | ⟨_, hw, _⟩) | ⟨rfl, rfl, hI, _⟩
  · exact (hS.run _ _ _ _ hM).2
  · exact hw
  · exact hS.init_world _ hI

/-- A Lin step from states related by `Match`, matched by machine steps as the law
`SimPkg.Laws.step` states, keeps the states related with their potential, and the machine clock
plus the potential grows by at most the advance of the Lin clock. When the machine runs no
instruction, the step brings the next tick closer. -/
theorem rc_match_of {costModel : CostModel}
    (hrun : ∀ oracle m₀ s t, S.Match oracle m₀ s t → s.world.halted = false ∧ t.1.world = s.world)
    (hb : funsOk (S.counts.ins P) (RegAlloc.retLen P) costModel N 0 P.funs = true)
    {oracle : Oracle} {m₀ : MState A.isa.Regs} {s s' : Lin.State} {m : MState A.isa.Regs} (hM : S.Match oracle m₀ s (m, c)) (hp : PotOk P N s)
    (hs : Lin.step costModel S.D P oracle s = some s')
    (hstep : ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      (S.Match oracle m₀ s' (m', c + n) ∨ (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle S.SpOk (m, c) n ∧
      ∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins → n ≤ S.counts.ins P s.fn s.pc fn ins) :
    ∃ n t' q', (M abi).run oracle (m, c) n = some t' ∧ RcRun S N oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ c + pot P N s + s'.clock ∧ RunAll abi oracle S.SpOk (m, c) n ∧
      (n = 0 → ticksAt P s' < ticksAt P s) := by
  obtain ⟨n, m', hrun', hout, hn0, hall, hcnt⟩ := hstep
  have hh := (hrun _ _ _ _ hM).1
  obtain ⟨fn, hf⟩ : ∃ fn, P.funs[s.fn]? = some fn := by
    cases h : P.funs[s.fn]? with
    | none => simp [Lin.step, hh, h] at hs
    | some fn => exact ⟨fn, rfl⟩
  obtain ⟨ins, hi, -, he⟩ := step_fetch_inv hh hf hs
  have hn := hcnt fn ins hf hi
  obtain ⟨hhalt, hrunning⟩ := pot_step hb hh hf hi hp he
  rcases hout with hM' | ⟨hh', hw'⟩
  · obtain ⟨hp', hle⟩ := hrunning (hrun _ _ _ _ hM').1
    refine ⟨n, (m', c + n), pot P N s', hrun', Or.inl ⟨hM', hp', rfl⟩, ?_, hall, hn0⟩
    have : (n : Int) ≤ S.counts.ins P s.fn s.pc fn ins := by exact_mod_cast hn
    push_cast; omega
  · have hle := hhalt hh'
    refine ⟨n, (m', c + n), 0, hrun', Or.inr ⟨hh', hw', rfl⟩, ?_, hall, hn0⟩
    have : (n : Int) ≤ S.counts.ins P s.fn s.pc fn ins := by exact_mod_cast hn
    push_cast; omega

/-- A Lin step from states related by `Match` is matched by machine steps, and the machine clock
plus the potential grows by at most the advance of the Lin clock. -/
theorem rc_match {costModel : CostModel} (hS : S.Laws) (hb : budgetOk S.counts costModel P N = true)
    {oracle : Oracle} {m₀ : MState A.isa.Regs} (hQ : S.Q oracle) {s s' : Lin.State} {m : MState A.isa.Regs} (hM : S.Match oracle m₀ s (m, c)) (hp : PotOk P N s)
    (hs : Lin.step costModel S.D P oracle s = some s') :
    ∃ n t' q', (M abi).run oracle (m, c) n = some t' ∧ RcRun S N oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ c + pot P N s + s'.clock ∧ RunAll abi oracle S.SpOk (m, c) n :=
  let ⟨n, t', q', h1, h2, h3, h4, _⟩ :=
    rc_match_of hS.run (budgetOk_funs hb) hM hp hs (hS.step oracle m₀ costModel s s' m c hQ hM hs)
  ⟨n, t', q', h1, h2, h3, h4⟩

/-- The counted step of `rc_match`, from any states related by `Rc`. -/
theorem rc_step {costModel : CostModel} (hS : S.Laws) (hb : budgetOk S.counts costModel P N = true)
    {oracle : Oracle} {m₀ : MState A.isa.Regs} (hQ : S.Q oracle) {s s' : Lin.State} {t : (M abi).State} {q : Int} (hR : Rc S N oracle m₀ s t q)
    (hs : Lin.step costModel S.D P oracle s = some s') :
    ∃ n t' q', (M abi).run oracle t n = some t' ∧ RcRun S N oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock := by
  obtain ⟨m, c⟩ := t
  rcases hR with (⟨hM, hp, rfl⟩ | ⟨hh, hw, rfl⟩) | ⟨rfl, ht, hI, hp, rfl⟩
  · obtain ⟨n, t', q', h1, h2, h3, -⟩ := rc_match hS hb hQ hM hp hs
    exact ⟨n, t', q', h1, h2, h3⟩
  · have hs' : s' = s := by
      rw [Lin.step_halted costModel S.D P oracle s hh] at hs; exact (Option.some.inj hs).symm
    subst hs'
    have hm : (M abi).step oracle (m, c) = some (m, c) :=
      M_step_halted abi (by show m.world.halted = true; rw [hw]; exact hh)
    exact ⟨1, (m, c), 0, Sem.run_one hm, Or.inr ⟨hh, hw, rfl⟩, by simp⟩
  · cases ht
    obtain ⟨m₁, hst, hM, -⟩ := hS.entry oracle m₀ hI
    obtain ⟨n, t', q', hrun, hR', hle, -⟩ := rc_match hS hb hQ hM hp hs
    refine ⟨(S.counts.entry P) + n, t', q', ?_, hR', ?_⟩
    · rw [Sem.run_add_of hst]; exact hrun
    · push_cast at hle ⊢; omega

/-- Inversion for a run of `n + 1` steps: a first step, then `n`. -/
theorem _root_.Millipede.Sem.run_succ_some {S : Sem} {oracle : Oracle} {s s' : S.State} {n : Nat}
    (h : S.run oracle s (n + 1) = some s') : ∃ s₁, S.step oracle s = some s₁ ∧ S.run oracle s₁ n = some s' := by
  rw [Sem.run_succ] at h
  cases hs : S.step oracle s <;> simp_all

/-- `d` Lin steps from related states are matched by machine steps to related states, and the
machine clock plus the potential grows by at most the advance of the Lin clock. -/
theorem rc_run {costModel : CostModel} (hS : S.Laws) (hb : budgetOk S.counts costModel P N = true)
    {oracle : Oracle} {m₀ : MState A.isa.Regs} (hQ : S.Q oracle) :
    ∀ (d : Nat) {s s' : Lin.State} {t : (M abi).State} {q : Int}, Rc S N oracle m₀ s t q →
      (Lin.sem costModel S.D P).run oracle s d = some s' →
      ∃ e t' q', (M abi).run oracle t e = some t' ∧ Rc S N oracle m₀ s' t' q' ∧
        (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
        (d = 0 → q' = q) ∧ (0 < d → RcRun S N oracle m₀ s' t' q')
  | 0, s, s', t, q, hR, h => by
    cases h
    exact ⟨0, t, q, rfl, hR, by omega, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | d + 1, s, s', t, q, hR, h => by
    obtain ⟨s₁, hs, h⟩ := Sem.run_succ_some h
    obtain ⟨n, t₁, q₁, hrun₁, hR₁, hle₁⟩ := rc_step hS hb hQ hR hs
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; cases h
      exact ⟨n, t₁, q₁, hrun₁, Or.inl hR₁, hle₁, fun h => absurd h (Nat.succ_ne_zero 0),
        fun _ => hR₁⟩
    obtain ⟨e, t', q', hrun', hR', hle', -, hlast⟩ := rc_run hS hb hQ d (Or.inl hR₁) h
    exact ⟨n + e, t', q', by rw [Sem.run_add_of hrun₁]; exact hrun', hR', by omega,
      fun h => absurd h (Nat.succ_ne_zero d), fun _ => hlast hd⟩

/-- `d` Lin steps from states related by `RcRun` are matched by machine steps to related states,
every machine state of the run satisfies `SpOk` when the first does, and the machine clock plus
the potential grows by at most the advance of the Lin clock. -/
theorem rcRun_all {costModel : CostModel} (hS : S.Laws) (hb : budgetOk S.counts costModel P N = true)
    {oracle : Oracle} {m₀ : MState A.isa.Regs} (hQ : S.Q oracle) :
    ∀ (d : Nat) {s s' : Lin.State} {t : (M abi).State} {q : Int}, RcRun S N oracle m₀ s t q → S.SpOk t.1 →
      (Lin.sem costModel S.D P).run oracle s d = some s' →
      ∃ e t' q', (M abi).run oracle t e = some t' ∧ RcRun S N oracle m₀ s' t' q' ∧
        (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧ RunAll abi oracle S.SpOk t e
  | 0, s, s', t, q, hR, hsp, h => by
    cases h
    exact ⟨0, t, q, rfl, hR, by omega, RunAll.zero hsp⟩
  | d + 1, s, s', t, q, hR, hsp, h => by
    obtain ⟨s₁, hs, hd⟩ := Sem.run_succ_some h
    change Lin.step costModel S.D P oracle s = some s₁ at hs
    rcases hR with ⟨hM, hp, rfl⟩ | ⟨hh, hw, rfl⟩
    · obtain ⟨m, c⟩ := t
      obtain ⟨n, t₁, q₁, hrun₁, hR₁, hle₁, hall₁⟩ := rc_match hS hb hQ hM hp hs
      obtain ⟨e, t', q', hrun', hR', hle', hall'⟩ :=
        rcRun_all hS hb hQ d hR₁ (hall₁ n (Nat.le_refl _) t₁ hrun₁) hd
      exact ⟨n + e, t', q', by rw [Sem.run_add_of hrun₁]; exact hrun', hR', by omega,
        hall₁.add hrun₁ hall'⟩
    · have hs' : s₁ = s := by
        rw [Lin.step_halted costModel S.D P oracle s hh] at hs; exact (Option.some.inj hs).symm
      rw [hs'] at hd
      exact rcRun_all hS hb hQ d (Or.inr ⟨hh, hw, rfl⟩) hsp hd

/-- At a reactor-step boundary the potential is `0`. -/
theorem rcRun_boundary {costModel : CostModel} (hS : S.Laws) (hb : budgetOk S.counts costModel P N = true)
    {u : Lin.State} {t : (M abi).State} {q : Int} (hR : RcRun S N oracle m₀ u t q)
    (hbd : u.world.halted = false → u.stack = [] ∧
      ∃ fn l, P.funs[u.fn]? = some fn ∧ fn.code[u.pc]? = some (.jz (.imm 1) l)) : q = 0 := by
  rcases hR with ⟨hM, hp, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨hst, fn, l, hf, hi⟩ := hbd (hS.run _ _ _ _ hM).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
    have hok := (budgetOk_spec hb).2 u.fn fn hf u.pc _ hi v hv
    have h1 : ((1 : UInt64) = 0) = False := by decide
    simp only [instrOk, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [pot_eq hv, hst, hok.2]; rfl
  · rfl

end Rc

/-! ## Composition with the lowering -/

theorem matchK_nil {P : Lin.Prog} {f : Nat} {k : List Flat.Kont} {pc : Nat} {stk : List Lin.Act}
    (h : Lin.MatchK P f k pc stk) : k = [] → stk = [] := by
  induction h with
  | stop _ => intro; rfl
  | seq _ _ _ => intro h; cases h
  | loop _ _ _ _ => intro h; cases h
  | ret _ _ _ _ _ => intro h; cases h
  | jmp _ _ ih => exact ih

/-- At a reactor-step boundary, Lin is at the reactor loop's test `jz 1` with an empty
stack. -/
theorem memBoundary {p : Program} {D : UInt64} {oracle : Oracle} {P : Lin.Prog} {j : Nat}
    {t : Flat.State} {u : Lin.State} (hR : Flat.MReactorRel p D oracle (j + 1) t) (hrel : Lin.Rel P t u)
    (hh : u.world.halted = false) :
    u.stack = [] ∧ ∃ fn l, P.funs[u.fn]? = some fn ∧ fn.code[u.pc]? = some (.jz (.imm 1) l) := by
  simp only [Flat.MReactorRel] at hR
  obtain ⟨-, hR⟩ := hR
  rcases hR with hh' | ⟨hcur, hk, -⟩
  · rw [← hrel.world, hh] at hh'; cases hh'
  have hc := hrel.cur
  rw [hcur] at hc
  obtain ⟨-, hjz, -, -⟩ := Lin.Compiled.while hc
  obtain ⟨fn, hf, hi⟩ := hjz.fetch1
  refine ⟨?_, fn, _, hf, by simpa [Lin.Stmt.len] using hi⟩
  have hk2 := hrel.kont
  rw [hk] at hk2
  exact matchK_nil hk2 rfl

section Pipeline
variable {p : Program} {fp : Flat.Prog} {P' : Lin.Prog} {S' : SimPkg abi P'} {kL cL : Nat}

open RegAlloc (Lock)

/-- The machine running the selected code of a lowered program never gets stuck, produces the
source program's events, and keeps the stack bound. `P'` is any refinement `L` of the
linearized program, such as the checked register allocation or `Lock.id`, the machine
starts from an `Init` state of a selection package for `P'`, and the oracle satisfies `S'.Q`. -/
theorem select_lower_sound (costModel : CostModel) (hl : A.isa.Laws) (hlow : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (L : Lock (Lin.linearize fp p.memBytes) P' kL cL)
    (hS : S'.Laws) (hD : S'.D.toNat + p.memBytes < UInt64.size) {m₀ : MState A.isa.Regs}
    (hI : S'.Init m₀) (oracle : Oracle) (hQ : S'.Q oracle) :
    (M abi).NeverStuck oracle (m₀, 0) ∧ TraceEq ((M abi).traceAt oracle (m₀, 0)) (p.events oracle) ∧
      ∀ n t, (M abi).run oracle (m₀, 0) n = some t → S'.SpOk t.1 := by
  -- Lin starts from the package's start, whose root block is the data region
  have hroot : (S'.start oracle m₀).root.base = S'.D ∧ (S'.start oracle m₀).root.size = p.memBytes :=
    ⟨(hS.root oracle m₀).1, (hS.root oracle m₀).2.trans L.mem⟩
  have hns := Lin.lower_linearize_neverStuck p fp hlow hH S'.D hD oracle costModel (S'.start oracle m₀) hroot
  have hns' := L.neverStuck costModel S'.D oracle (S'.start oracle m₀) hns
  obtain ⟨h1, h2⟩ := select_sound hl hS oracle hQ costModel hI hns'
  exact ⟨h1, h2.symm.trans ((L.traceEq costModel S'.D oracle (S'.start oracle m₀) hns).symm.trans
    (Lin.lower_linearize_traceEq p fp hlow hH S'.D hD oracle costModel (S'.start oracle m₀) hroot)),
    fun n t h => select_stack hS hI oracle hQ costModel hns' n t h⟩

/-- A bound on the machine instructions of each reactor step. Take a program that is lowered,
linearized with its data region, refined by `P'` and selected, and whose selected code passes the
budget check `budgetOk counts costModel P' N`. From any `Init` state and for every oracle of `S'.Q`,
there are monotone machine times `marks k` with `marks 0 = 0`, at which the machine's trace is the
source trace after reactor step `k`, and at most `p.stepSteps oracle costModel k` machine
instructions run between `marks k` and `marks (k + 1)`, which are the steps the source semantics
takes in that reactor step and so at most its static bound `p.stepCost k oracle costModel`. -/
theorem select_lower_cost {costModel : CostModel} (hlow : Flat.lower p = .ok fp) (hH : Flat.MemHyp p)
    (L : Lock (Lin.linearize fp p.memBytes) P' kL cL)
    (hS : S'.Laws) (hmem : S'.D.toNat + p.memBytes < UInt64.size) {N : Cert}
    (hb : budgetOk S'.counts costModel P' N = true) {m₀ : MState A.isa.Regs} (hI : S'.Init m₀)
    (oracle : Oracle) (hQ : S'.Q oracle) :
    ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
      (M abi).traceAt oracle (m₀, 0) (marks (k + 1)) = p.events oracle k ∧
      (M abi).clockAt oracle (m₀, 0) (marks (k + 1)) - (M abi).clockAt oracle (m₀, 0) (marks k) ≤
        p.stepSteps oracle costModel k := by
  have hfp : fp = Flat.lowerProg p := by
    unfold Flat.lower at hlow
    split at hlow
    · exact (Except.ok.inj hlow).symm
    · cases hlow
  -- the reactor is simulated by the selected Lin program with factor 1
  have hroot : (S'.start oracle m₀).root.base = S'.D ∧ (S'.start oracle m₀).root.size = p.memBytes :=
    ⟨(hS.root oracle m₀).1, (hS.root oracle m₀).2.trans L.mem⟩
  let sim := ((Flat.lowerSim p oracle costModel hH S'.D hmem).comp
    (Lin.linearize_sim fp p.memBytes S'.D oracle costModel (S'.start oracle m₀) hroot
      (Lin.lowerInBounds p fp hlow hH S'.D hmem costModel oracle (S'.start oracle m₀)))).comp
    (L.sim costModel S'.D oracle)
  have hR0 : sim.R ((L.init (S'.start oracle m₀)).choose, (Lin.measure (fp.init (S'.start oracle m₀)), ())) (0 : Nat)
      (P'.init (S'.start oracle m₀)) :=
    ⟨_, ⟨fp.init (S'.start oracle m₀), ⟨(S'.start oracle m₀), by rw [hfp]⟩, rfl,
      Lin.rel_init fp p.memBytes (S'.start oracle m₀), Flat.Reach.refl _⟩, (L.init (S'.start oracle m₀)).choose_spec⟩
  obtain ⟨μ, hμ0, hμ⟩ := sim.schedule hR0 (p.sem_neverStuck oracle costModel oracle 0)
  obtain ⟨⟨v0, hv0, hle0⟩, -⟩ := budgetOk_spec hb
  let Lc := fun n => (Lin.sem costModel S'.D P').clockAt oracle (P'.init (S'.start oracle m₀)) n
  let Q : Nat → Nat × (M abi).State × Int → Prop := fun k x =>
    (M abi).run oracle (m₀, 0) x.1 = some x.2.1 ∧ ∃ u,
      (Lin.sem costModel S'.D P').run oracle (P'.init (S'.start oracle m₀)) (μ k) = some u ∧ Rc S' N oracle m₀ u x.2.1 x.2.2 ∧ x.2.2 ≤ 0
  have hQ0 : Q 0 (0, (m₀, 0), (S'.counts.entry P') + v0) := by
    refine ⟨rfl, _, by rw [hμ0]; rfl, Or.inr ⟨rfl, rfl, hI, ⟨by simp [Lin.Prog.init, hv0], trivial⟩,
      ?_⟩, by omega⟩
    simp [pot, Lin.Prog.init, hv0, stackPot]
  have key : ∀ k (x : Nat × (M abi).State × Int), Q k x → ∃ y : Nat × (M abi).State × Int,
      Q (k + 1) y ∧ x.1 ≤ y.1 ∧ (y.2.1.2 : Int) + y.2.2 + Lc (μ k) ≤ x.2.1.2 + x.2.2 + Lc (μ (k + 1)) ∧
      x.2.2 ≤ y.2.2 := by
    intro k x ⟨hx, u, hu, hRc, hq⟩
    obtain ⟨hmono, -, -⟩ := hμ k
    obtain ⟨-, ⟨j, s, u', hs, hu', hR'⟩, -⟩ := hμ (k + 1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmono
    rw [hd, Sem.run_add_of hu] at hu'
    obtain ⟨e, t', q', hrun, hRc', hle, h0, hpos⟩ := rc_run hS hb hQ d hRc hu'
    have hq' : q' ≤ 0 ∧ x.2.2 ≤ q' := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · rw [h0 hd0]; exact ⟨hq, Int.le_refl _⟩
      · have hs' : s = k + 1 := by
          rw [Program.sem_run, Nat.zero_add] at hs; exact (Option.some.inj hs).symm
        subst hs'
        obtain ⟨u₀, ⟨tf, hRR, -, hrel⟩, hL⟩ := hR'
        have := rcRun_boundary hS hb (hpos hd0) fun hh => by
          have hh₀ : u₀.world.halted = false := by rw [← L.world hL]; exact hh
          obtain ⟨h1, h2⟩ := memBoundary hRR hrel.1 hh₀
          exact L.boundary hL h1 h2
        omega
    refine ⟨(x.1 + e, t', q'), ⟨by rw [Sem.run_add_of hx]; exact hrun, u', ?_, hRc', hq'.1⟩,
      Nat.le_add_right _ _, ?_, hq'.2⟩
    · rw [hd, Sem.run_add_of hu]; exact hu'
    · have e1 : Lc (μ k) = u.clock := by simp only [Lc, Sem.clockAt, hu]
      have e2 : Lc (μ (k + 1)) = u'.clock := by
        simp only [Lc, Sem.clockAt, hd, Sem.run_add_of hu, hu']
      rw [e1, e2]; exact hle
  let f : (k : Nat) → {x : Nat × (M abi).State × Int // Q k x} := fun k =>
    @Nat.rec (fun k => {x : Nat × (M abi).State × Int // Q k x})
      ⟨(0, (m₀, 0), (S'.counts.entry P') + v0), hQ0⟩
      (fun k ih => ⟨Classical.choose (key k ih.1 ih.2),
        (Classical.choose_spec (key k ih.1 ih.2)).1⟩) k
  refine ⟨fun k => (f k).1.1, rfl, fun k => ?_⟩
  have hspec := Classical.choose_spec (key k (f k).1 (f k).2)
  have hf1 : (f (k + 1)).1 = Classical.choose (key k (f k).1 (f k).2) := rfl
  obtain ⟨hle, hclk, hqq⟩ := hspec.2
  rw [← hf1] at hle hclk hqq
  obtain ⟨hxk, -⟩ := (f k).2
  obtain ⟨hxk1, u, hu, hRc, -⟩ := (f (k + 1)).2
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨-, ⟨j, s, u', hs, hu', hR'⟩, -⟩ := hμ (k + 1)
    rw [hu] at hu'; cases hu'
    have hs' : s = k + 1 := by
      rw [Program.sem_run, Nat.zero_add] at hs; exact (Option.some.inj hs).symm
    subst hs'
    have he := sim.events_eq hR'
    simp only [Sem.traceAt, hxk1]
    show (f (k + 1)).1.2.1.1.world.events = _
    rw [Rc.world hS hRc]
    exact he.symm
  · obtain ⟨-, -, hc⟩ := hμ k
    rw [Program.sem_clockAt, Program.sem_clockAt] at hc
    have hfac : sim.factor = 1 := rfl
    rw [hfac] at hc
    simp only [Sem.clockAt, hxk, hxk1]
    show (f (k + 1)).1.2.1.2 - (f k).1.2.1.2 ≤ _
    have hcp : p.costPrefix oracle costModel (k + 1) = p.costPrefix oracle costModel k + p.stepSteps oracle costModel k := rfl
    have hL : Lc (μ (k + 1)) ≤ Lc (μ k) + p.stepSteps oracle costModel k := by
      simp only [Lc]; omega
    omega

end Pipeline

end Millipede.Sel
