module

public import Millipede.Target.SelFrame
public import Millipede.RegAlloc.Live
public import Millipede.Target.CallArgs

@[expose] public section

/-!
# The cases of one Lin step and their dispatch

The law `SimPkg.Laws.step` asks for the machine steps that match one Lin step from related
states. Every ISA proves it the same way, with one lemma for each kind of Lin instruction and a
dispatch on the instruction, so this module states the cases and does the dispatch once.

* `StepOk pred` is the full statement for the instructions that satisfy `pred`, used for `call`
  and `ret`, which change the activation.
* `LocalOk pred` is the statement for an instruction that stays in the running activation, such
  as `mov`, `bin`, `load`, `store`, `jmp`, `jz` and an extern call that returns. Its code takes at
  least one and exactly `cnt fn ins` machine steps, keeps the stack pointer, and reaches a state
  related to the next Lin state in the same frame.
* `HaltOk pred` is the statement for `exit`, after which the machine halts with the Lin world.
* `StepOkAt F cnt pred` is the statement up to dead locations. The machine may reach a state
  related to one that differs from the next Lin state only in locations dead there, as the
  validated live sets `F` say, and the count may depend on the position, because a call saves
  only the locations live after it.
* `Cases` has one `StepOkAt` field for each kind of instruction, together with what the dispatch
  needs of the selector: a `tick` has an empty block, and every extern call it selects has one of
  the five accepted shapes. `Cases.step` proves the law `SimPkg.Laws.step` from them.
* `sim_leg_kill` is `sim_leg` for a block that destroys the locations of the
  convention's clobber set: the machine is matched to the next Lin state with those locations,
  dead there by the clobber check, reading what the machine holds (`killFrame`).
* `pkg` is the package of an ISA, in which the machine is related at the ISA's convention to a
  state that agrees with the Lin state on its live locations. `pkg_laws` proves its laws from
  `Cases` and the entry sequence, for a program whose functions all have code.
-/

namespace Millipede.Sel

open Flat (Operand)

/-- The stack pointer of `x` is at most `w` bytes below that of `t`. -/
def SpWin {A : Asm.Arch} (w : Nat) (t x : MState A.isa.Regs) : Prop :=
  (A.isa.sp t.regs - A.isa.sp x.regs).toNat ≤ w

theorem spWin_of_eq {A : Asm.Arch} {w : Nat} {t x : MState A.isa.Regs}
    (h : A.isa.sp x.regs = A.isa.sp t.regs) : SpWin w t x := by
  simp [SpWin, h]

theorem SpWin.zero {A : Asm.Arch} {t x : MState A.isa.Regs} (h : SpWin 0 t x) :
    A.isa.sp x.regs = A.isa.sp t.regs := by
  have h0 : (A.isa.sp t.regs - A.isa.sp x.regs).toNat = 0 := by simp only [SpWin] at h; omega
  rw [UInt64.toNat_sub] at h0
  have := (A.isa.sp t.regs).toNat_lt; have := (A.isa.sp x.regs).toNat_lt
  apply UInt64.toNat_inj.mp; omega

/-- Function `g` of `P`, when it exists, has code. Every function of a whole program has code. In
the program the compiler builds for one module, the functions of other modules that the module
calls have none, and a call of such a function is matched by the callee's contract instead. -/
def HasCode (P : Lin.Prog) (g : Nat) : Prop := ∀ gf, P.funs[g]? = some gf → gf.code ≠ []

/-- The instruction at Lin state `s`, when it is a call, calls a function that has code. -/
def CallsCode (P : Lin.Prog) (s : Lin.State) : Prop :=
  ∀ fn g args d, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some (.call g args d) → HasCode P g

section Statements
variable {A : Asm.Arch} (abi : Abi A.isa) (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A)
  (symTab : String → Option UInt64) (lo N : Nat) (cnt : Lin.Fn → Lin.Instr → Nat)

/-- One Lin step of an instruction satisfying `pred`, under an oracle of `C.oracleOk`, from
related states, takes exactly
`cnt fn ins` machine steps to related states or to two halted states. It takes none only when
the silent instructions ahead decrease, and the stack pointer stays within the bound
throughout. -/
def StepOk (pred : Lin.Instr → Prop) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), C.oracleOk oracle →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    Lin.step costModel (C.base symTab) P oracle s = some s' →
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ fn f a j, MatchAt C P AP symTab lo N s' m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      n = cnt fn ins

/-- A step in the running activation takes `cnt fn ins` machine steps, at least one, that keep
the stack pointer, to a state related to the next Lin state with the same frame word. -/
def LocalOk (pred : Lin.Instr → Prop) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr),
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    ins.memOk (C.base symTab) P.mem s.frame = true →
    0 < cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) (cnt fn ins) = some (m', c + cnt fn ins) ∧
      MatchAt C P AP symTab lo N ((Lin.exec costModel (C.base symTab) oracle fn ins s).getD s) m' fn f a j ∧
      RunAll abi oracle (fun x => A.isa.sp x.regs = A.isa.sp m.regs) (m, c) (cnt fn ins)

/-- A halting step, under an oracle that satisfies `Q`, takes `cnt fn ins` machine steps, at
least one, to a halted state with the next Lin state's world, which has halted too. Every state
of the run has its stack pointer at most `w` bytes below the related state's, which is at least
`w` bytes above the bottom of the stack region. -/
def HaltOk (pred : Lin.Instr → Prop) (w : Nat := 0) (Q : Oracle → Prop := fun _ => True) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), Q oracle → w ≤ 8 * j →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    0 < cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) (cnt fn ins) = some (m', c + cnt fn ins) ∧
      ((Lin.exec costModel (C.base symTab) oracle fn ins s).getD s).world.halted = true ∧
      m'.world = ((Lin.exec costModel (C.base symTab) oracle fn ins s).getD s).world ∧
      RunAll abi oracle (SpWin w m) (m, c) (cnt fn ins)

/-- One Lin step up to dead locations, the form of the fields of `Cases`. It is `StepOk`, except
that the machine may reach a state related to one that differs from the next Lin state only in
dead locations, such as a location a call left unsaved, that the count `cnt i pc fn ins` may
depend on the position, and that the oracle must satisfy `C.oracleOk`. -/
def StepOkAt (F : RegAlloc.Flex P) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat)
    (pred : Lin.Instr → Prop) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), C.oracleOk oracle →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    Lin.step costModel (C.base symTab) P oracle s = some s' →
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s'', F.R s' s'' ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s'' m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      n ≤ cnt s.fn s.pc fn ins

/-- `LocalOk` up to dead locations, for a block that destroys locations, such as a system call.
Under an oracle that satisfies `Q`, the machine takes at least one and at most `cnt fn ins` steps
to a state related to one that agrees with the next Lin state on the locations live there, as the
validated live sets say. Every state of the run has its stack pointer at most `w` bytes below the
related state's, which is at least `w` bytes above the bottom of the stack region. -/
def LocalOkK (pred : Lin.Instr → Prop) (w : Nat := 0) (Q : Oracle → Prop := fun _ => True) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), Q oracle → w ≤ 8 * j →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    ins.memOk (C.base symTab) P.mem s.frame = true →
    ∃ n, 0 < n ∧ n ≤ cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      (∃ s'', (C.flex P).R ((Lin.exec costModel (C.base symTab) oracle fn ins s).getD s) s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      RunAll abi oracle (SpWin w m) (m, c) n

/-- The five extern calls a selector accepts. -/
def ExtShape (sym : String) (nr : Bool) (args : List Flat.ExtArg) : Prop :=
  (∃ o, sym = "exit" ∧ nr = true ∧ args = [.word o]) ∨
    (∃ o bs, sym = "write" ∧ nr = false ∧ args = [.word o, .bytes bs]) ∨
    (∃ o p l, sym = "write" ∧ nr = false ∧ args = [.word o, .mem p l]) ∨
    (∃ o, sym = "read" ∧ nr = false ∧ args = [.word o, .out 1]) ∨
    (∃ o p l, sym = "read" ∧ nr = false ∧ args = [.word o, .outMem p l])

variable (F : RegAlloc.Flex P) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat) in
/-- The cases of one Lin step for the selector `D`, up to the dead locations of `F`, with counts
`cnt` that may depend on the position. When `cOk` is set the selector may also accept calls of C
functions, whose step is not Lin's step under the machine's oracle, so `Cases.step` covers the other
steps only. -/
structure Cases (D : Selector A) (cOk : Bool := false) : Prop where
  mov : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ x o, i = .mov x o ∨ (i = .base x ∧ o = .imm 0)
  bin : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ op x a b, i = .bin op x a b
  load : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ w x a off, i = .load w x a off
  store : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ w a off b, i = .store w a off b
  jmp : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ l, i = .jmp l
  jz : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ o l, i = .jz o l
  jcmp : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ cs l, i = .jcmp cs l
  call : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ g args d, i = .call g args d ∧ HasCode P g
  ret : StepOkAt abi C P AP symTab lo N F cnt fun i => i = .ret
  exit : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ x o, i = .ext "exit" true x [.word o]
  write : StepOkAt abi C P AP symTab lo N F cnt fun i =>
    ∃ x o bs, i = .ext "write" false x [.word o, .bytes bs]
  writeMem : StepOkAt abi C P AP symTab lo N F cnt fun i =>
    ∃ x o p l, i = .ext "write" false x [.word o, .mem p l]
  read : StepOkAt abi C P AP symTab lo N F cnt fun i => ∃ x o, i = .ext "read" false x [.word o, .out 1]
  readMem : StepOkAt abi C P AP symTab lo N F cnt fun i =>
    ∃ x o p l, i = .ext "read" false x [.word o, .outMem p l]
  /-- A `tick` is selected to no code and costs nothing. -/
  tick : ∀ i pc fn t, cnt i pc fn (.tick t) = 0 ∧
    ∀ i pc b d, D.instr P i pc fn (.tick t) = .ok (b, d) → b = []
  /-- Every extern call the selector accepts is a system call of one of the five shapes, or a call
  of a C function when `cOk` is set. -/
  ext : ∀ i pc fn sym nr x args cs b d, D.instr P i pc fn (.ext sym nr x args cs) = .ok (b, d) →
    (cs = none ∧ ExtShape sym nr args) ∨ (cOk = true ∧ cs.isSome = true)

end Statements

variable {A : Asm.Arch} {abi : Abi A.isa} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat} {cnt : Lin.Fn → Lin.Instr → Nat}

/-- A Lin step from a related state executes the instruction at its position. -/
theorem step_getD {s s' : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} {ins : Lin.Instr} {costModel : CostModel} {oracle : Oracle}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hi : fn.code[s.pc]? = some ins)
    (hs : Lin.step costModel (C.base symTab) P oracle s = some s') :
    s' = (Lin.exec costModel (C.base symTab) oracle fn ins s).getD s ∧ ins.memOk (C.base symTab) P.mem s.frame = true := by
  obtain ⟨ins', hi', hmo, he⟩ := step_fetch_inv hM.run hM.hfn hs
  rw [hi] at hi'; cases hi'
  rw [he]; exact ⟨rfl, hmo⟩

theorem LocalOk.step {pred : Lin.Instr → Prop} (h : LocalOk abi C P AP symTab lo N cnt pred) :
    StepOk abi C P AP symTab lo N cnt pred := by
  intro oracle costModel s s' m c fn f a j ins _ hM hi hp hs
  obtain ⟨rfl, hmo⟩ := step_getD hM hi hs
  obtain ⟨hpos, m', h1, h2, h3⟩ := h oracle costModel s m c fn f a j ins hM hi hp hmo
  exact ⟨_, m', h1, Or.inl ⟨fn, f, a, j, h2⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ => spBound_of_keep hM) h3, rfl⟩

/-- At a related state, a state whose `sp` is at most `w ≤ C.win` bytes below the related
state's is within the stack bound. -/
theorem spBound_of_win {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {w : Nat} (hw : w ≤ C.win)
    {x : MState A.isa.Regs} (h : SpWin w m x) : SpBound C P lo N x := by
  have hr := matchAt_room hM
  have htop := hM.region.top
  unfold SpWin at h; unfold SpBound
  rw [hM.sp] at h
  have e : wa lo N - A.isa.sp x.regs = (wa lo N - wa lo j) + (wa lo j - A.isa.sp x.regs) := by
    grind
  have hab : (wa lo N - wa lo j).toNat = 8 * (N - j) := by
    simp only [wa, UInt64.toNat_sub, UInt64.toNat_ofNat']; simp; omega
  rw [e, UInt64.toNat_add, hab]
  exact Nat.le_trans (Nat.mod_le _ _) (by omega)

/-- `HaltOk` with a window `w` of the system-call code, under oracles of `Q`, gives `StepOk`
when the convention's oracles satisfy `Q`, `w ≤ C.win`, and either `w` is zero or every frame has
`w` bytes of room below it. -/
theorem HaltOk.stepW {pred : Lin.Instr → Prop} {w : Nat} {Q : Oracle → Prop}
    (h : HaltOk abi C P AP symTab lo N cnt pred w Q) (hQ : ∀ oracle, C.oracleOk oracle → Q oracle) (hw : w ≤ C.win)
    (hB : w = 0 ∨ C.need P + w ≤ 8 * N) :
    StepOk abi C P AP symTab lo N cnt pred := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  have hr := matchAt_room hM
  obtain ⟨hpos, m', h1, h2, h3, h4⟩ := h oracle costModel s m c fn f a j ins (hQ oracle hO) (by omega) hM hi hp
  exact ⟨_, m', h1, Or.inr ⟨h2, h3⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ h => spBound_of_win hM hw h) h4, rfl⟩

theorem HaltOk.step {pred : Lin.Instr → Prop} (h : HaltOk abi C P AP symTab lo N cnt pred) :
    StepOk abi C P AP symTab lo N cnt pred :=
  h.stepW (fun _ _ => trivial) (Nat.zero_le _) (.inl rfl)

/-- `LocalOkK` with a window `w`, under oracles of `Q`, gives `StepOkAt` on the same conditions
as `HaltOk.stepW`. -/
theorem LocalOkK.stepAtW {pred : Lin.Instr → Prop} {w : Nat} {Q : Oracle → Prop}
    (h : LocalOkK abi C P AP symTab lo N cnt pred w Q) (hQ : ∀ oracle, C.oracleOk oracle → Q oracle) (hw : w ≤ C.win)
    (hB : w = 0 ∨ C.need P + w ≤ 8 * N) :
    StepOkAt abi C P AP symTab lo N (C.flex P) (fun _ _ => cnt) pred := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨rfl, hmo⟩ := step_getD hM hi hs
  have hr := matchAt_room hM
  obtain ⟨n, hpos, hn, m', h1, ⟨s'', hR, h2⟩, h3⟩ :=
    h oracle costModel s m c fn f a j ins (hQ oracle hO) (by omega) hM hi hp hmo
  exact ⟨n, m', h1, Or.inl ⟨s'', hR, fn, f, a, j, h2⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ h => spBound_of_win hM hw h) h3, hn⟩

theorem LocalOkK.stepAt {pred : Lin.Instr → Prop} (h : LocalOkK abi C P AP symTab lo N cnt pred) :
    StepOkAt abi C P AP symTab lo N (C.flex P) (fun _ _ => cnt) pred :=
  h.stepAtW (fun _ _ => trivial) (Nat.zero_le _) (.inl rfl)

/-- A step that reaches the next Lin state itself, at a count that ignores the position. -/
theorem StepOk.at {pred : Lin.Instr → Prop} {cnt : Lin.Fn → Lin.Instr → Nat} (F : RegAlloc.Flex P)
    (h : StepOk abi C P AP symTab lo N cnt pred) : StepOkAt abi C P AP symTab lo N F (fun _ _ => cnt) pred := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨n, m', h1, h2, h3, h4, h5⟩ := h oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  exact ⟨n, m', h1, h2.imp_left fun h => ⟨s', F.refl s', h⟩, h3, h4, Nat.le_of_eq h5⟩

theorem StepOkAt.of_eq {pred : Lin.Instr → Prop} {F : RegAlloc.Flex P}
    {c₁ c₂ : Nat → Nat → Lin.Fn → Lin.Instr → Nat} (h : StepOkAt abi C P AP symTab lo N F c₁ pred)
    (e : ∀ i pc fn ins, pred ins → c₂ i pc fn ins = c₁ i pc fn ins) :
    StepOkAt abi C P AP symTab lo N F c₂ pred := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨n, m', h1, h2, h3, h4, h5⟩ := h oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  exact ⟨n, m', h1, h2, h3, h4, Nat.le_trans h5 (Nat.le_of_eq (e _ _ _ _ hp).symm)⟩

/-- The dispatch: given the cases, every Lin step from a state that agrees on its live locations
with a related state is matched, with the count of the instruction executed. -/
theorem Cases.step {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP) (hwf : P.Wf) {F : RegAlloc.Flex P}
    {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat} {cOk : Bool}
    (h : Cases abi C P AP symTab lo N F cnt D cOk)
    (oracle : Oracle) (costModel : CostModel) (s₀ s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (hO : C.oracleOk oracle) (hM : ∃ s, F.R s₀ s ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s m fn f a j)
    (hs₀ : Lin.step costModel (C.base symTab) P oracle s₀ = some s') (hcc : CallsCode P s₀)
    (hnc : cOk = true → ∀ fn, P.funs[s₀.fn]? = some fn → ∀ sym nr x args n,
      fn.code[s₀.pc]? ≠ some (.ext sym nr x args (some n)) := by intro h; cases h) :
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s, F.R s' s ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s₀) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      ∀ fn ins, P.funs[s₀.fn]? = some fn → fn.code[s₀.pc]? = some ins →
        n ≤ cnt s₀.fn s₀.pc fn ins := by
  obtain ⟨s, hR, fn, f, a, j, hM⟩ := hM
  obtain ⟨t', hs, hR'⟩ := F.step hR hs₀
  obtain ⟨hfn, hpc, -⟩ := F.same hR
  obtain ⟨-, -, hw'⟩ := F.same hR'
  have htk : ∀ {u v : Lin.State}, F.R u v → ticksAt P v = ticksAt P u := fun h => by
    obtain ⟨h1, h2, -⟩ := F.same h; simp only [ticksAt, h1, h2]
  obtain ⟨ins, hi, -, -⟩ := step_fetch_inv hM.run hM.hfn hs
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  suffices key : StepOkAt abi C P AP symTab lo N F cnt (· = ins) by
    obtain ⟨n, m', h1, h2, h3, h4, h5⟩ := key oracle costModel s t' m c fn f a j ins hO hM hi rfl hs
    refine ⟨n, m', h1, ?_, fun h0 => by rw [← htk hR', ← htk hR]; exact h3 h0, h4,
      fun fn' ins' hf' hi' => ?_⟩
    · rcases h2 with ⟨s'', h, hM'⟩ | ⟨hh, hw⟩
      · exact Or.inl ⟨s'', F.trans hR' h, hM'⟩
      · exact Or.inr ⟨hw' ▸ hh, hw.trans hw'⟩
    · rw [← hfn, hM.hfn] at hf'; cases hf'; rw [← hpc, hi] at hi'; cases hi'
      rw [← hfn, ← hpc]; exact h5
  have mono : ∀ {pred : Lin.Instr → Prop}, StepOkAt abi C P AP symTab lo N F cnt pred → pred ins →
      StepOkAt abi C P AP symTab lo N F cnt (· = ins) := fun hp hq oracle costModel s s' m c fn f a j i hO hM hi he hs =>
    hp oracle costModel s s' m c fn f a j i hO hM hi (he ▸ hq) hs
  cases ins with
  | mov x o => exact mono h.mov ⟨x, o, .inl rfl⟩
  | base x => exact mono h.mov ⟨x, .imm 0, .inr ⟨rfl, rfl⟩⟩
  | bin op x o₁ o₂ => exact mono h.bin ⟨op, x, o₁, o₂, rfl⟩
  | load w x o off => exact mono h.load ⟨w, x, o, off, rfl⟩
  | store w o off o' => exact mono h.store ⟨w, o, off, o', rfl⟩
  | jmp l => exact mono h.jmp ⟨l, rfl⟩
  | jz o l => exact mono h.jz ⟨o, l, rfl⟩
  | jcmp cs l => exact mono h.jcmp ⟨cs, l, rfl⟩
  | call g args d =>
    exact mono h.call ⟨g, args, d, rfl, hcc fn g args d (hfn ▸ hM.hfn) (hpc ▸ hi)⟩
  | ret => exact mono h.ret rfl
  | ext sym nr x args cs =>
    rcases h.ext _ _ _ _ _ _ _ _ _ _ hsi with ⟨rfl, hsh⟩ | ⟨hc, hcs⟩
    case inr =>
      obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 hcs
      exact absurd (hpc ▸ hi) (hnc hc fn (hfn ▸ hM.hfn) sym nr x args n)
    rcases hsh with ⟨o, rfl, rfl, rfl⟩ | ⟨o, bs, rfl, rfl, rfl⟩ |
      ⟨o, p, l, rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ | ⟨o, p, l, rfl, rfl, rfl⟩
    · exact mono h.exit ⟨x, o, rfl⟩
    · exact mono h.write ⟨x, o, bs, rfl⟩
    · exact mono h.writeMem ⟨x, o, p, l, rfl⟩
    · exact mono h.read ⟨x, o, rfl⟩
    · exact mono h.readMem ⟨x, o, p, l, rfl⟩
  | tick t =>
    intro oracle costModel s s' m c fn f a j i _ hM hi he hs
    subst he
    obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
    obtain ⟨d, hsi, -⟩ := hC.instr
    obtain ⟨h0, hb⟩ := h.tick s.fn s.pc fn t
    obtain rfl := hb _ _ _ _ hsi
    obtain ⟨rfl, -⟩ := step_getD hM hi hs
    have hd := ticksAt_tick (costModel := costModel) (D := C.base symTab) (oracle := oracle) hM.hfn hi
    have hM' := matchAt_tick (costModel := costModel) (oracle := oracle) hM hi hC.blk
    exact ⟨0, m, rfl, Or.inl ⟨_, F.refl _, fn, f, a, j, hM'⟩, fun _ => hd,
      RunAll.zero (spBound_of_keep hM rfl), Nat.zero_le _⟩

/-! ## Silent jumps -/

/-- The instruction at a silent position is silent at its head. -/
theorem silentHead_of {code : List Lin.Instr} {q : Nat} {ins : Lin.Instr} (hc : code[q]? = some ins)
    (h : silentAt code q = true) :
    silentHead ins q (tickPrefix (code.drop (q + 1)) (q + 1)) = true := by
  simp only [silentAt, drop_cons hc, tickPrefix, decide_eq_true_eq] at h
  split at h
  · assumption
  · omega

/-- When every silent instruction has an empty block, the label of a position inside the run of
silent instructions from `p` is the label of `p`. -/
theorem labelOff_silent {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP)
    (hD : ∀ i q fn ins b d, fn.code[q]? = some ins → silentAt fn.code q = true →
      D.instr P i q fn ins = .ok (b, d) → b = [])
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) :
    ∀ e, e ≤ tickPrefix (fn.code.drop s.pc) s.pc → f.labelOff (s.pc + e) = f.labelOff s.pc
  | 0, _ => rfl
  | e + 1, he => by
    obtain ⟨hr, hi⟩ := tickPrefix_drop fn.code s.pc e (by omega)
    obtain ⟨i, hc⟩ := hi (by omega)
    obtain ⟨b, d, hb, hsi, -⟩ := block_at hl hsel hM.loaded hM.hfn hM.hf hM.addr hc
    have hs : silentAt fn.code (s.pc + e) = true := by simp only [silentAt, hr]; simp; omega
    obtain rfl := hD _ _ _ _ _ _ hc hs hsi
    rw [← Nat.add_assoc, labelOff_succ f hb]
    simpa [Asm.seqSize] using labelOff_silent hl hsel hD hM e (by omega)

/-- A jump that is silent (`jumpSilent`), when the selector gives every silent instruction an
empty block, takes no machine step: the machine is already at the label of either target, and
`ticksAt` decreases. -/
theorem silent_jump {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP) (F : RegAlloc.Flex P)
    (hD : ∀ i q fn ins b d, fn.code[q]? = some ins → silentAt fn.code q = true →
      D.instr P i q fn ins = .ok (b, d) → b = [])
    {oracle : Oracle} {costModel : CostModel} {s s' : Lin.State} {m : MState A.isa.Regs} {c : Nat}
    {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat} {ins : Lin.Instr} {l : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hi : fn.code[s.pc]? = some ins)
    (hj : IsJump ins l) (hsl : jumpSilent fn.code s.pc l = true)
    (hs : Lin.step costModel (C.base symTab) P oracle s = some s') :
    (M abi).run oracle (m, c) 0 = some (m, c + 0) ∧
      (∃ s'', F.R s' s'' ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s'' m fn f a j) ∧
      ticksAt P s' < ticksAt P s ∧ RunAll abi oracle (SpBound C P lo N) (m, c) 0 := by
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  obtain ⟨t, ht, hte⟩ : ∃ t, (t = l ∨ t = s.pc + 1) ∧
      (Lin.exec costModel (C.base symTab) oracle fn ins s).getD s = { s with pc := t } := by
    rcases hj with rfl | ⟨o, rfl⟩ | ⟨cs, rfl⟩
    · exact ⟨l, Or.inl rfl, rfl⟩
    · refine ⟨if o.eval s.frame = 0 then l else s.pc + 1, ?_, rfl⟩
      split <;> simp
    · refine ⟨if cs.all (Lin.Cmp.holds s.frame) then s.pc + 1 else l, ?_, rfl⟩
      split <;> simp
  rw [hte]
  obtain ⟨hlt, hle, hdec⟩ := jumpSilent_lt hi hj hsl ht
  obtain ⟨-, hex⟩ := tickPrefix_drop fn.code s.pc (tickPrefix (fn.code.drop s.pc) s.pc - 1) (by omega)
  obtain ⟨i', hc'⟩ := hex (by omega)
  have hlen := pc_lt (fn := ⟨"", 0, fn.code, []⟩) hc'
  have hoff := labelOff_silent hl hsel hD hM (t - s.pc) (by omega)
  rw [show s.pc + (t - s.pc) = t by omega] at hoff
  refine ⟨rfl, ⟨_, F.refl _, fn, f, a, j, matchAt_keep hM rfl rfl rfl rfl rfl rfl rfl rfl
    (by show t ≤ _; simp at hlen; omega) (by rw [hM.rip]; show _ = a + UInt64.ofNat (f.labelOff t); rw [hoff])
    (fun _ _ => rfl) hM.regOk rfl⟩, ?_, RunAll.zero (spBound_of_keep hM rfl)⟩
  simpa [ticksAt, hM.hfn] using hdec

section Pkg
variable (abi C P AP symTab lo N)

/-- The package of an ISA whose relation is `MatchAt` at its convention `C`, up to dead
locations: the machine is related to some state that agrees with the Lin state as `F` says. -/
def pkg (F : RegAlloc.Flex P) (Init : MState A.isa.Regs → Prop) (counts : Counts) : SimPkg abi P where
  Match s m := ∃ t, F.R s t ∧ ∃ fn f a j, MatchAt C P AP symTab lo N t m fn f a j
  Init := Init
  SpOk := SpBound C P lo N
  counts := counts
  D := C.base symTab
  Q := C.oracleOk

variable {abi C P AP symTab lo N}

theorem pkg_D (F : RegAlloc.Flex P) (Init : MState A.isa.Regs → Prop) (counts : Counts) :
    (pkg abi C P AP symTab lo N F Init counts).D = C.base symTab := rfl

/-- When Lin's data region starts at `0`, it fits below `2^64` for every lowered program. -/
theorem pkg_fits (h : C.absData = false) (F : RegAlloc.Flex P) (Init : MState A.isa.Regs → Prop)
    (counts : Counts) {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) :
    (pkg abi C P AP symTab lo N F Init counts).D.toNat + p.memBytes < UInt64.size := by
  simpa [pkg_D, Conv.base_eq_zero h] using Flat.lower_memBytes hl

/-- A state related by `pkg` is running, with the machine's world equal to Lin's. -/
theorem pkg_run {F : RegAlloc.Flex P} {Init : MState A.isa.Regs → Prop} {counts : Counts}
    (s : Lin.State) (m : MState A.isa.Regs) (h : (pkg abi C P AP symTab lo N F Init counts).Match s m) :
    s.world.halted = false ∧ m.world = s.world := by
  obtain ⟨_, hR, _, _, _, _, hM⟩ := h
  obtain ⟨-, -, hw⟩ := F.same hR
  exact ⟨hw ▸ hM.run, hM.world.trans hw⟩

/-- `pkg` satisfies its laws, given the cases and the entry sequence. -/
theorem pkg_laws {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP) (hwf : P.Wf) (hcode : ∀ g, HasCode P g) {F : RegAlloc.Flex P}
    {Init : MState A.isa.Regs → Prop} {counts : Counts}
    (hc : Cases abi C P AP symTab lo N F (counts.ins P) D)
    (hiw : ∀ m, Init m → m.world = World.init) (his : ∀ m, Init m → SpBound C P lo N m)
    (hentry : ∀ oracle m₀ c, Init m₀ → ∃ m₁, (M abi).run oracle (m₀, c) (counts.entry P) =
      some (m₁, c + counts.entry P) ∧ (∃ fn f a j, MatchAt C P AP symTab lo N P.init m₁ fn f a j) ∧
      RunAll abi oracle (SpBound C P lo N) (m₀, c) (counts.entry P)) :
    (pkg abi C P AP symTab lo N F Init counts).Laws where
  run := pkg_run
  init_world := hiw
  init_sp := his
  entry oracle m₀ c hI := by
    obtain ⟨m₁, h1, h2, h3⟩ := hentry oracle m₀ c hI
    exact ⟨m₁, h1, ⟨_, F.refl _, h2⟩, h3⟩
  step oracle costModel s s' m c hO hM hs := hc.step hl hsel hwf oracle costModel s s' m c hO hM hs fun _ g _ _ _ _ => hcode g

end Pkg

/-! ## Blocks that destroy locations -/

/-- The value of location `y` of the running frame at word `j` in a machine state: its register
below `k + c`, its stack word above. -/
def locVal (C : Conv A) (lo : Nat) (m : MState A.isa.Regs) (j y : Nat) : UInt64 :=
  if y < C.k + C.c then C.reg m.regs y else word m.mem lo (j + y - C.c)

/-- The frame `fr` with the locations that `ins` destroys and does not define replaced by what the
machine holds there. -/
def killFrame (C : Conv A) (P : Lin.Prog) (ins : Lin.Instr) (lo : Nat) (m : MState A.isa.Regs)
    (j : Nat) (fr : Flat.Frame) : Flat.Frame := fun y =>
  if C.kill ins y = true ∧ RegAlloc.Live.defs P ins y = false then locVal C lo m j y else fr y

/-- The running frame's locations hold `killFrame` when they hold the frame at every location the
instruction does not destroy or defines. -/
theorem locsOk_kill {ins : Lin.Instr} {m : MState A.isa.Regs} {j F : Nat} {fr : Flat.Frame}
    (hS : ∀ y, y < F → (C.kill ins y = false ∨ RegAlloc.Live.defs P ins y = true) →
      locVal C lo m j y = fr y) :
    LocsOk lo C.k C.c (C.reg m.regs) m.mem j F (killFrame C P ins lo m j fr) := fun y hy => by
  show locVal C lo m j y = killFrame C P ins lo m j fr y
  simp only [killFrame]
  split
  · rfl
  · rename_i h
    refine hS y hy ?_
    cases h1 : C.kill ins y
    · exact Or.inl rfl
    · cases h2 : RegAlloc.Live.defs P ins y
      · exact absurd ⟨h1, h2⟩ h
      · exact Or.inr rfl

/-- The clobber check of the convention's clobber set, which holds trivially when the set is
empty. -/
def ClobOk (C : Conv A) (P : Lin.Prog) : Prop :=
  RegAlloc.Live.clobOk C.kill (C.live.live P) P = true ∨ ∀ ins y, C.kill ins y = false

/-- `killFrame` is related to the frame after the instruction, when the clobber check holds. -/
theorem R_killFrame (hclob : ClobOk C P)
    {i pc : Nat} {fn : Lin.Fn} {ins : Lin.Instr} (hfn : P.funs[i]? = some fn)
    (hi : fn.code[pc]? = some ins) (m : MState A.isa.Regs) (j : Nat) {fr : Flat.Frame}
    {st : List Lin.Act} {mem : Flat.Heap} {w : World} {clk : Nat} :
    (C.flex P).R ⟨i, pc + 1, fr, st, mem, w, clk⟩
      ⟨i, pc + 1, killFrame C P ins lo m j fr, st, mem, w, clk⟩ := by
  rcases hclob with hclob | hnil
  · exact RegAlloc.Live.R_kill P hclob hfn hi fun x hx => by
      simp only [killFrame]
      rw [ite_eq_right (by rcases hx with h | h <;> simp [h])]
  · have : killFrame C P ins lo m j fr = fr := funext fun y => by simp [killFrame, hnil]
    rw [this]; exact (C.flex P).refl _

/-- `sim_leg` for a block that destroys the locations of `C.kill ins`: when the clobber check
holds and the machine's locations hold the next Lin state's frame at every location the block does
not destroy or defines, the machine is matched to a state related to the next Lin state up to dead
locations. -/
theorem sim_leg_kill
    {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn}
    {f : Asm.Fn A} {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    {ins : Lin.Instr} (hi : fn.code[s.pc]? = some ins)
    (hclob : ClobOk C P) {b : List A.SInstr} (hblk : f.blocks[s.pc]? = some b)
    (hsp : A.isa.sp m'.regs = A.isa.sp m.regs) (hF : Memory.Frame m.mem m'.mem)
    (hpc' : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A b))
    (hB : C.regOk symTab m'.regs)
    (hw : m'.world = s'.world) (hh : s'.world.halted = false) (hfn : s'.fn = s.fn)
    (hst : s'.stack = s.stack) (hpc : s'.pc = s.pc + 1)
    (hS : ∀ y, y < fn.frame → (C.kill ins y = false ∨ RegAlloc.Live.defs P ins y = true) →
      locVal C lo m' j y = s'.frame y)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.fw fn → word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P symTab lo m'.mem s'.mem) (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    ∃ s'', (C.flex P).R s' s'' ∧ MatchAt C P AP symTab lo N s'' m' fn f a j := by
  refine ⟨_, ?_, sim_leg (s' := { s' with frame := killFrame C P ins lo m' j s'.frame })
    hM hblk (pc_lt hi) hsp hF hpc' hB hw hh hfn hst hpc (locsOk_kill hS) hsave hc hreg hD hra⟩
  obtain ⟨fn', pc', fr', st', mem', w', clk'⟩ := s'
  simp only at hfn hpc ⊢
  subst hfn hpc
  exact R_killFrame hclob hM.hfn hi m' j

/-- The relation back in the caller after a call whose sequence destroys the locations of
`C.kill`: `matchAt_ret`, where the caller's locations must hold the next frame `fr` only where the
call does not destroy them or defines them (its results), and the machine is matched to a state
related to the next Lin state up to dead locations. -/
theorem matchAt_ret_kill {s : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) {fa : Lin.Fn} (hfa : P.funs[act.fn]? = some fa)
    {fc : Asm.Fn A} (hfc : AP.funs[act.fn]? = some fc) {addr : UInt64}
    (haddr : symTab fc.name = some addr) (hpcL : act.pc ≤ fa.code.length) {j' : Nat}
    (hj : j' = j + C.next fn) (arrive : Arrival C symTab lo N m m' addr (fc.labelOff act.pc) j')
    (hclob : ClobOk C P) {ins : Lin.Instr}
    (h0 : 0 < act.pc) (hcall : fa.code[act.pc - 1]? = some ins) {fr : Flat.Frame}
    (hL : ∀ y, y < fa.frame → (C.kill ins y = false ∨ RegAlloc.Live.defs P ins y = true) →
      locVal C lo m' j' y = fr y)
    (hsave : ∀ x, x < min C.k fa.frame → x < C.fw fa → word m'.mem lo (j' + x) = word m.mem lo (j' + x))
    (hc : ∀ i, j' + C.fw fa ≤ i → i < N → word m'.mem lo i = word m.mem lo i)
    (hreg : ∀ x, x < C.k → C.saves P act.fn x = false →
      C.reg m'.regs x = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x) :
    ∃ s'', (C.flex P).R ⟨act.fn, act.pc, fr, st, s.mem, s.world, s.clock⟩ s'' ∧
      MatchAt C P AP symTab lo N s'' m' fa fc addr j' := by
  refine ⟨_, ?_, matchAt_ret hM hst hfa hfc haddr hpcL hj arrive
    (locsOk_kill hL) hsave hc hreg⟩
  obtain ⟨p, hp⟩ : ∃ p, act.pc = p + 1 := ⟨act.pc - 1, by omega⟩
  rw [hp] at hcall ⊢
  exact R_killFrame hclob hfa hcall m' j'

end Millipede.Sel
