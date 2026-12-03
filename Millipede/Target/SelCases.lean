module

public import Millipede.Target.SelBlocks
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
  `Cases` and the entry sequence, for a program whose functions all have code, select to code of
  positive size and are loaded at distinct addresses. Under these conditions the fill that the
  machine run reads at a direct call is the callee's (`ownFill_ok`), so each call meets the stack
  oracle (`callFill_of_run`).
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

/-- The program's own functions that have code lie at pairwise distinct addresses: for two
different indices below `P.funs.length`, two Asm functions of positive size have different
symbol addresses. The selector's extra functions, such as runtime helpers, are not own
functions. This is proof-only evidence, which the loader's layout provides. -/
def OwnDistinct : Prop :=
  ∀ (i j : Nat) (f g : Asm.Fn A) (a b : UInt64), i < P.funs.length → j < P.funs.length → i ≠ j →
    AP.funs[i]? = some f → AP.funs[j]? = some g → 0 < Asm.seqSize A f.code →
    0 < Asm.seqSize A g.code → symTab f.name = some a → symTab g.name = some b → a ≠ b

/-- Every own function whose Lin code is not empty selects to Asm code of positive size, so that
its address is its own. This is proof-only evidence about a selected program. -/
def CodeSized : Prop :=
  ∀ (g : Nat) (gf : Lin.Fn) (fg : Asm.Fn A), P.funs[g]? = some gf → gf.code ≠ [] →
    AP.funs[g]? = some fg → 0 < Asm.seqSize A fg.code

variable {P AP} in
/-- A selection gives each function with code Asm code of positive size. -/
theorem select_codeSized {D : Selector A} (h : select D P = .ok AP) : CodeSized P AP :=
  fun g gf fg hg hc hf => by
    obtain ⟨-, -, -, hk, -⟩ := select_spec h
    obtain ⟨f, hf', hs⟩ := hk g gf hg
    rw [hf] at hf'; cases hf'
    exact hs.size hc

/-- An address is a call site of the program `AP` loaded at `symTab` when it lies within the code
of one of the program's own functions, the first `P.funs.length` of `AP`. The stub of an import has
no code, so no address is a call site of it, and in a link the code of an imported function, which
lies at the exporter's address, is not a call site of the importer. This is data. -/
def ownSite (pc : UInt64) : Bool :=
  (AP.funs.take P.funs.length).any fun g =>
    (symTab g.name).any fun a => decide ((pc - a).toNat < Asm.seqSize A g.code)

/-- The entry predicate of the machine run of a program `AP` loaded at `symTab`: a running state
counts when its `pc` is a call site of the program and the instruction there is a direct call to
the address of one of the program's own functions, which include the stubs of a module's imports,
so a call of an import counts as a call of a hooked callee does in Flat. The process's entry into
`main`, a jump to a function's first instruction, a call of a runtime helper or a C function, a
call made by imported code and a system call are not counted. This is data. -/
def ownEntry (t : MState A.isa.Regs) : Bool :=
  !t.world.halted && ownSite P AP symTab (A.isa.pc t.regs) && match A.isa.callAt t with
    | some x => (AP.funs.take P.funs.length).any fun g => symTab g.name == some x
    | none => false

variable {P AP symTab} in
/-- An address within the code of own function `fi`, loaded at `a`, is a call site of the
program. -/
theorem ownSite_of_code {fi off : Nat} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
    (hfn : P.funs[fi]? = some fn) (hf : AP.funs[fi]? = some f) (ha : symTab f.name = some a)
    (hoff : off < Asm.seqSize A f.code) : ownSite P AP symTab (a + UInt64.ofNat off) = true := by
  have hfi : fi < P.funs.length := (List.getElem?_eq_some_iff.1 hfn).1
  simp only [ownSite, List.any_eq_true]
  refine ⟨f, List.mem_iff_getElem?.2 ⟨fi, by rw [List.getElem?_take, ite_eq_left hfi]; exact hf⟩, ?_⟩
  rw [ha, Option.any_some, decide_eq_true_eq, show a + UInt64.ofNat off - a = UInt64.ofNat off by grind,
    UInt64.toNat_ofNat']
  have := Nat.mod_le off (2 ^ 64); omega

variable {P AP symTab} in
/-- An address within block `l` of own function `fi`, loaded at `a`, is a call site of the
program. Its distance from `a` is below the block's end, which is at most the function's size. -/
theorem ownSite_of_block {fi l off : Nat} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
    {b : List A.SInstr} (hfn : P.funs[fi]? = some fn) (hf : AP.funs[fi]? = some f)
    (ha : symTab f.name = some a) (hb : f.blocks[l]? = some b) (hoff : off < Asm.seqSize A b) :
    ownSite P AP symTab (a + UInt64.ofNat (f.labelOff l) + UInt64.ofNat off) = true := by
  -- the block ends at the next label, which is at most the function's size
  have hend : f.labelOff l + Asm.seqSize A b ≤ Asm.seqSize A f.code := by
    rw [← labelOff_succ f hb, Asm.Fn.labelOff, Asm.Fn.code, Asm.seqSize_append]
    have := Asm.blocksOff_le f.blocks (l + 1); omega
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  exact ownSite_of_code hfn hf ha (by omega)

variable {P AP symTab} in
/-- A state that is halted or not at a direct call is not a counted entry. -/
theorem ownEntry_of_callAt {t : MState A.isa.Regs}
    (h : t.world.halted = false → A.isa.callAt t = none) : ownEntry P AP symTab t = false := by
  cases hh : t.world.halted
  · simp [ownEntry, hh, h hh]
  · simp [ownEntry, hh]

variable {P AP symTab} in
/-- A direct call whose target is the address of no own function, such as a call of a C function
placed apart from the program's symbols, is not a counted entry. -/
theorem ownEntry_of_target {t : MState A.isa.Regs} {x : UInt64} (hcall : A.isa.callAt t = some x)
    (hx : ∀ g ∈ AP.funs.take P.funs.length, symTab g.name ≠ some x) :
    ownEntry P AP symTab t = false := by
  simp only [ownEntry, hcall, Bool.and_eq_false_iff, List.any_eq_false, beq_iff_eq]
  exact .inr hx

/-- The fact `X`, together with `Y` when `own` is set. A case of a Lin step states that its leg runs
own code as such a `Y`, so a selector whose cases do not prove it sets `own` to `false`. -/
def AndOwn (own : Bool) (X Y : Prop) : Prop :=
  match own with
  | false => X
  | true => X ∧ Y

theorem AndOwn.left {own : Bool} {X Y : Prop} (h : AndOwn own X Y) : X := by
  cases own
  · exact h
  · exact h.1

theorem AndOwn.right {own : Bool} {X Y : Prop} (h : AndOwn own X Y) (ho : own = true) : Y := by
  subst ho; exact h.2

theorem AndOwn.mk {own : Bool} {X Y : Prop} (hx : X) (hy : own = true → Y) : AndOwn own X Y := by
  cases own
  · exact hx
  · exact ⟨hx, hy rfl⟩

theorem AndOwn.map {own : Bool} {X Y X' Y' : Prop} (f : X → X') (g : Y → Y') (h : AndOwn own X Y) :
    AndOwn own X' Y' :=
  .mk (f h.left) fun ho => g (h.right ho)

/-- The leg of a step that runs `n` machine steps from `(m, c)` passes no counted entry before its
end. This is proof-only evidence. -/
abbrev Quiet (oracle : Oracle) (m : MState A.isa.Regs) (c n : Nat) : Prop :=
  RunBefore abi oracle (fun x => ownEntry P AP symTab x = false) (m, c) n

/-- Every state of the leg that runs `n` machine steps from `(m, c)`, before its end, is at a call
site of the program, so the leg runs the program's own code until it reaches its end. This is
proof-only evidence. -/
abbrev OwnBefore (oracle : Oracle) (m : MState A.isa.Regs) (c n : Nat) : Prop :=
  RunBefore abi oracle (fun x => ownSite P AP symTab (A.isa.pc x.regs) = true) (m, c) n

variable {abi C P AP symTab lo N} in
/-- A leg from a related state whose states before its end lie in the code of the running block
runs own code until its end. -/
theorem ownBefore_of_block {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {b : List A.SInstr}
    (hb : f.blocks[s.pc]? = some b) {oracle : Oracle} {c n : Nat}
    (h : RunBefore abi oracle (PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A b)) (m, c) n) :
    OwnBefore abi P AP symTab oracle m c n :=
  h.mono fun _ ⟨_, hoff, he⟩ => he ▸ ownSite_of_block hM.hfn hM.hf hM.addr hb hoff

/-- One Lin step of an instruction satisfying `pred`, under an oracle of `C.oracleOk`, from
related states, takes exactly
`cnt fn ins` machine steps to related states or to two halted states. It takes none only when
the silent instructions ahead decrease, and the stack pointer stays within the bound
throughout. When `own` is set, every state of the run before its end is at an own call site. -/
def StepOk (pred : Lin.Instr → Prop) (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), C.oracleOk oracle →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    Lin.step costModel P oracle s = some s' →
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ fn f a j, MatchAt C P AP symTab lo N s' m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      n = cnt fn ins ∧ AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n)

/-- A step in the running activation takes `cnt fn ins` machine steps, at least one, that keep
the stack pointer, to a state related to the next Lin state with the same frame word. When `own`
is set, every state of the run before its end is at an own call site. -/
def LocalOk (pred : Lin.Instr → Prop) (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr),
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    ins.memOk s.blocks s.frame = true →
    0 < cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) (cnt fn ins) = some (m', c + cnt fn ins) ∧
      MatchAt C P AP symTab lo N ((Lin.exec costModel oracle P fn ins s).getD s) m' fn f a j ∧
      AndOwn own (RunAll abi oracle (fun x => A.isa.sp x.regs = A.isa.sp m.regs) (m, c) (cnt fn ins))
        (OwnBefore abi P AP symTab oracle m c (cnt fn ins))

/-- A halting step, under an oracle that satisfies `Q`, takes `cnt fn ins` machine steps, at
least one, to a halted state with the next Lin state's world, which has halted too. Every state
of the run has its stack pointer at most `w` bytes below the related state's, which is at least
`w` bytes above the bottom of the stack region. When `own` is set, every state of the run before its
end is at an own call site. -/
def HaltOk (pred : Lin.Instr → Prop) (w : Nat := 0) (Q : Oracle → Prop := fun _ => True)
    (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), Q oracle → w ≤ 8 * j →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    0 < cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) (cnt fn ins) = some (m', c + cnt fn ins) ∧
      ((Lin.exec costModel oracle P fn ins s).getD s).world.halted = true ∧
      m'.world = ((Lin.exec costModel oracle P fn ins s).getD s).world ∧
      RunAll abi oracle (SpWin w m) (m, c) (cnt fn ins) ∧
      AndOwn own (Quiet abi P AP symTab oracle m c (cnt fn ins)) (OwnBefore abi P AP symTab oracle m c (cnt fn ins))

/-- One Lin step up to dead locations, the form of the fields of `Cases`. It is `StepOk`, except
that the machine may reach a state related to one that differs from the next Lin state only in
dead locations, such as a location a call left unsaved, that the count `cnt i pc fn ins` may
depend on the position, and that the oracle must satisfy `C.oracleOk`. -/
def StepOkAt (F : RegAlloc.Flex P) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat)
    (pred : Lin.Instr → Prop) (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), C.oracleOk oracle →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    Lin.step costModel P oracle s = some s' →
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s'', F.R s' s'' ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s'' m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      n ≤ cnt s.fn s.pc fn ins ∧
      AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n)

/-- The stack oracle's next fill agrees with machine state `t` for a callee `gf`. The fill's gap is
the bytes from the callee's block down to `t`'s stack pointer, its drop is the bytes from the
callee's frame word up to its block, and each byte of the callee's block is the machine's byte
there. This is proof-only evidence. -/
def FillAt (b : Blocks) (gf : Lin.Fn) (t : MState A.isa.Regs) : Prop :=
  (b.oracle b.calls).gap = 8 * (C.next gf - C.off gf) ∧ (b.oracle b.calls).drop = 8 * C.off gf ∧
    ∀ off, off < gf.data → (b.oracle b.calls).bytes off =
      t.mem.bytes (A.isa.sp t.regs - UInt64.ofNat (8 * (C.next gf - C.off gf)) + UInt64.ofNat off)

/-- A call that Lin state `s` makes from machine state `(m, c)` meets the stack oracle at the
leg's first counted entry. When the leg's first `n` steps pass no counted entry and reach a running
state `t` at a call site of the program whose instruction is a direct call to the address of own
function `g`, which has code, `t` agrees with the fill as `FillAt` says. This is proof-only evidence, which the run's own oracle
provides, because `t` is the leg's first counted entry. -/
def CallFill (oracle : Oracle) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat) : Prop :=
  ∀ (g : Nat) (gf : Lin.Fn) (fg : Asm.Fn A) (ag : UInt64) (n : Nat) (t : MState A.isa.Regs),
    P.funs[g]? = some gf → gf.code ≠ [] → AP.funs[g]? = some fg → symTab fg.name = some ag →
    (M abi).run oracle (m, c) n = some (t, c + n) → Quiet abi P AP symTab oracle m c n →
    t.world.halted = false → ownSite P AP symTab (A.isa.pc t.regs) = true →
    A.isa.callAt t = some ag → FillAt C s.blocks gf t

/-- The machine run from `m₀` under the world oracle `oracle`, as the stack-oracle construction
sees it: the state after `k` steps is the machine state with clock `k`, `entry` says which states
are counted entries and `fillOf` reads a fill from a counted entry. This is data. -/
def machRun (oracle : Oracle) (entry : (M abi).State → Bool) (fillOf : (M abi).State → Fill)
    (m₀ : MState A.isa.Regs) : MachineRun (M abi).State :=
  ⟨MachineRun.ofStep ((M abi).step oracle) (m₀, 0), entry, fillOf⟩

/-- The fill that a counted entry of the program's machine run reads: for a call of the own
function at index `g`, the first own function of positive size at the call's target, whose Lin
function is `gf`, the gap is `gf`'s activation size in bytes and
the bytes are the machine's bytes of the callee's block, which ends that many bytes below the
stack pointer. A call of an own function with no function of positive size at its target, such as
an import's stub, reads a gap of the first such callee's data size and a zero drop. Any other state
reads the default fill. This is data. -/
def ownFill (t : MState A.isa.Regs) : Fill :=
  match A.isa.callAt t with
  | some x => match (AP.funs.take P.funs.length).findIdx?
      (fun g => decide (0 < Asm.seqSize A g.code) && symTab g.name == some x) with
    | some g => match P.funs[g]? with
      | some gf => { gap := 8 * (C.next gf - C.off gf), drop := 8 * C.off gf, bytes := fun off =>
          t.mem.bytes (A.isa.sp t.regs - UInt64.ofNat (8 * (C.next gf - C.off gf)) + UInt64.ofNat off) }
      | none => default
    | none => match (AP.funs.take P.funs.length).findIdx? (fun g => symTab g.name == some x) with
      | some g => match P.funs[g]? with
        | some gf => { gap := gf.data, drop := 0, bytes := fun _ => 0 }
        | none => default
      | none => default
  | none => default

/-- The machine run of the selected program from `m₀` under the world oracle `oracle`, which counts
the program's own direct calls and reads their fills by `ownFill`. Its stack oracle is Lin's in the
simulation. This is data. -/
def ownRun (oracle : Oracle) (m₀ : MState A.isa.Regs) : MachineRun (M abi).State :=
  machRun abi oracle (fun t => ownEntry P AP symTab t.1) (fun t => ownFill C P AP symTab t.1) m₀

/-- A related pair sits in the machine run `run`: the machine state `t` is the run's state at
index `t.2`, its clock, and Lin's block state uses the run's oracle with as many calls as the run
has counted entries before that index. This is proof-only evidence, the invariant that the
simulation carries so that a call case can discharge `CallFill` by `MachineRun.oracle_at`. -/
structure RunAt (run : MachineRun (M abi).State) (s : Lin.State) (t : (M abi).State) : Prop where
  /-- the machine state is the run's state at the index of its clock -/
  state : run.state t.2 = some t
  /-- Lin's stack oracle is the run's -/
  oracle : s.blocks.oracle = run.oracle
  /-- Lin has made as many calls as the run has counted entries before this index -/
  calls : s.blocks.calls = run.entryCount t.2

/-- A fill reader agrees with the callee at every direct call to an own function that has code:
the fill read at such a state is the callee's activation size in bytes and the bytes of its block,
which ends that many bytes below the stack pointer. This is proof-only evidence, which `ownFill`
meets when own functions lie at distinct addresses (`ownFill_ok`). -/
def FillOk (fillOf : (M abi).State → Fill) : Prop :=
  ∀ (g : Nat) (gf : Lin.Fn) (fg : Asm.Fn A) (ag : UInt64) (t : (M abi).State),
    P.funs[g]? = some gf → gf.code ≠ [] → AP.funs[g]? = some fg → symTab fg.name = some ag →
    A.isa.callAt t.1 = some ag → fillOf t =
      { gap := 8 * (C.next gf - C.off gf), drop := 8 * C.off gf, bytes := fun off =>
          t.1.mem.bytes (A.isa.sp t.1.regs - UInt64.ofNat (8 * (C.next gf - C.off gf)) + UInt64.ofNat off) }

variable {C P AP symTab} in
/-- `ownFill` agrees with the callee at every direct call to an own function that has code, when
own functions of positive size lie at distinct addresses and every own function with code has
positive size. The search finds the callee, because no earlier own function of positive size has
its address. -/
theorem ownFill_ok (hd : OwnDistinct P AP symTab) (hz : CodeSized P AP) :
    FillOk abi C P AP symTab (fun t => ownFill C P AP symTab t.1) := by
  intro g gf fg ag t hgf hc hfg hag hcall
  have hg : g < P.funs.length := (List.getElem?_eq_some_iff.1 hgf).1
  have hpos : 0 < Asm.seqSize A fg.code := hz g gf fg hgf hc hfg
  -- the callee is the first own function of positive size at its address
  have hfind : (AP.funs.take P.funs.length).findIdx?
      (fun h => decide (0 < Asm.seqSize A h.code) && symTab h.name == some ag) = some g := by
    have hgl : g < (AP.funs.take P.funs.length).length := by
      have := (List.getElem?_eq_some_iff.1 hfg).1; simp; omega
    refine List.findIdx?_eq_some_iff_getElem.2 ⟨hgl, ?_, fun i hi => ?_⟩
    · have : (AP.funs.take P.funs.length)[g] = fg := by
        simp only [List.getElem_take]; exact (List.getElem?_eq_some_iff.1 hfg).2
      simp [this, hpos, hag]
    · simp only [List.getElem_take, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
      intro hp he
      exact hd i g _ fg ag ag (by omega) hg (by omega) (by simp) hfg hp hpos he hag rfl
  simp only [ownFill, hcall, hfind, hgf]

/-- A fill reader agrees with the callee at every direct call to an own function without code, such
as the stub of an import: the fill's gap is the callee's data size and its drop is zero, so the
callee's block would end at its caller's `below`. This is proof-only evidence, which `ownFill`
meets when no other own function shares the callee's address and the callee's Asm code is
empty (`ownFill_import`). -/
def ImportFillOk (fillOf : (M abi).State → Fill) : Prop :=
  ∀ (g : Nat) (gf : Lin.Fn) (fg : Asm.Fn A) (ag : UInt64) (t : (M abi).State),
    P.funs[g]? = some gf → gf.code = [] → AP.funs[g]? = some fg → Asm.seqSize A fg.code = 0 →
    symTab fg.name = some ag → A.isa.callAt t.1 = some ag →
    (∀ i f, i < P.funs.length → i ≠ g → AP.funs[i]? = some f → symTab f.name ≠ some ag) →
    (fillOf t).gap = gf.data ∧ (fillOf t).drop = 0

variable {C P AP symTab} in
/-- `ownFill` gives the callee's data size as the gap and a zero drop at a call of an own function
with empty Asm code whose address no other own function has. No function of positive size lies at
the address, so the fallback search finds the callee. -/
theorem ownFill_import : ImportFillOk abi P AP symTab (fun t => ownFill C P AP symTab t.1) := by
  intro g gf fg ag t hgf _ hfg hz hag hcall hapart
  have hg : g < P.funs.length := (List.getElem?_eq_some_iff.1 hgf).1
  have hgl : g < (AP.funs.take P.funs.length).length := by
    have := (List.getElem?_eq_some_iff.1 hfg).1; simp; omega
  have hget : (AP.funs.take P.funs.length)[g] = fg := by
    simp only [List.getElem_take]; exact (List.getElem?_eq_some_iff.1 hfg).2
  -- an own function at `ag` other than the callee does not exist
  have hother : ∀ i (hi : i < (AP.funs.take P.funs.length).length), i ≠ g →
      symTab (AP.funs.take P.funs.length)[i].name ≠ some ag := fun i hi hne => by
    simp only [List.length_take] at hi
    exact hapart i _ (by omega) hne (by simp only [List.getElem_take]; exact List.getElem?_eq_getElem (by omega))
  -- the search for a function of positive size fails, the fallback search finds the callee
  have hnone : (AP.funs.take P.funs.length).findIdx?
      (fun h => decide (0 < Asm.seqSize A h.code) && symTab h.name == some ag) = none := by
    refine List.findIdx?_eq_none_iff_findIdx_eq.2 ?_
    refine List.findIdx_eq_length.2 fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases hig : i = g
    · subst hig; simp [hget, hz]
    · have := hother i hi hig; simp only [List.getElem_take] at this; simp [this]
  have hfind : (AP.funs.take P.funs.length).findIdx? (fun h => symTab h.name == some ag) = some g :=
    List.findIdx?_eq_some_iff_getElem.2 ⟨hgl, by simp [hget, hag], fun i hi => by
      simpa only [beq_iff_eq] using hother i (by omega) (by omega)⟩
  simp only [ownFill, hcall, hnone, hfind, hgf, and_self]

/-- The counted entries of a step's leg of `n` machine steps from `(m, c)`, for the instruction at
Lin state `s` in function `fn`: a state of the leg before its end is a counted entry only when the
instruction is a call, a call's leg has one, and it has at most one. This is proof-only evidence,
the form in which `runAt_step` takes it. -/
structure LegEntries (oracle : Oracle) (fn : Lin.Fn) (s : Lin.State) (m : MState A.isa.Regs)
    (c n : Nat) : Prop where
  /-- only a call's leg passes a counted entry -/
  only : ∀ n' t', n' < n → (M abi).run oracle (m, c) n' = some (t', c + n') →
    ownEntry P AP symTab t' = true → ∃ g args d, fn.code[s.pc]? = some (.call g args d)
  /-- a call's leg passes one -/
  call : ∀ g args d, fn.code[s.pc]? = some (.call g args d) → ∃ n' t', n' < n ∧
    (M abi).run oracle (m, c) n' = some (t', c + n') ∧ ownEntry P AP symTab t' = true
  /-- it passes at most one -/
  once : ∀ n₁ n₂ t₁ t₂, n₁ < n → n₂ < n → (M abi).run oracle (m, c) n₁ = some (t₁, c + n₁) →
    (M abi).run oracle (m, c) n₂ = some (t₂, c + n₂) → ownEntry P AP symTab t₁ = true →
    ownEntry P AP symTab t₂ = true → n₁ = n₂

/-- `StepOkAt` given that a call meets the stack oracle, the form of the call case. -/
def StepOkFill (F : RegAlloc.Flex P) (cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat)
    (pred : Lin.Instr → Prop) (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), C.oracleOk oracle →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    CallFill abi C P AP symTab oracle s m c →
    Lin.step costModel P oracle s = some s' →
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s'', F.R s' s'' ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s'' m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      n ≤ cnt s.fn s.pc fn ins ∧
      AndOwn own (LegEntries abi P AP symTab oracle fn s m c n) (OwnBefore abi P AP symTab oracle m c n)

variable {abi P AP symTab} in
/-- A leg whose states all keep one stack pointer is quiet, because a direct call moves it. -/
theorem quiet_of_keep (hl : A.isa.Laws) {oracle : Oracle} {m t : MState A.isa.Regs} {c n : Nat}
    {v : UInt64} (hrun : (M abi).run oracle (m, c) n = some (t, c + n))
    (hall : RunAll abi oracle (fun y => A.isa.sp y.regs = v) (m, c) n) :
    Quiet abi P AP symTab oracle m c n :=
  fun k hk t' ht => ownEntry_of_callAt (RunBefore.of_keep hl hrun hall k hk t' ht)

variable {abi P AP symTab} in
/-- A leg with no direct call before its end is quiet. -/
theorem quiet_of_noCall {oracle : Oracle} {m : MState A.isa.Regs} {c n : Nat}
    (h : RunBefore abi oracle NoCall (m, c) n) : Quiet abi P AP symTab oracle m c n :=
  fun k hk t' ht => ownEntry_of_callAt (h k hk t' ht)

variable {abi P AP symTab} in
/-- A leg of no steps is quiet. -/
theorem quiet_zero {oracle : Oracle} {m : MState A.isa.Regs} {c : Nat} :
    Quiet abi P AP symTab oracle m c 0 :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- A state at no direct call that, when `own` is set, lies in the `len` bytes from `base`. The
states of a leg before its end are so when the leg runs code of one block and `own` asks for the
block's range. -/
def OwnIn (own : Bool) (base : UInt64) (len : Nat) (x : MState A.isa.Regs) : Prop :=
  NoCall x ∧ (own = true → PcIn base len x)

variable {abi C P AP symTab lo N} in
/-- A leg from a related state whose states before its end are at no direct call and, when `own`
is set, lie in the code of the running block is quiet and, when `own` is set, runs own code. -/
theorem andOwn_of_ownIn {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {b : List A.SInstr}
    (hb : f.blocks[s.pc]? = some b) {oracle : Oracle} {c n : Nat} {own : Bool}
    (h : RunBefore abi oracle (OwnIn own (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A b)) (m, c) n) :
    AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n) :=
  .mk (quiet_of_noCall (h.mono fun _ h => h.1)) fun ho =>
    ownBefore_of_block hM hb (h.mono fun _ h => h.2 ho)

variable {abi C P AP symTab lo N} in
/-- A leg from a related state whose states before its end are at no direct call and lie in the
code of the running block is quiet and runs own code. -/
theorem andOwn_of_block {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {b : List A.SInstr}
    (hb : f.blocks[s.pc]? = some b) {oracle : Oracle} {c n : Nat} {own : Bool}
    (h : RunBefore abi oracle
      (fun x => NoCall x ∧ PcIn (a + UInt64.ofNat (f.labelOff s.pc)) (Asm.seqSize A b) x) (m, c) n) :
    AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n) :=
  andOwn_of_ownIn hM hb (h.mono fun _ h => ⟨h.1, fun _ => h.2⟩)

variable {abi P AP symTab} in
/-- Every leg of no steps runs own code before its end. -/
theorem andOwn_zero {X : Prop} {oracle : Oracle} {m : MState A.isa.Regs} {c : Nat} {own : Bool}
    (hx : X) : AndOwn own X (OwnBefore abi P AP symTab oracle m c 0) :=
  .mk hx fun _ _ hk => absurd hk (Nat.not_lt_zero _)

variable {abi P AP symTab} in
/-- A quiet leg of an instruction that is not a call has the entries of `LegEntries`: none. -/
theorem LegEntries.of_quiet {oracle : Oracle} {fn : Lin.Fn} {s : Lin.State} {m : MState A.isa.Regs}
    {c n : Nat} (hnc : ∀ g args d, fn.code[s.pc]? ≠ some (.call g args d))
    (hq : Quiet abi P AP symTab oracle m c n) : LegEntries abi P AP symTab oracle fn s m c n where
  only n' t' hn' ht he := by rw [hq n' hn' _ ht] at he; cases he
  call g args d h := absurd h (hnc g args d)
  once n₁ _ t₁ _ h₁ _ ht₁ _ he₁ _ := by rw [hq n₁ h₁ _ ht₁] at he₁; cases he₁

variable {abi P AP symTab} in
/-- A call's leg has the entries of `LegEntries` when its first `n₁` steps are quiet, its state
there is a counted entry, and no state after it before the leg's end is at a direct call. -/
theorem LegEntries.of_call {oracle : Oracle} {fn : Lin.Fn} {s : Lin.State} {m t : MState A.isa.Regs}
    {c n₁ n₂ g d : Nat} {args} (hn₂ : 0 < n₂) (hi : fn.code[s.pc]? = some (.call g args d))
    (hr : (M abi).run oracle (m, c) n₁ = some (t, c + n₁)) (hq : Quiet abi P AP symTab oracle m c n₁)
    (he : ownEntry P AP symTab t = true)
    (hafter : ∀ k, 0 < k → k < n₂ → ∀ u, (M abi).run oracle (t, c + n₁) k = some u → NoCall u.1) :
    LegEntries abi P AP symTab oracle fn s m c (n₁ + n₂) := by
  -- every counted entry of the leg is its state at `n₁`
  have key : ∀ k t', k < n₁ + n₂ → (M abi).run oracle (m, c) k = some t' →
      ownEntry P AP symTab t'.1 = true → k = n₁ := by
    intro k t' hk ht he'
    by_cases hk1 : k < n₁
    · rw [hq k hk1 t' ht] at he'; cases he'
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk1)
      rw [Sem.run_add_of hr] at ht
      cases d' with
      | zero => rfl
      | succ d' =>
        rw [ownEntry_of_callAt (hafter (d' + 1) (by omega) (by omega) t' ht)] at he'; cases he'
  exact ⟨fun _ _ _ _ _ => ⟨g, args, d, hi⟩, fun g' args' d' h => ⟨n₁, t, by
      rw [hi] at h; cases h; omega, hr, he⟩,
    fun n₁' n₂' t₁ t₂ h₁ h₂ ht₁ ht₂ he₁ he₂ =>
      (key n₁' _ (by omega) ht₁ he₁).trans (key n₂' _ (by omega) ht₂ he₂).symm⟩

variable {abi C P AP symTab lo N} in
/-- A step that needs no oracle fact and is not a call meets `StepOkFill`. -/
theorem StepOkAt.fill {F : RegAlloc.Flex P} {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat}
    {pred : Lin.Instr → Prop} {own : Bool} (h : StepOkAt abi C P AP symTab lo N F cnt pred own)
    (hnc : ∀ i, pred i → ∀ g args d, i ≠ .call g args d) :
    StepOkFill abi C P AP symTab lo N F cnt pred own := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp _ hs
  obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ := h oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  exact ⟨n, m', h1, h2, h3, h4, h5, h6.map (LegEntries.of_quiet
    (fun g args d e => hnc ins hp g args d (Option.some.inj (hi.symm.trans e)))) id⟩

/-- `LocalOk` up to dead locations, for a block that destroys locations, such as a system call.
Under an oracle that satisfies `Q`, the machine takes at least one and at most `cnt fn ins` steps
to a state related to one that agrees with the next Lin state on the locations live there, as the
validated live sets say. Every state of the run has its stack pointer at most `w` bytes below the
related state's, which is at least `w` bytes above the bottom of the stack region. When `own` is
set, every state of the run before its end is at an own call site. -/
def LocalOkK (pred : Lin.Instr → Prop) (w : Nat := 0) (Q : Oracle → Prop := fun _ => True)
    (own : Bool := false) : Prop :=
  ∀ (oracle : Oracle) (costModel : CostModel) (s : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64) (j : Nat) (ins : Lin.Instr), Q oracle → w ≤ 8 * j →
    MatchAt C P AP symTab lo N s m fn f a j → fn.code[s.pc]? = some ins → pred ins →
    ins.memOk s.blocks s.frame = true →
    ∃ n, 0 < n ∧ n ≤ cnt fn ins ∧ ∃ m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      (∃ s'', (C.flex P).R ((Lin.exec costModel oracle P fn ins s).getD s) s'' ∧
        MatchAt C P AP symTab lo N s'' m' fn f a j) ∧
      RunAll abi oracle (SpWin w m) (m, c) n ∧
      AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n)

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
structure Cases (D : Selector A) (cOk : Bool := false) (own : Bool := false) : Prop where
  mov : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ x o, i = .mov x o) own
  bin : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ op x a b, i = .bin op x a b) own
  load : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ w x a off, i = .load w x a off) own
  store : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ w a off b, i = .store w a off b) own
  jmp : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ l, i = .jmp l) own
  jz : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ o l, i = .jz o l) own
  jcmp : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ cs l, i = .jcmp cs l) own
  call : StepOkFill abi C P AP symTab lo N F cnt (fun i => ∃ g args d, i = .call g args d ∧ HasCode P g) own
  ret : StepOkAt abi C P AP symTab lo N F cnt (fun i => i = .ret) own
  exit : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ x o, i = .ext "exit" true x [.word o]) own
  write : StepOkAt abi C P AP symTab lo N F cnt (fun i =>
    ∃ x o bs, i = .ext "write" false x [.word o, .bytes bs]) own
  writeMem : StepOkAt abi C P AP symTab lo N F cnt (fun i =>
    ∃ x o p l, i = .ext "write" false x [.word o, .mem p l]) own
  read : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ x o, i = .ext "read" false x [.word o, .out 1]) own
  readMem : StepOkAt abi C P AP symTab lo N F cnt (fun i =>
    ∃ x o p l, i = .ext "read" false x [.word o, .outMem p l]) own
  /-- A `tick` is selected to no code and costs nothing. -/
  tick : ∀ i pc fn t, cnt i pc fn (.tick t) = 0 ∧
    ∀ i pc b d, D.instr P i pc fn (.tick t) = .ok (b, d) → b = []
  block : StepOkAt abi C P AP symTab lo N F cnt (fun i => ∃ x, i = .block x) own
  /-- Every extern call the selector accepts is a system call of one of the five shapes, or a call
  of a C function when `cOk` is set. -/
  ext : ∀ i pc fn sym nr x args cs b d, D.instr P i pc fn (.ext sym nr x args cs) = .ok (b, d) →
    (cs = none ∧ ExtShape sym nr args) ∨ (cOk = true ∧ cs.isSome = true)

end Statements

variable {A : Asm.Arch} {abi : Abi A.isa} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat} {cnt : Lin.Fn → Lin.Instr → Nat}

/-! ## The run's counted entries -/

/-- A machine step advances the clock by one, or stutters from a halted state. -/
theorem M_step_clock {oracle : Oracle} {t t' : (M abi).State} (h : (M abi).step oracle t = some t') :
    t'.2 = t.2 + 1 ∨ t' = t := by
  by_cases hh : t.1.world.halted = true
  · rw [M_step_halted abi hh] at h; exact .inr (Option.some.inj h).symm
  · simp only [M, Asm.msem, hh, Bool.false_eq_true, ite_false] at h
    cases hs : A.isa.step (abi.trap oracle) t.1 <;> simp [hs] at h
    cases h; exact .inl rfl

/-- A run's clock grows by at most its number of steps. -/
theorem M_run_clock_le {oracle : Oracle} : ∀ {t t' : (M abi).State} {n : Nat},
    (M abi).run oracle t n = some t' → t'.2 ≤ t.2 + n
  | t, t', 0, h => by simp only [Sem.run_zero, Option.some.injEq] at h; subst h; omega
  | t, t', n + 1, h => by
    rw [Sem.run_succ] at h
    cases hs : (M abi).step oracle t with
    | none => rw [hs] at h; cases h
    | some t₁ =>
      rw [hs, Option.bind_some] at h
      have := M_run_clock_le h
      rcases M_step_clock hs with e | rfl <;> omega

/-- A run whose clock advances by its full number of steps does so at every earlier point. -/
theorem M_run_mid {oracle : Oracle} {m m' : MState A.isa.Regs} {c n n' : Nat}
    (h : (M abi).run oracle (m, c) n = some (m', c + n)) (hn : n' ≤ n) :
    ∃ t, (M abi).run oracle (m, c) n' = some (t, c + n') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Sem.run_add (S := M abi) oracle (m, c) n' d] at h
  cases h1 : (M abi).run oracle (m, c) n' with
  | none => rw [h1] at h; cases h
  | some t₁ =>
    rw [h1, Option.bind_some] at h
    rcases t₁ with ⟨x, y⟩
    have e1 := M_run_clock_le h1
    have e2 := M_run_clock_le h
    simp only at e1 e2
    obtain rfl : y = c + n' := by omega
    exact ⟨x, rfl⟩

/-- A run from a state of the machine run continues the machine run. -/
theorem machRun_state_add {oracle : Oracle} {entry : (M abi).State → Bool}
    {fillOf : (M abi).State → Fill} {m₀ : MState A.isa.Regs} {k : Nat} {t : (M abi).State}
    (hk : (machRun abi oracle entry fillOf m₀).state k = some t) :
    ∀ {n : Nat} {t' : (M abi).State}, (M abi).run oracle t n = some t' →
      (machRun abi oracle entry fillOf m₀).state (k + n) = some t'
  | 0, t', h => by simp only [Sem.run_zero, Option.some.injEq] at h; subst h; exact hk
  | n + 1, t', h => by
    rw [Sem.run_add] at h
    cases h1 : (M abi).run oracle t n with
    | none => rw [h1] at h; cases h
    | some t₁ =>
      rw [h1, Option.bind_some, Sem.run_succ] at h
      have ih := machRun_state_add hk h1
      simp only [machRun] at ih ⊢
      rw [← Nat.add_assoc, MachineRun.ofStep_succ ((M abi).step oracle) (m₀, 0) (k + n), ih,
        Option.bind_some]
      cases hs : (M abi).step oracle t₁ with
      | none => rw [hs] at h; cases h
      | some t₂ => rw [hs, Option.bind_some, Sem.run_zero] at h; exact h

/-- With no counted entry in the `n` steps from `k`, the count at `k + n` is the count at `k`. -/
theorem entryCount_none {α : Type} (run : MachineRun α) {k : Nat} :
    ∀ {n : Nat}, (∀ i, i < n → run.entryAt (k + i) = false) →
      run.entryCount (k + n) = run.entryCount k
  | 0, _ => rfl
  | n + 1, h => by
    rw [← Nat.add_assoc, run.entryCount_succ_of_not_entry (h n (by omega)),
      entryCount_none run fun i hi => h i (by omega)]

/-- With exactly one counted entry, at step `i₀`, in the `n` steps from `k`, the count grows by one. -/
theorem entryCount_one {α : Type} (run : MachineRun α) {k n i₀ : Nat} (hi₀ : i₀ < n)
    (h₀ : run.entryAt (k + i₀) = true) (h : ∀ i, i < n → i ≠ i₀ → run.entryAt (k + i) = false) :
    run.entryCount (k + n) = run.entryCount k + 1 := by
  -- no entry before `i₀`, the entry, and no entry after it
  have h1 : run.entryCount (k + i₀) = run.entryCount k :=
    entryCount_none run fun i hi => h i (by omega) (by omega)
  have h3 : run.entryCount (k + i₀ + 1 + (n - i₀ - 1)) = run.entryCount (k + i₀ + 1) :=
    entryCount_none run fun i hi => by
      have := h (i₀ + 1 + i) (by omega) (by omega)
      rwa [show k + (i₀ + 1 + i) = k + i₀ + 1 + i by omega] at this
  rw [show k + n = k + i₀ + 1 + (n - i₀ - 1) by omega, h3, run.entryCount_succ_of_entry h₀, h1]

/-- A state of the machine run at index `k` is a counted entry at `k` when `entry` says so. -/
theorem machRun_entryAt {oracle : Oracle} {entry : (M abi).State → Bool}
    {fillOf : (M abi).State → Fill} {m₀ : MState A.isa.Regs} {k : Nat} {t : (M abi).State}
    (hk : (machRun abi oracle entry fillOf m₀).state k = some t) :
    (machRun abi oracle entry fillOf m₀).entryAt k = entry t := by
  simp only [MachineRun.entryAt, hk]; rfl

/-- A return keeps the call count. -/
theorem Blocks.calls_pop (b : Blocks) : b.pop.calls = b.calls := by
  unfold Blocks.pop; split <;> rfl

/-- A Lin step from a related state keeps the stack oracle, adds one to the call count for a call
and keeps it otherwise. -/
theorem step_blocks {s s' : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} {ins : Lin.Instr} {costModel : CostModel} {oracle : Oracle}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hi : fn.code[s.pc]? = some ins)
    (hs : Lin.step costModel P oracle s = some s') :
    s'.blocks.oracle = s.blocks.oracle ∧
      (∀ g args d, ins = .call g args d → s'.blocks.calls = s.blocks.calls + 1) ∧
      ((∀ g args d, ins ≠ .call g args d) → s'.blocks.calls = s.blocks.calls) := by
  obtain ⟨ins', hi', -, he⟩ := step_fetch_inv hM.run hM.hfn hs
  rw [hi] at hi'; cases hi'
  cases ins with
  | ret => cases hst : s.stack <;> simp [Lin.exec, hst] at he; subst he
           simp [Blocks.calls_pop, Blocks.oracle_pop]
  | call g args d => simp [Lin.exec] at he; subst he; simp [Blocks.push]
  | _ => simp [Lin.exec] at he; subst he; simp

/-- Each step of the simulation keeps the pair in the machine run. When the step's leg runs from
`(m, c)` to `(m', c + n)` and the run counts in it one entry for a call and none otherwise, Lin's
calls after the step are the run's entries before `c + n`. The run's count follows from
`entryCount_one` and `entryCount_none`, and Lin's from `step_blocks`. -/
theorem runAt_step {oracle : Oracle} {entry : (M abi).State → Bool} {fillOf : (M abi).State → Fill}
    {m₀ : MState A.isa.Regs} {costModel : CostModel} {s s' : Lin.State} {m m' : MState A.isa.Regs}
    {c n : Nat} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hR : RunAt abi (machRun abi oracle entry fillOf m₀) s (m, c))
    (hs : Lin.step costModel P oracle s = some s')
    (hrun : (M abi).run oracle (m, c) n = some (m', c + n))
    (honly : ∀ n' t', n' < n → (M abi).run oracle (m, c) n' = some (t', c + n') →
      entry (t', c + n') = true → ∃ g args d, fn.code[s.pc]? = some (.call g args d))
    (hcall : ∀ g args d, fn.code[s.pc]? = some (.call g args d) → ∃ n' t', n' < n ∧
      (M abi).run oracle (m, c) n' = some (t', c + n') ∧ entry (t', c + n') = true)
    (honce : ∀ n₁ n₂ t₁ t₂, n₁ < n → n₂ < n → (M abi).run oracle (m, c) n₁ = some (t₁, c + n₁) →
      (M abi).run oracle (m, c) n₂ = some (t₂, c + n₂) → entry (t₁, c + n₁) = true →
      entry (t₂, c + n₂) = true → n₁ = n₂) :
    RunAt abi (machRun abi oracle entry fillOf m₀) s' (m', c + n) := by
  obtain ⟨ins, hi, -, -⟩ := step_fetch_inv hM.run hM.hfn hs
  obtain ⟨hor, hcl, hncl⟩ := step_blocks hM hi hs
  have hc : s.blocks.calls = (machRun abi oracle entry fillOf m₀).entryCount c := hR.calls
  -- the entry flag at step `c + i` of the leg is `entry` of the leg's state there
  have hflag : ∀ i, i ≤ n → ∃ t, (M abi).run oracle (m, c) i = some (t, c + i) ∧
      (machRun abi oracle entry fillOf m₀).entryAt (c + i) = entry (t, c + i) := fun i hi' => by
    obtain ⟨t, ht⟩ := M_run_mid hrun hi'
    exact ⟨t, ht, machRun_entryAt (machRun_state_add hR.state ht)⟩
  refine ⟨machRun_state_add hR.state hrun, hor.trans hR.oracle, ?_⟩
  show s'.blocks.calls = (machRun abi oracle entry fillOf m₀).entryCount (c + n)
  by_cases hk : ∃ g args d, ins = .call g args d
  · -- a call: the leg's one entry
    obtain ⟨g, args, d, rfl⟩ := hk
    obtain ⟨n', t', hn', ht', he'⟩ := hcall g args d hi
    have h₀ : (machRun abi oracle entry fillOf m₀).entryAt (c + n') = true := by
      obtain ⟨t, ht, hf⟩ := hflag n' (by omega)
      rw [ht'] at ht; cases ht; rw [hf]; exact he'
    rw [hcl g args d rfl, hc, entryCount_one _ hn' h₀]
    intro i hi' hne
    obtain ⟨t, ht, hf⟩ := hflag i (by omega)
    rw [hf]; cases he : entry (t, c + i)
    · rfl
    · exact absurd (honce i n' t t' hi' hn' ht ht' he he') hne
  · -- any other instruction: no entry in the leg
    rw [hncl fun g args d e => hk ⟨g, args, d, e⟩, hc, entryCount_none]
    intro i hi'
    obtain ⟨t, ht, hf⟩ := hflag i (by omega)
    rw [hf]; cases he : entry (t, c + i)
    · rfl
    · obtain ⟨g, args, d, hg⟩ := honly i t hi' ht he
      rw [hi] at hg; cases hg; exact absurd ⟨g, args, d, rfl⟩ hk

/-- A call made from a pair that sits in the machine run meets the stack oracle, when the run's
fill reader agrees with callees. The leg's state `t` is a counted entry and no earlier state of the
leg is one, so the run's count there is Lin's call count, and `MachineRun.oracle_at` gives the
fill read at `t`. -/
theorem callFill_of_run {oracle : Oracle} {fillOf : (M abi).State → Fill} {m₀ : MState A.isa.Regs}
    {s : Lin.State} {m : MState A.isa.Regs} {c : Nat}
    (hR : RunAt abi (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀) s (m, c))
    (hF : FillOk abi C P AP symTab fillOf) :
    CallFill abi C P AP symTab oracle s m c := by
  intro g gf fg ag n t hgf hc hfg hag hrun hq hh hsite hcall
  have hent : ownEntry P AP symTab t = true := by
    have hg : g < P.funs.length := (List.getElem?_eq_some_iff.1 hgf).1
    simp only [ownEntry, hh, hsite, hcall, Bool.not_false, Bool.true_and, List.any_eq_true, beq_iff_eq]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by rw [List.getElem?_take, ite_eq_left hg]; exact hfg⟩, hag⟩
  have hst := machRun_state_add hR.state hrun
  -- no state of the leg before `t` is an entry, so the count there is Lin's
  have hcount : (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀).entryCount (c + n) =
      (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀).entryCount c :=
    entryCount_none _ fun i hi' => by
      obtain ⟨u, hu⟩ := M_run_mid hrun (Nat.le_of_lt hi')
      rw [machRun_entryAt (machRun_state_add hR.state hu)]
      exact hq i hi' _ hu
  have hfill : s.blocks.oracle s.blocks.calls = fillOf (t, c + n) := by
    rw [hR.oracle, hR.calls, ← hcount]
    exact MachineRun.oracle_at _ (by rw [machRun_entryAt hst]; exact hent) hst
  unfold FillAt; rw [hfill, hF g gf fg ag (t, c + n) hgf hc hfg hag hcall]
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- A Lin step from a related state executes the instruction at its position. -/
theorem step_getD {s s' : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} {ins : Lin.Instr} {costModel : CostModel} {oracle : Oracle}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hi : fn.code[s.pc]? = some ins)
    (hs : Lin.step costModel P oracle s = some s') :
    s' = (Lin.exec costModel oracle P fn ins s).getD s ∧ ins.memOk s.blocks s.frame = true := by
  obtain ⟨ins', hi', hmo, he⟩ := step_fetch_inv hM.run hM.hfn hs
  rw [hi] at hi'; cases hi'
  rw [he]; exact ⟨rfl, hmo⟩

theorem LocalOk.step (hl : A.isa.Laws) {pred : Lin.Instr → Prop} {own : Bool}
    (h : LocalOk abi C P AP symTab lo N cnt pred own) : StepOk abi C P AP symTab lo N cnt pred own := by
  intro oracle costModel s s' m c fn f a j ins _ hM hi hp hs
  obtain ⟨rfl, hmo⟩ := step_getD hM hi hs
  obtain ⟨hpos, m', h1, h2, h3⟩ := h oracle costModel s m c fn f a j ins hM hi hp hmo
  exact ⟨_, m', h1, Or.inl ⟨fn, f, a, j, h2⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ => spBound_of_keep hM) h3.left, rfl, h3.map (quiet_of_keep hl h1) id⟩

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
theorem HaltOk.stepW {pred : Lin.Instr → Prop} {w : Nat} {Q : Oracle → Prop} {own : Bool}
    (h : HaltOk abi C P AP symTab lo N cnt pred w Q own) (hQ : ∀ oracle, C.oracleOk oracle → Q oracle) (hw : w ≤ C.win)
    (hB : w = 0 ∨ C.need P + w ≤ 8 * N) :
    StepOk abi C P AP symTab lo N cnt pred own := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  have hr := matchAt_room hM
  obtain ⟨hpos, m', h1, h2, h3, h4, h5⟩ := h oracle costModel s m c fn f a j ins (hQ oracle hO) (by omega) hM hi hp
  exact ⟨_, m', h1, Or.inr ⟨h2, h3⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ h => spBound_of_win hM hw h) h4, rfl, h5⟩

theorem HaltOk.step {pred : Lin.Instr → Prop} {own : Bool}
    (h : HaltOk abi C P AP symTab lo N cnt pred 0 (fun _ => True) own) :
    StepOk abi C P AP symTab lo N cnt pred own :=
  h.stepW (fun _ _ => trivial) (Nat.zero_le _) (.inl rfl)

/-- `LocalOkK` with a window `w`, under oracles of `Q`, gives `StepOkAt` on the same conditions
as `HaltOk.stepW`. -/
theorem LocalOkK.stepAtW {pred : Lin.Instr → Prop} {w : Nat} {Q : Oracle → Prop} {own : Bool}
    (h : LocalOkK abi C P AP symTab lo N cnt pred w Q own) (hQ : ∀ oracle, C.oracleOk oracle → Q oracle) (hw : w ≤ C.win)
    (hB : w = 0 ∨ C.need P + w ≤ 8 * N) :
    StepOkAt abi C P AP symTab lo N (C.flex P) (fun _ _ => cnt) pred own := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨rfl, hmo⟩ := step_getD hM hi hs
  have hr := matchAt_room hM
  obtain ⟨n, hpos, hn, m', h1, ⟨s'', hR, h2⟩, h3, h4⟩ :=
    h oracle costModel s m c fn f a j ins (hQ oracle hO) (by omega) hM hi hp hmo
  exact ⟨n, m', h1, Or.inl ⟨s'', hR, fn, f, a, j, h2⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ h => spBound_of_win hM hw h) h3, hn, h4⟩

theorem LocalOkK.stepAt {pred : Lin.Instr → Prop} {own : Bool}
    (h : LocalOkK abi C P AP symTab lo N cnt pred 0 (fun _ => True) own) :
    StepOkAt abi C P AP symTab lo N (C.flex P) (fun _ _ => cnt) pred own :=
  h.stepAtW (fun _ _ => trivial) (Nat.zero_le _) (.inl rfl)

/-- A step that reaches the next Lin state itself, at a count that ignores the position. -/
theorem StepOk.at {pred : Lin.Instr → Prop} {cnt : Lin.Fn → Lin.Instr → Nat} {own : Bool}
    (F : RegAlloc.Flex P) (h : StepOk abi C P AP symTab lo N cnt pred own) :
    StepOkAt abi C P AP symTab lo N F (fun _ _ => cnt) pred own := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ := h oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  exact ⟨n, m', h1, h2.imp_left fun h => ⟨s', F.refl s', h⟩, h3, h4, Nat.le_of_eq h5, h6⟩

theorem StepOkAt.of_eq {pred : Lin.Instr → Prop} {F : RegAlloc.Flex P} {own : Bool}
    {c₁ c₂ : Nat → Nat → Lin.Fn → Lin.Instr → Nat} (h : StepOkAt abi C P AP symTab lo N F c₁ pred own)
    (e : ∀ i pc fn ins, pred ins → c₂ i pc fn ins = c₁ i pc fn ins) :
    StepOkAt abi C P AP symTab lo N F c₂ pred own := by
  intro oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ := h oracle costModel s s' m c fn f a j ins hO hM hi hp hs
  exact ⟨n, m', h1, h2, h3, h4, Nat.le_trans h5 (Nat.le_of_eq (e _ _ _ _ hp).symm), h6⟩

/-- Cases that hold for a selector that may accept calls of C functions hold when it does not. -/
theorem Cases.of_cOk {D : Selector A} {F : RegAlloc.Flex P} {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat}
    {cOk own : Bool} (e : cOk = false) (h : Cases abi C P AP symTab lo N F cnt D cOk own) :
    Cases abi C P AP symTab lo N F cnt D false own :=
  e ▸ h

/-- The dispatch: given the cases, every Lin step from a state that agrees on its live locations
with a related state is matched, with the count of the instruction executed. -/
theorem Cases.step {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP) (hwf : P.Wf) {F : RegAlloc.Flex P}
    {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat} {cOk own : Bool}
    (h : Cases abi C P AP symTab lo N F cnt D cOk own)
    (oracle : Oracle) (costModel : CostModel) {fillOf : (M abi).State → Fill} {m₀ : MState A.isa.Regs}
    (s₀ s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (hO : C.oracleOk oracle) (s : Lin.State) (hR : F.R s₀ s) (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64)
    (j : Nat) (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hRA : RunAt abi (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀) s (m, c))
    (hF : FillOk abi C P AP symTab fillOf)
    (hs₀ : Lin.step costModel P oracle s₀ = some s') (hcc : CallsCode P s₀)
    (hnc : cOk = true → ∀ fn, P.funs[s₀.fn]? = some fn → ∀ sym nr x args n,
      fn.code[s₀.pc]? ≠ some (.ext sym nr x args (some n)) := by intro h; cases h) :
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s, F.R s' s ∧ RunAt abi (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀) s
          (m', c + n) ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s₀) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      AndOwn own (∀ fn ins, P.funs[s₀.fn]? = some fn → fn.code[s₀.pc]? = some ins →
        n ≤ cnt s₀.fn s₀.pc fn ins) (OwnBefore abi P AP symTab oracle m c n) := by
  obtain ⟨t', hs, hR'⟩ := F.step hR hs₀
  obtain ⟨hfn, hpc, -⟩ := F.same hR
  obtain ⟨-, -, hw'⟩ := F.same hR'
  have htk : ∀ {u v : Lin.State}, F.R u v → ticksAt P v = ticksAt P u := fun h => by
    obtain ⟨h1, h2, -⟩ := F.same h; simp only [ticksAt, h1, h2]
  obtain ⟨ins, hi, -, -⟩ := step_fetch_inv hM.run hM.hfn hs
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  suffices key : StepOkFill abi C P AP symTab lo N F cnt (· = ins) own by
    obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ :=
      key oracle costModel s t' m c fn f a j ins hO hM hi rfl (callFill_of_run hRA hF) hs
    -- the step's leg keeps the pair in the machine run, and a related state has the same blocks
    have hRA' := runAt_step hM hRA hs h1 h6.left.only h6.left.call h6.left.once
    refine ⟨n, m', h1, ?_, fun h0 => by rw [← htk hR', ← htk hR]; exact h3 h0, h4,
      .mk (fun fn' ins' hf' hi' => ?_) h6.right⟩
    · rcases h2 with ⟨s'', h, hM'⟩ | ⟨hh, hw⟩
      · exact Or.inl ⟨s'', F.trans hR' h, ⟨hRA'.state, (F.blocks h).symm ▸ hRA'.oracle,
          (F.blocks h).symm ▸ hRA'.calls⟩, hM'⟩
      · exact Or.inr ⟨hw' ▸ hh, hw.trans hw'⟩
    · rw [← hfn, hM.hfn] at hf'; cases hf'; rw [← hpc, hi] at hi'; cases hi'
      rw [← hfn, ← hpc]; exact h5
  have mono : ∀ {pred : Lin.Instr → Prop}, StepOkFill abi C P AP symTab lo N F cnt pred own → pred ins →
      StepOkFill abi C P AP symTab lo N F cnt (· = ins) own :=
    fun hp hq oracle costModel s s' m c fn f a j i hO hM hi he hf hs =>
      hp oracle costModel s s' m c fn f a j i hO hM hi (he ▸ hq) hf hs
  -- a case other than the call restricted to this instruction, which is not a call
  have monoAt : ∀ {pred : Lin.Instr → Prop}, StepOkAt abi C P AP symTab lo N F cnt pred own → pred ins →
      (∀ g args d, ins ≠ .call g args d) → StepOkFill abi C P AP symTab lo N F cnt (· = ins) own :=
    fun hp hq hn => by
      have h' : StepOkAt abi C P AP symTab lo N F cnt (· = ins) own :=
        fun o₁ cm₁ s₁ s₁' m₁ c₁ fn₁ f₁ a₁ j₁ i₁ hO₁ hM₁ hi₁ (he₁ : i₁ = ins) hs₁ =>
          hp o₁ cm₁ s₁ s₁' m₁ c₁ fn₁ f₁ a₁ j₁ i₁ hO₁ hM₁ hi₁ (he₁ ▸ hq) hs₁
      have hn' : ∀ i, i = ins → ∀ g args d, i ≠ .call g args d :=
        fun i hi g args d e => hn g args d (hi ▸ e)
      exact h'.fill hn'
  cases ins with
  | mov x o => exact monoAt h.mov ⟨x, o, rfl⟩ (fun _ _ _ e => by cases e)
  | bin op x o₁ o₂ => exact monoAt h.bin ⟨op, x, o₁, o₂, rfl⟩ (fun _ _ _ e => by cases e)
  | load w x o off => exact monoAt h.load ⟨w, x, o, off, rfl⟩ (fun _ _ _ e => by cases e)
  | store w o off o' => exact monoAt h.store ⟨w, o, off, o', rfl⟩ (fun _ _ _ e => by cases e)
  | jmp l => exact monoAt h.jmp ⟨l, rfl⟩ (fun _ _ _ e => by cases e)
  | jz o l => exact monoAt h.jz ⟨o, l, rfl⟩ (fun _ _ _ e => by cases e)
  | jcmp cs l => exact monoAt h.jcmp ⟨cs, l, rfl⟩ (fun _ _ _ e => by cases e)
  | call g args d =>
    exact mono h.call ⟨g, args, d, rfl, hcc fn g args d (hfn ▸ hM.hfn) (hpc ▸ hi)⟩
  | ret => exact monoAt h.ret rfl (fun _ _ _ e => by cases e)
  | block x => exact monoAt h.block ⟨x, rfl⟩ (fun _ _ _ e => by cases e)
  | ext sym nr x args cs =>
    rcases h.ext _ _ _ _ _ _ _ _ _ _ hsi with ⟨rfl, hsh⟩ | ⟨hc, hcs⟩
    case inr =>
      obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 hcs
      exact absurd (hpc ▸ hi) (hnc hc fn (hfn ▸ hM.hfn) sym nr x args n)
    rcases hsh with ⟨o, rfl, rfl, rfl⟩ | ⟨o, bs, rfl, rfl, rfl⟩ |
      ⟨o, p, l, rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ | ⟨o, p, l, rfl, rfl, rfl⟩
    · exact monoAt h.exit ⟨x, o, rfl⟩ (fun _ _ _ e => by cases e)
    · exact monoAt h.write ⟨x, o, bs, rfl⟩ (fun _ _ _ e => by cases e)
    · exact monoAt h.writeMem ⟨x, o, p, l, rfl⟩ (fun _ _ _ e => by cases e)
    · exact monoAt h.read ⟨x, o, rfl⟩ (fun _ _ _ e => by cases e)
    · exact monoAt h.readMem ⟨x, o, p, l, rfl⟩ (fun _ _ _ e => by cases e)
  | tick t =>
    intro oracle costModel s s' m c fn f a j i _ hM hi he _ hs
    subst he
    obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
    obtain ⟨d, hsi, -⟩ := hC.instr
    obtain ⟨h0, hb⟩ := h.tick s.fn s.pc fn t
    obtain rfl := hb _ _ _ _ hsi
    obtain ⟨rfl, -⟩ := step_getD hM hi hs
    have hd := ticksAt_tick (costModel := costModel) (oracle := oracle) hM.hfn hi
    have hM' := matchAt_tick (costModel := costModel) (oracle := oracle) hM hi hC.blk
    exact ⟨0, m, rfl, Or.inl ⟨_, F.refl _, fn, f, a, j, hM'⟩, fun _ => hd,
      RunAll.zero (spBound_of_keep hM rfl), Nat.zero_le _,
      .mk (LegEntries.of_quiet (fun _ _ _ e => by rw [hi] at e; cases e) (fun _ hk => absurd hk (by omega)))
        fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- `Cases.step` for cases whose legs run own code: every state of the step's run before its end is
at a call site of the program. -/
theorem Cases.step_own {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP) (hwf : P.Wf) {F : RegAlloc.Flex P}
    {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat} {cOk : Bool}
    (h : Cases abi C P AP symTab lo N F cnt D cOk true)
    (oracle : Oracle) (costModel : CostModel) {fillOf : (M abi).State → Fill} {m₀ : MState A.isa.Regs}
    (s₀ s' : Lin.State) (m : MState A.isa.Regs) (c : Nat)
    (hO : C.oracleOk oracle) (s : Lin.State) (hR : F.R s₀ s) (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64)
    (j : Nat) (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hRA : RunAt abi (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀) s (m, c))
    (hF : FillOk abi C P AP symTab fillOf)
    (hs₀ : Lin.step costModel P oracle s₀ = some s') (hcc : CallsCode P s₀)
    (hnc : cOk = true → ∀ fn, P.funs[s₀.fn]? = some fn → ∀ sym nr x args n,
      fn.code[s₀.pc]? ≠ some (.ext sym nr x args (some n)) := by intro h; cases h) :
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s, F.R s' s ∧ RunAt abi (machRun abi oracle (fun t => ownEntry P AP symTab t.1) fillOf m₀) s
          (m', c + n) ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s₀) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧
      (∀ fn ins, P.funs[s₀.fn]? = some fn → fn.code[s₀.pc]? = some ins →
        n ≤ cnt s₀.fn s₀.pc fn ins) ∧ OwnBefore abi P AP symTab oracle m c n :=
  h.step hl hsel hwf oracle costModel s₀ s' m c hO s hR fn f a j hM hRA hF hs₀ hcc hnc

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
    (hs : Lin.step costModel P oracle s = some s') :
    (M abi).run oracle (m, c) 0 = some (m, c + 0) ∧
      (∃ s'', F.R s' s'' ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s'' m fn f a j) ∧
      ticksAt P s' < ticksAt P s ∧ RunAll abi oracle (SpBound C P lo N) (m, c) 0 := by
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  obtain ⟨t, ht, hte⟩ : ∃ t, (t = l ∨ t = s.pc + 1) ∧
      (Lin.exec costModel oracle P fn ins s).getD s = { s with pc := t } := by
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
  have hlen := pc_lt (fn := ⟨"", 0, fn.code, [], 0⟩) hc'
  have hoff := labelOff_silent hl hsel hD hM (t - s.pc) (by omega)
  rw [show s.pc + (t - s.pc) = t by omega] at hoff
  refine ⟨rfl, ⟨_, F.refl _, fn, f, a, j, matchAt_keep hM rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by show t ≤ _; simp at hlen; omega) (by rw [hM.rip]; show _ = a + UInt64.ofNat (f.labelOff t); rw [hoff])
    (fun _ _ => rfl) hM.regOk rfl⟩, ?_, RunAll.zero (spBound_of_keep hM rfl)⟩
  simpa [ticksAt, hM.hfn] using hdec

section Pkg
variable (abi C P AP symTab lo N)

/-- The package of an ISA whose relation is `MatchAt` at its convention `C`, up to dead
locations: the machine is related to some state that agrees with the Lin state as `F` says, and
that state sits in the program's machine run `ownRun`. Lin starts with the run's stack oracle, the
machine's start memory as its heap and `main`'s block as the root block, in `main`'s frame at stack
word `jRoot`. -/
noncomputable def pkg (F : RegAlloc.Flex P) (Init : MState A.isa.Regs → Prop) (counts : Counts) (jRoot : Nat) :
    SimPkg abi P where
  Match oracle m₀ s t := OwnDistinct P AP symTab ∧ ∃ u, F.R s u ∧ RunAt abi (ownRun abi C P AP symTab oracle m₀) u t ∧
    ∃ fn f a j, MatchAt C P AP symTab lo N u t.1 fn f a j
  Init := Init
  SpOk := SpBound C P lo N
  counts := counts
  Q := C.oracleOk
  start oracle m₀ := C.start P lo (ownRun abi C P AP symTab oracle m₀).oracle m₀.mem.bytes jRoot

variable {abi C P AP symTab lo N}

/-- A state related by `pkg` is running, with the machine's world equal to Lin's. -/
theorem pkg_run {F : RegAlloc.Flex P} {Init : MState A.isa.Regs → Prop} {counts : Counts} {jRoot : Nat}
    (oracle : Oracle) (m₀ : MState A.isa.Regs) (s : Lin.State) (t : (M abi).State)
    (h : (pkg abi C P AP symTab lo N F Init counts jRoot).Match oracle m₀ s t) :
    s.world.halted = false ∧ t.1.world = s.world := by
  obtain ⟨-, _, hR, -, _, _, _, _, hM⟩ := h
  obtain ⟨-, -, hw⟩ := F.same hR
  exact ⟨hw ▸ hM.run, hM.world.trans hw⟩

/-- `pkg` satisfies its laws, given the cases, the entry sequence, a loader that places own
functions at distinct addresses and a selection that gives each function with code a positive
size. The entry sequence passes no counted entry, so Lin's start sits in the machine run, and each
step keeps its pair in the run (`Cases.step`). -/
theorem pkg_laws {asm : Asm.Assembler A} (hl : asm.Laws) {D : Selector A}
    (hsel : select D P = .ok AP) (hwf : P.Wf) (hcode : ∀ g, HasCode P g) {F : RegAlloc.Flex P}
    {Init : MState A.isa.Regs → Prop} {counts : Counts} {jRoot : Nat}
    (hc : Cases abi C P AP symTab lo N F (counts.ins P) D)
    (hiw : ∀ m, Init m → m.world = World.init) (his : ∀ m, Init m → SpBound C P lo N m)
    (hentry : ∀ oracle (so : StackOracle) m₀, Init m₀ → ∃ m₁,
      (M abi).run oracle (m₀, 0) (counts.entry P) = some (m₁, counts.entry P) ∧
      (∃ fn f a j, MatchAt C P AP symTab lo N (P.init (C.start P lo so m₀.mem.bytes jRoot)) m₁ fn f a j) ∧
      RunAll abi oracle (SpBound C P lo N) (m₀, 0) (counts.entry P) ∧
      Quiet abi P AP symTab oracle m₀ 0 (counts.entry P))
    (hdist : ∀ m, Init m → OwnDistinct P AP symTab) (hsize : CodeSized P AP)
    (hroot : lo + 8 * (jRoot + C.fw (calleeFn P P.main)) < 2 ^ 64) :
    (pkg abi C P AP symTab lo N F Init counts jRoot).Laws where
  run := pkg_run
  init_world := hiw
  init_sp := his
  root _ _ _ := by
    -- the root block lies in `main`'s frame words, below `2 ^ 64`
    have := C.off_data (calleeFn P P.main)
    have := (calleeFn P P.main).data_le_dataW
    refine ⟨calleeFn_main_data P, ?_⟩
    show (wa lo (jRoot + C.off (calleeFn P P.main))).toNat + P.mainData < 2 ^ 64
    rw [← calleeFn_main_data P, wa, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  nested _ _ s t h := by
    -- the related state's blocks are the matched state's, nested in the stack region
    obtain ⟨-, u, hR, -, _, _, _, _, hM⟩ := h
    exact ⟨lo, lo + 8 * N, by have := hM.nested.1; omega, F.blocks hR ▸ hM.nested.2⟩
  entry oracle m₀ hI := by
    obtain ⟨m₁, h1, h2, h3, h4⟩ := hentry oracle (ownRun abi C P AP symTab oracle m₀).oracle m₀ hI
    have h0 : (ownRun abi C P AP symTab oracle m₀).state 0 = some (m₀, 0) := rfl
    have hst := machRun_state_add h0 h1
    rw [Nat.zero_add] at hst
    -- the entry sequence passes no counted entry, so the run's count is Lin's zero calls
    refine ⟨m₁, h1, ⟨hdist m₀ hI, _, F.refl _, ⟨hst, rfl, ?_⟩, h2⟩, h3⟩
    show 0 = (ownRun abi C P AP symTab oracle m₀).entryCount (counts.entry P)
    have := entryCount_none (ownRun abi C P AP symTab oracle m₀) (k := 0) (n := counts.entry P)
      fun i hi => by
        obtain ⟨t, ht⟩ := M_run_mid (by rw [Nat.zero_add]; exact h1) (Nat.le_of_lt hi)
        exact (machRun_entryAt (machRun_state_add h0 ht)).trans (h4 i hi _ ht)
    rw [Nat.zero_add] at this; rw [this]; rfl
  step oracle m₀ costModel s s' m c hO hM hs := by
    obtain ⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩ := hM
    obtain ⟨n, m', h1, h2, h3, h4, h5⟩ := hc.step hl hsel hwf oracle costModel s s' m c hO u hR fn f a j
      hMa hRA (ownFill_ok (abi := abi) hd hsize) hs fun _ g _ _ _ _ => hcode g
    refine ⟨n, m', h1, ?_, h3, h4, h5⟩
    rcases h2 with ⟨u', hR', hRA', hM'⟩ | h
    · exact Or.inl ⟨hd, u', hR', hRA', hM'⟩
    · exact Or.inr h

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
    {st : List Lin.Act} {mem : Flat.Heap} {w : World} {clk : Nat} {bl : Blocks} :
    (C.flex P).R ⟨i, pc + 1, fr, st, mem, w, clk, bl⟩
      ⟨i, pc + 1, killFrame C P ins lo m j fr, st, mem, w, clk, bl⟩ := by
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
    (hst : s'.stack = s.stack) (hbl : s'.blocks = s.blocks) (hpc : s'.pc = s.pc + 1)
    (hmemL : s'.mem = s.mem)
    (hdat : ∀ k, j + C.off fn ≤ k → k < j + C.off fn + fn.dataW → word m'.mem lo k = word m.mem lo k)
    (hS : ∀ y, y < fn.frame → (C.kill ins y = false ∨ RegAlloc.Live.defs P ins y = true) →
      locVal C lo m' j y = s'.frame y)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.off fn →
      word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    ∃ s'', (C.flex P).R s' s'' ∧ MatchAt C P AP symTab lo N s'' m' fn f a j := by
  refine ⟨_, ?_, sim_leg (s' := { s' with frame := killFrame C P ins lo m' j s'.frame })
    hM hblk (pc_lt hi) hsp hF hpc' hB hw hh hfn hst hbl hpc hmemL hdat (locsOk_kill hS) hsave hc hreg
    hra⟩
  obtain ⟨fn', pc', fr', st', mem', w', clk', bl'⟩ := s'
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
    (hsave : ∀ x, x < min C.k fa.frame → x < C.off fa →
      word m'.mem lo (j' + x) = word m.mem lo (j' + x))
    (hc : ∀ i, j' + C.fw fa ≤ i → i < N → word m'.mem lo i = word m.mem lo i)
    (hblk : ∀ t, t < fa.data →
      m'.mem.bytes (wa lo (j' + C.off fa) + UInt64.ofNat t) =
        m.mem.bytes (wa lo (j' + C.off fa) + UInt64.ofNat t))
    (hreg : ∀ x, x < C.k → C.saves P act.fn x = false →
      C.reg m'.regs x = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x) :
    ∃ s'', (C.flex P).R ⟨act.fn, act.pc, fr, st, s.mem, s.world, s.clock, s.blocks.pop⟩ s'' ∧
      MatchAt C P AP symTab lo N s'' m' fa fc addr j' := by
  refine ⟨_, ?_, matchAt_ret hM hst hfa hfc haddr hpcL hj arrive
    (locsOk_kill hL) hsave hc hblk hreg⟩
  obtain ⟨p, hp⟩ : ∃ p, act.pc = p + 1 := ⟨act.pc - 1, by omega⟩
  rw [hp] at hcall ⊢
  exact R_killFrame hclob hfa hcall m' j'

end Millipede.Sel
