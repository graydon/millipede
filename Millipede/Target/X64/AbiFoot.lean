module

public import Millipede.Target.X64.AbiExt

@[expose] public section

/-!
# What a call from outside the program leaves to its caller

A memory narrows another when it holds the same bytes with the same read and execute permissions
and is writable at fewer addresses. A machine step from a narrowed memory that succeeds also
succeeds from the wider memory, with the same registers, world and bytes, because a store that
the narrowed memory allows the wider one allows too (`run_narrow`). A run of the selected code
from the entry state with write permission kept only on the stack window therefore leaves every
byte outside the window as it was, and the run from the real entry state stores the same bytes.

The headline theorem is `call_ext_out`, which adds those bytes to `call_ext`. The narrowed entry
state starts a machine run of its own, whose stack oracle Lin must use, so the proof also shows
that the Lin run reaches the same end under that oracle. A Lin step reads the oracle only at a
call, at the count of calls before it (`step_withOracle`), so a run under an oracle that agrees
below the end's call count reaches the same end (`run_withOracle`). The narrowed machine run and
the real one count the same entries and read the same fills as far as the narrowed run reaches
(`ownRun_narrow`, from `oracle_agree`), and `ext_calls` shows that it reaches each call the Lin
run makes. `narrow_end` moves the narrowed run's end to the real entry state.
-/

namespace Millipede

namespace Memory

/-- Memory `m'` narrows memory `m` (evidence): it has the bytes of `m`, the same read and execute
permissions at every address, and write permission only where `m` has it. -/
structure Narrow (m' m : Memory) : Prop where
  bytes : m'.bytes = m.bytes
  readable : ∀ a, m'.readable a = m.readable a
  executable : ∀ a, m'.executable a = m.executable a
  writable : ∀ a, m'.writable a = true → m.writable a = true

theorem Narrow.set {m' m : Memory} (h : Narrow m' m) (a : UInt64) (b : UInt8) :
    Narrow (m'.set a b) (m.set a b) :=
  ⟨by simp only [Memory.set, h.bytes], h.readable, h.executable, h.writable⟩

/-- A narrowed memory reads what the wider one reads. -/
theorem Narrow.read {m' m : Memory} (h : Narrow m' m) : ∀ (a : UInt64) (n : Nat),
    m'.read a n = m.read a n
  | _, 0 => rfl
  | a, n + 1 => by simp only [Memory.read, h.readable, h.read (a + 1) n, h.bytes]

/-- A narrowed memory fetches what the wider one fetches. -/
theorem Narrow.fetch {m' m : Memory} (h : Narrow m' m) : ∀ (a : UInt64) (n : Nat),
    m'.fetch a n = m.fetch a n
  | _, 0 => rfl
  | a, n + 1 => by simp only [Memory.fetch, h.executable, h.fetch (a + 1) n, h.bytes]

/-- A store that a narrowed memory allows, the wider memory allows, and the results narrow. -/
theorem Narrow.write : ∀ (bs : List UInt8) {m' m n' : Memory} (a : UInt64), Narrow m' m →
    m'.write a bs = some n' → ∃ n, m.write a bs = some n ∧ Narrow n' n
  | [], _, m, _, _, h, hw => by cases hw; exact ⟨m, rfl, h⟩
  | b :: bs, m', m, n', a, h, hw => by
    simp only [Memory.write] at hw ⊢
    split at hw
    · rename_i hwa
      rw [ite_eq_left (h.writable a hwa)]
      exact Narrow.write bs (a + 1) (h.set a b) hw
    · cases hw

theorem Narrow.writeAll : ∀ (as : List UInt64) (bss : List (List UInt8)) {m' m n' : Memory},
    Narrow m' m → m'.writeAll as bss = some n' → ∃ n, m.writeAll as bss = some n ∧ Narrow n' n
  | [], _, _, m, _, h, hw => by cases hw; exact ⟨m, rfl, h⟩
  | _ :: _, [], _, m, _, h, hw => by cases hw; exact ⟨m, rfl, h⟩
  | a :: as, bs :: bss, m', m, n', h, hw => by
    simp only [Memory.writeAll] at hw ⊢
    cases hw1 : m'.write a bs with
    | none => rw [hw1] at hw; cases hw
    | some m₁' =>
      rw [hw1, Option.bind_some] at hw
      obtain ⟨m₁, h1, hn⟩ := Narrow.write bs a h hw1
      rw [h1, Option.bind_some]
      exact Narrow.writeAll as bss hn hw

theorem Narrow.readWord {m' m : Memory} (h : Narrow m' m) (a : UInt64) (n : Nat) :
    m'.readWord a n = m.readWord a n := by
  simp only [Memory.readWord, h.read]

theorem Narrow.writeWord {m' m n' : Memory} (h : Narrow m' m) {a : UInt64} {n : Nat} {w : UInt64}
    (hw : m'.writeWord a n w = some n') : ∃ k, m.writeWord a n w = some k ∧ Narrow n' k :=
  Narrow.write _ a h hw

theorem Narrow.codeAt {m' m : Memory} (h : Narrow m' m) : ∀ (a : UInt64) (bs : List UInt8),
    m.CodeAt a bs → m'.CodeAt a bs
  | _, [], _ => trivial
  | a, b :: bs, ⟨h1, h2, h3⟩ => ⟨by rw [h.executable]; exact h1, by rw [h.bytes]; exact h2,
      Narrow.codeAt h (a + 1) bs h3⟩

/-- `m` with write permission kept only at the addresses that `W` accepts. Each address is a page
of its own, so the permissions can differ from one byte to the next. -/
def restrict (m : Memory) (W : UInt64 → Bool) : Memory where
  pageBits := 0
  bytes := m.bytes
  perm p := ⟨(m.permAt (UInt64.ofNat p)).r, (m.permAt (UInt64.ofNat p)).w && W (UInt64.ofNat p),
    (m.permAt (UInt64.ofNat p)).x⟩

theorem restrict_permAt (m : Memory) (W : UInt64 → Bool) (a : UInt64) :
    (m.restrict W).permAt a = ⟨(m.permAt a).r, (m.permAt a).w && W a, (m.permAt a).x⟩ := by
  simp [restrict, permAt, page]

theorem restrict_writable (m : Memory) (W : UInt64 → Bool) (a : UInt64) :
    (m.restrict W).writable a = (m.writable a && W a) := by
  simp [writable, restrict_permAt]

theorem restrict_narrow (m : Memory) (W : UInt64 → Bool) : Narrow (m.restrict W) m where
  bytes := rfl
  readable a := by simp [readable, restrict_permAt]
  executable a := by simp [executable, restrict_permAt]
  writable a h := by rw [restrict_writable] at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem restrict_wx {m : Memory} (h : m.WxorX) (W : UInt64 → Bool) : (m.restrict W).WxorX := by
  intro p ⟨hw, hx⟩
  simp only [restrict, Bool.and_eq_true] at hw hx
  exact h _ ⟨hw.1, hx⟩

end Memory

namespace X64

open Memory Sel

theorem load64_narrow {m' m : Memory} (h : Narrow m' m) (a : UInt64) : load64 m' a = load64 m a := by
  simp only [load64, h.readWord]

theorem load8_narrow {m' m : Memory} (h : Narrow m' m) (a : UInt64) : load8 m' a = load8 m a := by
  simp only [load8, h.readWord]

theorem store64_narrow {m' m n' : Memory} (h : Narrow m' m) {a v : UInt64}
    (hs : store64 m' a v = some n') : ∃ n, store64 m a v = some n ∧ Narrow n' n := by
  unfold store64 at hs ⊢
  split at hs
  · rw [ite_eq_left ‹_›]; exact h.writeWord hs
  · cases hs

theorem store8_narrow {m' m n' : Memory} (h : Narrow m' m) {a v : UInt64}
    (hs : store8 m' a v = some n') : ∃ n, store8 m a v = some n ∧ Narrow n' n := by
  unfold store8 at hs ⊢
  split at hs
  · rw [ite_eq_left ‹_›]; exact h.writeWord hs
  · cases hs

/-- A handler that, from a state with a narrowed memory, succeeds also from the state with the
wider memory, with the same registers and world and a narrowed result memory. -/
def TrapNarrow (trap : State → Option State) : Prop :=
  ∀ (s t : State) (m : Memory), Narrow s.mem m → trap s = some t →
    ∃ m', trap { s with mem := m } = some { t with mem := m' } ∧ Narrow t.mem m'

/-- The Linux handler only reads and writes memory, so it succeeds from a wider memory. -/
theorem trapNarrow_linux (oracle : Oracle) : TrapNarrow (linux.trap oracle) := by
  intro s t m h ht
  have hc : linux.sysCall { s with mem := m } = linux.sysCall s := by
    simp only [linux, h.read]
  unfold Abi.trap at ht ⊢
  revert ht
  generalize linux.sysCall s = q at hc
  intro ht
  split
  · rename_i c nr hq
    have hq' := hq.symm.trans hc
    subst hq'
    obtain ⟨m₁', hm₁, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨m₁, hw, hn⟩ := h.writeAll _ _ hm₁
    refine ⟨m₁, ?_, hn⟩
    show Option.map _ (m.writeAll (linux.sysOut s) _) = _
    rw [hw]; rfl
  · rename_i hq
    have hq' := hq.symm.trans hc
    subst hq'; cases ht

/-- An instruction that executes from a state with a narrowed memory executes from the state with
the wider memory to the same registers, world and bytes. -/
theorem exec_narrow {trap : State → Option State} (ht : TrapNarrow trap) {i : Instr} {n : Nat}
    {s t : State} {m : Memory} (h : Narrow s.mem m) (he : exec trap i n s = some t) :
    ∃ m', exec trap i n { s with mem := m } = some { t with mem := m' } ∧ Narrow t.mem m' := by
  obtain ⟨r, mem, w⟩ := s
  simp only at h
  cases i with
  | load d a | load8 d a | pop d =>
    simp only [exec, State.withRegs, load64_narrow h, load8_narrow h] at he ⊢
    obtain ⟨v, hv, he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    exact ⟨m, by rw [hv]; rfl, h⟩
  | store a src | store8 a src | storeI a src | store8I a src | call a | push a =>
    simp only [exec] at he ⊢
    first
      | (obtain ⟨n', hs, rfl⟩ := Option.map_eq_some_iff.mp he
         obtain ⟨n, hs', hn⟩ := store64_narrow h hs
         exact ⟨n, by rw [hs']; rfl, hn⟩)
      | (obtain ⟨n', hs, rfl⟩ := Option.map_eq_some_iff.mp he
         obtain ⟨n, hs', hn⟩ := store8_narrow h hs
         exact ⟨n, by rw [hs']; rfl, hn⟩)
  | ret =>
    simp only [exec, State.withRegs, load64_narrow h] at he ⊢
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨m, by rw [hv]; rfl, h⟩
  | syscall =>
    simp only [exec] at he ⊢
    obtain ⟨t', hv, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨m', ht', hn⟩ := ht _ _ m h hv
    exact ⟨m', by rw [ht']; rfl, hn⟩
  | div src =>
    simp only [exec, State.withRegs] at he ⊢
    split at he
    · cases he
    · rw [ite_eq_right ‹_›]
      split at he
      · rw [ite_eq_left ‹_›]; cases he; exact ⟨m, rfl, h⟩
      · cases he
  | shiftCL op d =>
    simp only [exec, State.withRegs] at he ⊢
    split at he
    · rw [ite_eq_left ‹_›]; cases he; exact ⟨m, rfl, h⟩
    · rw [ite_eq_right ‹_›]; cases he; exact ⟨m, rfl, h⟩
  | _ => simp only [exec, State.withRegs, State.jump] at he ⊢; cases he; exact ⟨m, rfl, h⟩

/-- A machine step from a state with a narrowed memory, with the same clock, is a machine step
from the state with the wider memory to the same registers, world, bytes and clock. -/
theorem step_narrow {oracle : Oracle} {p q : M.State} {m : Memory} (h : Narrow p.1.mem m)
    (hs : M.step oracle p = some q) :
    ∃ m', M.step oracle ({ p.1 with mem := m }, p.2) = some ({ q.1 with mem := m' }, q.2) ∧
      Narrow q.1.mem m' := by
  obtain ⟨s, c⟩ := p
  obtain ⟨t, c'⟩ := q
  simp only [M, Asm.msem] at hs ⊢
  split at hs
  · cases hs; exact ⟨m, by rw [ite_eq_left ‹_›], h⟩
  · rw [ite_eq_right ‹_›]
    obtain ⟨t₁, ht₁, he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    simp only [Isa.step, Isa.fetchDecode] at ht₁ ⊢
    rw [← h.fetch]
    split at ht₁
    next i n heq =>
      obtain ⟨m', he, hn⟩ := exec_narrow (trapNarrow_linux oracle) h ht₁
      refine ⟨m', ?_, hn⟩
      rw [heq]
      exact congrArg (Option.map _) he
    next => cases ht₁

/-- A machine run from a state with a narrowed memory is a run from the state with the wider
memory to the same registers, world, bytes and clock. -/
theorem run_narrow {oracle : Oracle} : ∀ (n : Nat) {p q : M.State} {m : Memory},
    Narrow p.1.mem m → M.run oracle p n = some q →
    ∃ m', M.run oracle ({ p.1 with mem := m }, p.2) n = some ({ q.1 with mem := m' }, q.2) ∧
      Narrow q.1.mem m'
  | 0, p, q, m, h, hr => by cases hr; exact ⟨m, rfl, h⟩
  | n + 1, p, q, m, h, hr => by
    rw [Sem.run_succ] at hr
    obtain ⟨p₁, hs, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨m₁, hs', hn⟩ := step_narrow h hs
    obtain ⟨m', hr', hn'⟩ := run_narrow n hn hr
    exact ⟨m', (congrArg (fun o => Option.bind o (fun s' => M.run oracle s' n)) hs').trans hr', hn'⟩

/-- A predicate of the registers that holds at every state of a run from a narrowed memory holds
at every state of the run from the wider memory. -/
theorem runAll_narrow {oracle : Oracle} {Q : State → Prop}
    (hQ : ∀ x y : State, x.regs = y.regs → Q x → Q y) {e : Nat} {p : M.State} {m : Memory}
    (h : Narrow p.1.mem m) (hall : RunAll oracle Q p e) (hr : (M.run oracle p e).isSome) :
    RunAll oracle Q ({ p.1 with mem := m }, p.2) e := by
  intro k hk x hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le hk hr)
  obtain ⟨m', hy', -⟩ := run_narrow k h hy
  rw [hy'] at hx
  cases hx
  exact hQ y.1 _ rfl (hall k hk y hy)

/-- A predicate of the registers that holds at every state before step `e` of a run from a narrowed
memory holds at every state before step `e` of the run from the wider memory, as `runAll_narrow`
says of every state. -/
theorem runBefore_narrow {oracle : Oracle} {Q : State → Prop}
    (hQ : ∀ x y : State, x.regs = y.regs → Q x → Q y) {e : Nat} {p : M.State} {m : Memory}
    (h : Memory.Narrow p.1.mem m) (hb : Sel.RunBefore (A := arch) linux oracle Q p e)
    (hr : (M.run oracle p e).isSome) :
    Sel.RunBefore (A := arch) linux oracle Q ({ p.1 with mem := m }, p.2) e := by
  intro k hk x hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le (Nat.le_of_lt hk) hr)
  obtain ⟨m', hy', -⟩ := run_narrow k h hy
  rw [hy'] at hx
  cases hx
  exact hQ y.1 _ rfl (hb k hk y hy)

/-! ## A Lin run under a changed stack oracle -/

/-- Lin state `s` with its stack oracle replaced by `O`. -/
def withOracle (O : StackOracle) (s : Lin.State) : Lin.State :=
  { s with blocks := { s.blocks with oracle := O } }

/-- How one Lin step from `s` to `s'` relates to the step from `s` under another stack oracle `O`,
which reaches `s''` (evidence). The step keeps the oracle and counts at most one call, a call is
counted only from a running state and keeps the world, and the step under `O` counts as many calls
and reaches the same world. When the step counts a call and `O` agrees with the oracle at the count
before it, or when it counts none, the step under `O` reaches `s'` under `O`. -/
structure StepUnder (O : StackOracle) (s s' s'' : Lin.State) : Prop where
  /-- the step keeps the stack oracle -/
  oracle : s'.blocks.oracle = s.blocks.oracle
  /-- the call count does not decrease -/
  calls_le : s.blocks.calls ≤ s'.blocks.calls
  /-- the step counts at most one call -/
  calls_succ : s'.blocks.calls ≤ s.blocks.calls + 1
  /-- a counted call is made from a running state and keeps the world -/
  call_running : s.blocks.calls < s'.blocks.calls → s.world.halted = false ∧ s'.world = s.world
  /-- the step under `O` counts as many calls -/
  calls_under : s''.blocks.calls = s'.blocks.calls
  /-- the step under `O` reaches the same world -/
  world_under : s''.world = s'.world
  /-- under an oracle that agrees at a counted call the step reaches `s'` with the oracle replaced
  -/
  agree : (s.blocks.calls < s'.blocks.calls → O s.blocks.calls = s.blocks.oracle s.blocks.calls) →
    s'' = withOracle O s'

/-- A Lin step reads the stack oracle only at a call, at the call count before the step, so it
succeeds under any other oracle as `StepUnder` says. -/
theorem step_withOracle {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s s' : Lin.State}
    (h : Lin.step costModel P oracle s = some s') (O : StackOracle) :
    ∃ s'', Lin.step costModel P oracle (withOracle O s) = some s'' ∧ StepUnder O s s' s'' := by
  -- an access check reads only the reachable blocks, never the oracle
  have key : ∀ (b : Blocks) fr (i : Lin.Instr), i.memOk { b with oracle := O } fr = i.memOk b fr := by
    intro b
    have hx : ∀ (as : List Flat.ExtArg) fr, Lin.extMemOk { b with oracle := O } fr as = Lin.extMemOk b fr as := by
      intro as fr; induction as with
      | nil => rfl
      | cons a as ih => cases a <;> simp only [Lin.extMemOk, ih] <;> rfl
    intro fr i; cases i <;> first | rfl | exact hx _ _
  unfold Lin.step at h ⊢
  simp only [withOracle]
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true, Option.some.injEq] at h ⊢; subst h
    exact ⟨_, rfl, rfl, Nat.le_refl _, Nat.le_succ _, fun h => absurd h (Nat.lt_irrefl _), rfl, rfl, fun _ => rfl⟩
  simp only [hw] at h ⊢
  cases hf : P.funs[s.fn]? with
  | none => simp only [hf] at h; cases h
  | some fn =>
  simp only [hf] at h ⊢
  cases hi : fn.code[s.pc]? with
  | none => simp only [hi] at h; cases h
  | some i =>
  simp only [hi, key] at h ⊢
  cases hm : i.memOk s.blocks s.frame
  · simp only [hm] at h; cases h
  simp only [hm, ite_true] at h ⊢
  cases i <;> simp only [Lin.exec, Option.some.injEq, Bool.false_eq_true, ite_false] at h ⊢
  case call f args d =>
    subst h
    refine ⟨_, rfl, rfl, Nat.le_succ _, Nat.le_refl _, fun _ => ⟨by simpa using hw, rfl⟩, rfl, rfl, fun hO => ?_⟩
    have h0 := hO (by simp [Blocks.push])
    simp only [withOracle, Blocks.push, Blocks.enterHeap, Blocks.calleeBase, h0]
  case ret =>
    cases hst : s.stack with
    | nil => simp only [hst] at h; cases h
    | cons a st =>
      simp only [hst, Option.some.injEq] at h ⊢; subst h
      refine ⟨_, rfl, ?_, ?_, ?_, fun h => ?_, ?_, rfl, fun _ => ?_⟩ <;>
        cases hsv : s.blocks.saved <;> simp_all [Blocks.pop, withOracle]
  all_goals (subst h; exact ⟨_, rfl, rfl, Nat.le_refl _, Nat.le_succ _, fun h => absurd h (Nat.lt_irrefl _), rfl, rfl, fun _ => rfl⟩)

/-- A Lin run under another stack oracle `O` that agrees with the run's oracle below the call
count of the run's end reaches that end under `O`. The run keeps its oracle and never decreases
the call count, so each step reads the oracle below the end's count (`step_withOracle`). -/
theorem run_withOracle {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} (O : StackOracle) :
    ∀ (d : Nat) {s s' : Lin.State}, (Lin.sem costModel P).run oracle s d = some s' →
      s'.blocks.oracle = s.blocks.oracle ∧ s.blocks.calls ≤ s'.blocks.calls ∧
      ((∀ i, i < s'.blocks.calls → O i = s.blocks.oracle i) →
        (Lin.sem costModel P).run oracle (withOracle O s) d = some (withOracle O s'))
  | 0, s, s', h => by cases h; exact ⟨rfl, Nat.le_refl _, fun _ => rfl⟩
  | d + 1, s, s', h => by
    obtain ⟨s₁, hs, hd⟩ := Sem.run_succ_some h
    obtain ⟨s'', hs'', hU⟩ := step_withOracle hs O
    obtain ⟨ho, hle, hrun⟩ := run_withOracle O d hd
    refine ⟨ho.trans hU.oracle, Nat.le_trans hU.calls_le hle, fun hO => ?_⟩
    have h1 : s'' = withOracle O s₁ := hU.agree fun hi => hO _ (by omega)
    rw [Sem.run_succ]
    change (Lin.step costModel P oracle (withOracle O s)).bind _ = _
    rw [hs'', h1, Option.bind_some]
    exact hrun fun i hi => (hO i hi).trans (congrFun hU.oracle i).symm

/-! ## The stack oracle of a run with a narrowed memory -/

/-- A count below a run's count of entries before step `e` is the count of a counted entry
before `e`. -/
theorem entry_of_lt_count {α : Type} (r : MachineRun α) {n : Nat} :
    ∀ {e : Nat}, n < r.entryCount e → ∃ k, k < e ∧ r.entryAt k = true ∧ r.entryCount k = n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | e + 1, h => by
    by_cases hn : n < r.entryCount e
    · obtain ⟨k, hk, h1, h2⟩ := entry_of_lt_count r hn; exact ⟨k, by omega, h1, h2⟩
    · cases he : r.entryAt e
      · rw [r.entryCount_succ_of_not_entry he] at h; omega
      · rw [r.entryCount_succ_of_entry he] at h; exact ⟨e, by omega, he, by omega⟩

/-- Two runs whose counted entries agree before step `e` have the same counts up to `e`. -/
theorem count_agree {α : Type} (r r' : MachineRun α) {e : Nat}
    (h : ∀ j, j < e → r'.entryAt j = r.entryAt j) : ∀ j, j ≤ e → r'.entryCount j = r.entryCount j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [MachineRun.entryCount, count_agree r r' h j (by omega), h j (by omega)]

/-- Run `r'` defines the stack oracle of run `r` below its count of entries before step `e`, when
the two runs have the same counted entries before `e` and every state of `r'` before `e` has a
state of `r` at the same step that reads the same fill. Each such count belongs to a counted entry
of `r'` before `e` (`entry_of_lt_count`), which is a counted entry of `r` with the same count. -/
theorem oracle_agree {α : Type} (r r' : MachineRun α) {e : Nat}
    (hent : ∀ j, j < e → r'.entryAt j = r.entryAt j)
    (hfill : ∀ j y', j < e → r'.state j = some y' → ∃ y, r.state j = some y ∧ r.fillOf y = r'.fillOf y')
    {n : Nat} (hn : n < r'.entryCount e) : r'.oracle n = r.oracle n := by
  obtain ⟨k, hk, hent', rfl⟩ := entry_of_lt_count r' hn
  cases hs : r'.state k with
  | none => simp [MachineRun.entryAt, hs] at hent'
  | some y' =>
    obtain ⟨y, hy, hf⟩ := hfill k y' hk hs
    rw [r'.oracle_at hent' hs, count_agree r r' hent k (by omega),
      r.oracle_at (by rw [← hent k hk]; exact hent') hy, hf]

/-- The program's machine run from `m₀` is the machine's run from `m₀` at clock `0`. -/
theorem ownRun_state (C : Sel.Conv arch) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (oracle : Oracle) (m₀ : State) :
    ∀ k, (Sel.ownRun linux C P A symTab oracle m₀).state k = M.run oracle (m₀, 0) k
  | 0 => rfl
  | k + 1 => by
    have ih := ownRun_state C P A symTab oracle m₀ k
    change (MachineRun.ofStep (M.step oracle) (m₀, 0) k).bind (M.step oracle) = _
    change MachineRun.ofStep (M.step oracle) (m₀, 0) k = _ at ih
    rw [ih, Sem.run_add (S := M) oracle (m₀, 0) k 1]
    cases M.run oracle (m₀, 0) k with
    | none => rfl
    | some t =>
      show M.step oracle t = (M.step oracle t).bind (fun s' => M.run oracle s' 0)
      cases M.step oracle t <;> rfl

/-- A state with a wider memory is at the same direct call. -/
theorem callAt_narrow {x : State} {m : Memory} (h : Narrow x.mem m) :
    arch.isa.callAt { x with mem := m } = arch.isa.callAt x := by
  unfold Isa.callAt Isa.fetchDecode
  simp only [← h.fetch]

/-- The program's machine run from an entry state with a narrowed memory defines the stack
oracle of the run from the entry state below its count of entries before any step it reaches.
Each state of the narrowed run is a state of the wide run with the same registers and bytes
(`run_narrow`), so both runs count the same entries and read the same fills. -/
theorem ownRun_narrow (C : Sel.Conv arch) {P : Lin.Prog} {A : Asm.Prog arch}
    {symTab : String → Option UInt64} {oracle : Oracle} {m₀ : State} {W : UInt64 → Bool} {e : Nat}
    {x' : M.State}
    (he : (Sel.ownRun linux C P A symTab oracle { m₀ with mem := m₀.mem.restrict W }).state e = some x')
    {n : Nat}
    (hn : n < (Sel.ownRun linux C P A symTab oracle { m₀ with mem := m₀.mem.restrict W }).entryCount e) :
    (Sel.ownRun linux C P A symTab oracle { m₀ with mem := m₀.mem.restrict W }).oracle n =
      (Sel.ownRun linux C P A symTab oracle m₀).oracle n := by
  -- each state of the narrowed run before `e` is a state of the wide run with a wider memory
  have hst : ∀ j y', (Sel.ownRun linux C P A symTab oracle { m₀ with mem := m₀.mem.restrict W }).state j =
      some y' → ∃ m', (Sel.ownRun linux C P A symTab oracle m₀).state j = some ({ y'.1 with mem := m' }, y'.2) ∧
        Narrow y'.1.mem m' := by
    intro j y' hj
    obtain ⟨m', h1, h2⟩ := run_narrow j (p := ({ m₀ with mem := m₀.mem.restrict W }, 0))
      (restrict_narrow m₀.mem W) ((ownRun_state C P A symTab oracle _ j).symm.trans hj)
    exact ⟨m', (ownRun_state C P A symTab oracle m₀ j).trans h1, h2⟩
  have hdef : ∀ j, j < e → ∃ y',
      (Sel.ownRun linux C P A symTab oracle { m₀ with mem := m₀.mem.restrict W }).state j = some y' := by
    intro j hj
    have he' := (ownRun_state C P A symTab oracle _ e).symm.trans he
    have := Sem.run_isSome_of_le (S := M) (oracle := oracle) (s := ({ m₀ with mem := m₀.mem.restrict W }, 0))
      (Nat.le_of_lt hj) (by rw [he']; rfl)
    obtain ⟨y', hy⟩ := Option.isSome_iff_exists.mp this
    exact ⟨y', (ownRun_state C P A symTab oracle _ j).trans hy⟩
  refine oracle_agree _ _ (fun j hj => ?_) (fun j y' _ hy => ?_) hn
  · obtain ⟨y', hy'⟩ := hdef j hj
    obtain ⟨m', hw, hn'⟩ := hst j y' hy'
    simp only [MachineRun.entryAt, hy', hw]
    show Sel.ownEntry P A symTab y'.1 = Sel.ownEntry P A symTab { y'.1 with mem := m' }
    simp only [Sel.ownEntry, callAt_narrow hn']
  · obtain ⟨m', hw, hn'⟩ := hst j y' hy
    refine ⟨_, hw, ?_⟩
    show Sel.ownFill C P A symTab { y'.1 with mem := m' } = Sel.ownFill C P A symTab y'.1
    simp only [Sel.ownFill, callAt_narrow hn', ← hn'.bytes]

/-! ## The entry state with write permission only in the stack window -/

section Foot
open Sel
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- The addresses where the selected code of a call from outside the program may store: the
stack window of `N` words from `lo`. -/
def footW (lo N : Nat) (a : UInt64) : Bool :=
  decide (lo ≤ a.toNat ∧ a.toNat < lo + 8 * N)

/-- The entry state with write permission kept only on the stack window is an entry state too,
because the program's code and constants are not writable anyway and the window keeps its
permissions. -/
theorem extEntry_restrict {g : Nat} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) :
    ExtEntry k c mb P A symTab lo N g { m₀ with mem := m₀.mem.restrict (footW lo N) } := by
  have hn := Memory.restrict_narrow m₀.mem (footW lo N)
  have htop := hE.region.top
  refine ⟨⟨fun f hf => ?_, fun d hd => ?_⟩, Memory.restrict_wx hE.wx _, hE.pc, hE.sp,
    ⟨fun i hi => ?_, htop⟩, hE.distinct, hE.sized, hE.running⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hE.loaded.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hE.loaded.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]
  · refine ⟨by rw [hn.readable]; exact (hE.region.rw i hi).1, ?_⟩
    simp only [Memory.restrict_writable, (hE.region.rw i hi).2, Bool.true_and, footW,
      decide_eq_true_eq, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- `ExtEndRegs` speaks of the registers, the world and the return-address word of the end state,
so it holds in a wider memory with the same bytes. -/
theorem extEndRegs_narrow {g : Nat} {ra : UInt64} {regs : Nat → UInt64} {s : Lin.State} {t : State}
    {m : Memory} (hn : Narrow t.mem m) (h : ExtEndRegs k c mb P lo N g ra regs s t) :
    ExtEndRegs k c mb P lo N g ra regs s { t with mem := m } := by
  unfold ExtEndRegs at h ⊢
  split
  · rwa [ite_eq_left ‹_›] at h
  · rw [ite_eq_right ‹_›] at h
    obtain ⟨fn, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨fn, h1, h2, h3, h4, h5, h6, h7, (word_congr fun _ _ => by rw [← hn.bytes]).trans h8⟩

end Foot

/-- A run of the machine only stores, so it keeps every page's permissions. -/
theorem run_frame {oracle : Oracle} :
    ∀ (n : Nat) (t t' : M.State), M.run oracle t n = some t' → Memory.Frame t.1.mem t'.1.mem
  | 0, t, t', h => by cases h; exact Memory.Frame.refl _
  | n + 1, t, t', h => by
    rw [Sem.run_succ] at h
    cases hs : M.step oracle t with
    | none => rw [hs] at h; cases h
    | some t₁ =>
      rw [hs, Option.bind_some] at h
      have h1 : Memory.Frame t.1.mem t₁.1.mem := by
        simp only [M, Asm.msem] at hs
        split at hs
        · cases hs; exact Memory.Frame.refl _
        · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hs
          exact (Abi.step_respects linux laws oracle hs').1
      exact Memory.Frame.trans h1 (run_frame n t₁ t' h)

section CallOut
open Sel
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- A run from the entry state with write permission kept only on the stack window, which ends as
`ExtEndRegs` says with a Lin heap that holds the entry's bytes outside the window, is a run from
the entry state itself that ends as `ExtEnd` says, after as many steps at the same clock, and a
predicate of the registers that holds along the narrowed run holds along it. The run from the
entry state stores the same bytes (`run_narrow`), and outside the window the narrowed memory is
not writable, so there the end keeps the entry's bytes. -/
theorem narrow_end {g : Nat} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {oracle : Oracle}
    {Q : State → Prop} (hQ : ∀ x y : State, x.regs = y.regs → Q x → Q y) {cy e : Nat} {t : M.State}
    {ra : UInt64} {regs : Nat → UInt64} {s : Lin.State}
    (hr : M.run oracle ({ m₀ with mem := m₀.mem.restrict (footW lo N) }, cy) e = some t)
    (hall : RunAll oracle Q ({ m₀ with mem := m₀.mem.restrict (footW lo N) }, cy) e)
    (hend : ExtEndRegs k c mb P lo N g ra regs s t.1)
    (hheap : s.world.halted = false → HeapOut lo N m₀ s.mem) :
    ∃ t', M.run oracle (m₀, cy) e = some t' ∧ t'.2 = t.2 ∧ RunAll oracle Q (m₀, cy) e ∧
      ExtEnd k c mb P lo N g ra regs s t'.1 := by
  have hn := Memory.restrict_narrow m₀.mem (footW lo N)
  have htop := hE.region.top
  obtain ⟨m', hr', hn'⟩ := run_narrow e (p := ({ m₀ with mem := m₀.mem.restrict (footW lo N) }, cy)) hn hr
  refine ⟨({ t.1 with mem := m' }, t.2), hr', rfl, runAll_narrow hQ hn hall (by rw [hr]; rfl),
    extEnd_of_regs (extEndRegs_narrow hn' hend) fun hh a ha => ?_⟩
  -- outside the window the narrowed memory is not writable, so the run kept the entry's byte
  have hw : (m₀.mem.restrict (footW lo N)).writable a = false := by
    simp only [Memory.restrict_writable, footW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine Or.inr fun ⟨h1, h2⟩ => ha ?_
    simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
    have := a.toNat_lt
    rw [Nat.mod_eq_of_lt (a := lo) (by omega)]
    omega
  exact ((congrFun hn'.bytes a).symm.trans ((run_frame e _ _ hr).2.2 a hw)).trans (hheap hh a ha).symm

/-- A call of function `g` under the standard convention from outside the program. From an
`ExtEntry` state, whenever the Lin run of `g` from a frame that agrees with the location registers
on every location live at `g`'s entry, the bytes of memory and the world, and the start rooted at
`g`'s own block with the stack oracle of the machine run from the entry, reaches `ret` with nothing
suspended or halts, the machine runs to the end that `ExtEnd` describes. Every state of the run is
within the stack bound, and the machine executes at most `g`'s entry sequence, the certified
potential of `g`'s entry, the Lin clock and eight more instructions, and a running Lin end has
the entry's bytes outside the window in its heap.
The proof runs `call_ext` from the entry state with write permission kept only on the stack
window, which cannot store outside the window, and moves the run to the real entry state by
`narrow_end`. The narrowed run's stack oracle agrees with the real one below every call count the
Lin run reaches: by induction along the Lin run, the step that makes call `i` runs under either
oracle, and `ext_calls` finds that call among the narrowed run's counted entries
(`ownRun_narrow`). So the Lin run under the narrowed oracle reaches the same end
(`run_withOracle`). Outside the window the end's bytes are then the entry's, which Lin's heap
keeps (`HeapOut`). -/
theorem call_ext_out (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn)
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {v : Int} (hv : Ct g 0 = some v)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hrun : (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) + v +
        s.clock + 8 ∧
      RunAll oracle (SpBound (extConv k c mb lf lo N g m₀) P lo N) (m₀, cy) e ∧
      ExtEnd k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x)) s t.1 ∧
      (s.world.halted = false → HeapOut lo N m₀ s.mem) := by
  have hE' := extEntry_restrict hE
  -- the narrowed run's oracle agrees with the real one below every call count of the Lin run
  have hagree : ∀ j s', (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle m₀ fr) j =
      some s' → ∀ i, i < s'.blocks.calls →
        (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle
          { m₀ with mem := m₀.mem.restrict (footW lo N) }).oracle i =
        (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle i := by
    intro j
    induction j with
    | zero => intro s' h i hi; cases h; exact absurd hi (Nat.not_lt_zero _)
    | succ j ih =>
      intro s' h i hi
      rw [Sem.run_add] at h
      obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s₂, hs, h0⟩ := Sem.run_succ_some h₂
      have h0' : s₂ = s' := Option.some.inj h0
      subst h0'
      obtain ⟨s'', hs'', hU⟩ := step_withOracle hs (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A
        symTab oracle { m₀ with mem := m₀.mem.restrict (footW lo N) }).oracle
      by_cases hlt : i < s₁.blocks.calls
      · exact ih s₁ h₁ i hlt
      -- the step from `s₁` makes call `i`
      have hcall : s₁.blocks.calls < s₂.blocks.calls := by omega
      have hi' : i = s₁.blocks.calls := by have := hU.calls_succ; omega
      obtain ⟨hrun₁, hw₁⟩ := hU.call_running hcall
      obtain ⟨-, -, hre⟩ := run_withOracle (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A
        symTab oracle { m₀ with mem := m₀.mem.restrict (footW lo N) }).oracle j h₁
      have hr₁ := hre fun i' hi' => ih s₁ h₁ i' hi'
      -- under the narrowed oracle the Lin run passes the call too
      have hrun' : (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle
          { m₀ with mem := m₀.mem.restrict (footW lo N) } fr) (j + 1) = some s'' :=
        (Sem.run_add_of hr₁ 1).trans (Sem.run_one (S := Lin.sem costModel P) hs'')
      obtain ⟨e, t, he, hc⟩ := ext_calls hk hsel hwf hcode hb hg hB hv hE' hfr hrun'
        (by rw [hU.world_under, hw₁]; exact hrun₁)
      exact ownRun_narrow _ he (Nat.lt_of_lt_of_eq (by have := hU.calls_under; omega) hc.symm)
  -- the Lin run under the narrowed oracle reaches the same end
  obtain ⟨-, -, hre⟩ := run_withOracle (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle
    { m₀ with mem := m₀.mem.restrict (footW lo N) }).oracle d hrun
  have hrun' := hre fun i hi => hagree d s hrun i hi
  obtain ⟨e, t, hr, hle, hall, hendR, hheap⟩ :=
    call_ext (m₀ := { m₀ with mem := m₀.mem.restrict (footW lo N) }) hk hsel hwf hcode hb hg hB hv hE'
      hfr hrun' hend cy
  -- the run from the real entry state stores the same bytes
  obtain ⟨t', hr', ht', hall', hend'⟩ :=
    narrow_end hE (fun x y h hx => by unfold SpBound at hx ⊢; rw [← h]; exact hx) hr hall hendR hheap
  exact ⟨e, t', hr', by rw [ht']; exact hle, hall', hend', hheap⟩

end CallOut

end X64

end Millipede
