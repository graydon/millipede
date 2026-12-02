module

public import Millipede.Target.X64.AbiExt

@[expose] public section

/-!
# What a call from outside the program leaves to its caller

A memory narrows another when it holds the same bytes with the same read and execute permissions
and is writable at fewer addresses. A machine step from a narrowed memory that succeeds also
succeeds from the wider memory, with the same registers, world and bytes, because a store that
the narrowed memory allows the wider one allows too. A run of the selected code therefore stores
only where a narrowed memory lets it store, so a run from the entry state with write permission
kept only on the data region and the stack region leaves every other byte as it was, and the run
from the real entry state does the same.

The preserved registers that hold no location keep the caller's values, because the x64
convention's register invariant says so under a caller outside the program and every instruction
the selector emits keeps that invariant.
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

/-! ## The entry state with write permission only where the call may store -/

section Foot
open Sel
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat}

/-- The addresses where the selected code of a call from outside the program may store: the data
region of `M` bytes at `D` and the stack region of `N` words from `lo`. -/
def footW (D : UInt64) (M lo N : Nat) (a : UInt64) : Bool :=
  decide ((a - D).toNat < M) || decide (lo ≤ a.toNat ∧ a.toNat < lo + 8 * N)

/-- The data region relation holds in a wider memory when it holds in a narrowed one. -/
theorem dataRel_narrow {D : UInt64} {M : Nat} {m' m : Memory} {h : Flat.Heap} (hn : Narrow m' m)
    (hr : DataRel D M m' h) : DataRel D M m h := fun i hi =>
  ⟨(hn.readable _) ▸ (hr i hi).1, hn.writable _ (hr i hi).2.1, hn.bytes ▸ (hr i hi).2.2⟩

/-- The entry state with write permission kept only on the data region and the stack region is
an entry state too, because the program's code and constants are not writable anyway and the
data region and the stack region keep their permissions. -/
theorem extEntry_restrict {g : Nat} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {D : UInt64}
    (hD : symTab memSym = some D) :
    ExtEntry k c mb P A symTab lo N g { m₀ with mem := m₀.mem.restrict (footW D P.mem lo N) } := by
  have hn := Memory.restrict_narrow m₀.mem (footW D P.mem lo N)
  have htop := hE.region.top
  obtain ⟨D', hD', hle, hrel⟩ := hE.data
  rw [hD] at hD'; cases hD'
  refine ⟨⟨fun f hf => ?_, fun d hd => ?_⟩, Memory.restrict_wx hE.wx _, hE.pc, hE.sp,
    ⟨fun i hi => ?_, htop⟩, ⟨D, hD, hle, fun i hi => ?_⟩, hE.running⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hE.loaded.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hE.loaded.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]
  · refine ⟨by rw [hn.readable]; exact (hE.region.rw i hi).1, ?_⟩
    simp only [Memory.restrict_writable, (hE.region.rw i hi).2, Bool.true_and, footW,
      Bool.or_eq_true, decide_eq_true_eq, UInt64.toNat_ofNat']
    right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨h1, h2, h3⟩ := hrel i hi
    refine ⟨by rw [hn.readable]; exact h1, ?_, h3⟩
    simp only [Memory.restrict_writable, h2, Bool.true_and, footW, Bool.or_eq_true,
      decide_eq_true_eq]
    left
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hi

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

/-- Byte `i` of the bytes from `a` on is the byte at `a + i`. -/
theorem bytesFrom_getD (m : Memory) : ∀ (n : Nat) (a : UInt64) (i : Nat), i < n →
    (bytesFrom m a n).getD i 0 = m.bytes (a + UInt64.ofNat i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, a, 0, _ => by simp [bytesFrom]
  | n + 1, a, i + 1, h => by
    simp only [bytesFrom, List.getD_cons_succ]
    rw [bytesFrom_getD m n (a + 1) i (by omega), add_one_ofNat]

theorem bytesFrom_length (m : Memory) : ∀ (n : Nat) (a : UInt64), (bytesFrom m a n).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [bytesFrom, bytesFrom_length m n (a + 1)]

/-- Two memories that hold the same stack word hold the same eight bytes there. -/
theorem word_bytes {m m' : Memory} {lo k : Nat} (h : word m' lo k = word m lo k) {i : Nat}
    (hi : i < 8) : m'.bytes (wa lo k + UInt64.ofNat i) = m.bytes (wa lo k + UInt64.ofNat i) := by
  have hl : ∀ m : Memory, bytesFrom m (wa lo k) 8 = natBytes 8 (word m lo k).toNat := fun m => by
    have h8 := bytesFrom_length m 8 (wa lo k)
    have h := natBytes_natOfBytes (bytesFrom m (wa lo k) 8)
    rw [h8] at h
    rw [word, decodeLE_toNat _ (by omega)]
    exact h.symm
  rw [← bytesFrom_getD m' 8 _ i hi, ← bytesFrom_getD m 8 _ i hi, hl m', hl m, h]

/-- Memories with the same bytes hold the same stack words. -/
theorem word_of_bytes {m m' : Memory} (h : m'.bytes = m.bytes) (lo k : Nat) :
    word m' lo k = word m lo k :=
  word_congr fun _ _ => by rw [h]

section CallFoot
open Sel
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- `ExtEnd` speaks of the registers, the world, the return-address word and the data region of
the end state, so it holds in a wider memory with the same bytes. -/
theorem extEnd_narrow {g : Nat} {ra : UInt64} {regs : Nat → UInt64} {s : Lin.State} {t : State}
    {m : Memory} (hn : Narrow t.mem m) (h : ExtEnd k c mb P symTab lo N g ra regs s t) :
    ExtEnd k c mb P symTab lo N g ra regs s { t with mem := m } := by
  unfold ExtEnd at h ⊢
  split
  · rwa [ite_eq_left ‹_›] at h
  · rw [ite_eq_right ‹_›] at h
    obtain ⟨fn, h1, h2, h3, h4, h5, h6, h7, h8, D, hD, hle, hrel⟩ := h
    exact ⟨fn, h1, h2, h3, h4, h5, h6, h7, (word_of_bytes hn.bytes.symm lo (N - 1)).trans h8, D, hD,
      hle, dataRel_narrow hn hrel⟩

/-- The run of `call_ext`, with the same hypotheses, also keeps every byte outside the data
region and outside the words of the stack region below the return address, unless its world
halts. With the preserved registers that `ExtEnd` gives, this is all that the call leaves to its
caller. The run from the entry state with write permission kept only on the data region and the
stack region gives such a run: it cannot store anywhere else, the run from the real entry state
stores the same bytes, and the return-address word holds the return address at the end. -/
theorem call_ext_foot (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn)
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {v : Int} (hv : Ct g 0 = some v)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hrun : (Lin.sem costModel ((conv k c mb).base symTab) P).run oracle ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0, Blocks.start ((conv k c mb).start P symTab)⟩ d =
      some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) + v +
        s.clock + 8 ∧
      RunAll oracle (SpBound (conv k c mb {} (.ext g (word m₀.mem lo (N - 1))
        (fun x => m₀.regs.gpr (preg x))) lf) P lo N) (m₀, cy) e ∧
      ExtEnd k c mb P symTab lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 ∧
      (t.1.world.halted = false → ∀ D, symTab memSym = some D → ∀ a : UInt64,
        ¬ Memory.InRange D P.mem a → (a.toNat < lo ∨ lo + 8 * (N - 1) ≤ a.toNat) →
        t.1.mem.bytes a = m₀.mem.bytes a) := by
  obtain ⟨D, hD, hDlo, -⟩ := hE.data
  have hn := Memory.restrict_narrow m₀.mem (footW D P.mem lo N)
  obtain ⟨e, t, hr, hle, hall, hend'⟩ :=
    call_ext hk hsel hwf hcode hb hg hB hv (extEntry_restrict hE hD) hfr hrun hend cy
  obtain ⟨m', hr', hn'⟩ := run_narrow e (p := ({ m₀ with mem := m₀.mem.restrict (footW D P.mem lo N) }, cy)) hn hr
  have htop := hE.region.top
  refine ⟨e, ({ t.1 with mem := m' }, t.2), hr', hle,
    runAll_narrow (fun x y h hx => by unfold SpBound at hx ⊢; rw [← h]; exact hx) hn hall
      (by rw [hr]; rfl),
    extEnd_narrow hn' hend', fun hh D' hD' a hno ha => ?_⟩
  rw [hD] at hD'; cases hD'
  show m'.bytes a = m₀.mem.bytes a
  rw [← hn'.bytes]
  by_cases hhi : lo + 8 * N ≤ a.toNat ∨ a.toNat < lo
  · -- outside both regions the narrowed memory is not writable, so the run kept the byte
    have hw : (m₀.mem.restrict (footW D P.mem lo N)).writable a = false := by
      simp only [Memory.restrict_writable, footW, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      exact Or.inr ⟨hno, by omega⟩
    exact (run_frame e _ _ hr).2.2 a hw
  · -- in the return-address word, which holds the return address at the end
    have hh' : s.world.halted = false := by
      unfold ExtEnd at hend'
      split at hend'
      · rename_i hs; rw [hend'] at hh; rw [hh] at hs; cases hs
      · exact Bool.eq_false_iff.mpr ‹_›
    unfold ExtEnd at hend'
    rw [ite_eq_right (by rw [hh']; decide)] at hend'
    obtain ⟨-, -, -, -, -, -, -, -, hra, -⟩ := hend'
    have hN : 1 ≤ N := by omega
    have := word_bytes (i := a.toNat - (lo + 8 * (N - 1))) hra (by omega)
    rwa [wa_add, show lo + 8 * (N - 1) + (a.toNat - (lo + 8 * (N - 1))) = a.toNat by omega,
      UInt64.ofNat_toNat] at this

end CallFoot

end X64

end Millipede
