module

public import Millipede.Compile.LowerFacts

@[expose] public section

/-!
# Memory primitives of the refinement of `lower`

This module holds the byte-level facts that the memory refinement uses:

* `rd h a n` reads `n` bytes at address `a` and `wr h a bs` writes them, where `a` is a `Nat` and
  the heap is indexed by `UInt64.ofNat a`, with laws for reading back, slicing and splicing below
  `2^64`;
* `RunSetting` bundles the cost model, the oracle and the span of one run, and for an open run the
  call hooks, which run a call of a hooked callee (`Callee`) in one step (`CallHook`, `stepH`);
* `ReachL run s s'` says that `s'` is reachable from `s` and that every state on the way accesses
  memory only in the span `run.span`, an address range `[run.span.lo, run.span.hi)`. A closed run
  reaches `s'` exactly by `nextN`; an open run reaches it by `stepHN` up to the clock
  (`eraseClock`), meeting each hook's precondition on the way, since a step's result apart from
  its clock does not depend on the clock (`stepH_erase`). `ReachL.step'` steps a state that is not
  at a hooked call (`NoHook`, by `trivial` for every statement but a call), and `ReachL.hook` steps
  a hooked call;
* `Runs run st f h f' h'` says that the statement `st`, which touches neither the clock nor the
  world, runs from frame `f` and heap `h` to `f'` and `h'` in any continuation, accessing memory
  only in the span `run.span`, and such runs compose with `Runs.seq`;
* the copy primitives `copyB` and `writeB`, the scalar loads and stores, and the decoding of
  little-endian words.
-/

namespace Millipede.Flat

variable {bl : Blocks}

/-! ## Facts about `exec` -/

theorem exec_halted (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} {hb : Hb} (e : Exp [] varTypes t)
    (env : Env varTypes) (w : World)
    (h : w.halted = true) : (e.exec oracle .nil costModel .nil hb env w).world = w := by
  rw [Exp.exec_world]; exact Exp.denote_halted oracle FEnv.halts_nil e env w h

theorem loopExec_halted {σ : Type} (costModel : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ)
    (hc : ∀ i a w, w.halted = true → (cond i a w).world = w)
    (hb : ∀ i a w, w.halted = true → (body i a w).world = w) :
    ∀ m i acc w, w.halted = true → (loopExec costModel cond body m i acc w).world = w
  | 0, _, _, _, _ => rfl
  | m + 1, i, acc, w, h => by
    simp only [loopExec]
    have h1 := hc (UInt64.ofNat i) acc w h
    split
    · exact h1
    · simp only
      rw [loopExec_halted costModel cond body hc hb m _ _ _ (by rw [hb _ _ _ (by rw [h1]; exact h), h1]; exact h),
        hb _ _ _ (by rw [h1]; exact h), h1]

theorem ofNat_lt_ofNat {i N : Nat} (hN : N < UInt64.size) (hi : i ≤ N) :
    (UInt64.ofNat i < UInt64.ofNat N) ↔ i < N := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  simp only [UInt64.size] at hN
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## Reading and writing byte ranges -/

/-- The `n` bytes at address `a`. -/
def rd (h : Heap) (a : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => h (UInt64.ofNat a) :: rd h (a + 1) n

/-- Write bytes at address `a`, in order. -/
def wr (h : Heap) (a : Nat) : List UInt8 → Heap
  | [] => h
  | b :: bs => wr (h.store8 (UInt64.ofNat a) b) (a + 1) bs

/-- An extern's output write at a word address is `wr`. -/
theorem writeBytes_eq_wr : ∀ (h : Heap) (a : Nat) (bs : List UInt8),
    h.writeBytes (UInt64.ofNat a) bs = wr h a bs
  | _, _, [] => rfl
  | h, a, b :: bs => by
    simp only [Heap.writeBytes, wr]
    rw [show UInt64.ofNat a + 1 = UInt64.ofNat (a + 1) from (UInt64.ofNat_add a 1).symm]
    exact writeBytes_eq_wr _ _ bs

@[simp] theorem rd_length (h : Heap) (a n : Nat) : (rd h a n).length = n := by
  induction n generalizing a <;> simp [rd, *]

theorem ofNat_inj {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size)
    (h : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have := congrArg UInt64.toNat h
  simp only [UInt64.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

theorem ofNat_ne {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size) (h : a ≠ b) :
    UInt64.ofNat a ≠ UInt64.ofNat b := fun e => h (ofNat_inj ha hb e)

/-- Writing elsewhere leaves an address unchanged. -/
theorem wr_other (h : Heap) (a : Nat) (bs : List UInt8) (x : Nat) (hx : x < UInt64.size)
    (hb : a + bs.length ≤ UInt64.size) (hout : x < a ∨ a + bs.length ≤ x) :
    wr h a bs (UInt64.ofNat x) = h (UInt64.ofNat x) := by
  induction bs generalizing h a with
  | nil => rfl
  | cons b bs ih =>
    simp only [wr]
    rw [ih _ _ (by simp at hb; omega) (by simp at hout; omega)]
    simp only [Heap.store8]
    rw [ite_eq_right (ofNat_ne hx (by simp at hb; omega) (by simp at hout; omega))]

/-- Reading back what was written. -/
theorem rd_wr (h : Heap) (a : Nat) (bs : List UInt8) (hb : a + bs.length ≤ UInt64.size) :
    rd (wr h a bs) a bs.length = bs := by
  induction bs generalizing h a with
  | nil => rfl
  | cons b bs ih =>
    simp only [wr, List.length_cons, rd]
    rw [ih _ _ (by simp at hb; omega), wr_other _ _ _ _ (by simp at hb; omega)
      (by simp at hb; omega) (Or.inl (Nat.lt_succ_self _))]
    simp [Heap.store8]

/-- Reads depend only on the bytes read. -/
theorem rd_congr {h h' : Heap} {a n : Nat}
    (heq : ∀ i, i < n → h' (UInt64.ofNat (a + i)) = h (UInt64.ofNat (a + i))) :
    rd h' a n = rd h a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [rd]
    rw [show a = a + 0 by rfl, heq 0 (by omega), ih (fun i hi => by
      have := heq (i + 1) (by omega); rw [show a + 0 + 1 + i = a + (i + 1) by omega]; exact this)]

theorem rd_add (h : Heap) (a m n : Nat) : rd h a (m + n) = rd h a m ++ rd h (a + m) n := by
  induction m generalizing a with
  | zero => simp [rd]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [rd, ih, List.cons_append]
    rw [show a + 1 + m = a + (m + 1) by omega]

/-- A sub-range is a slice of the range. -/
theorem rd_slice (h : Heap) (a n o m : Nat) (hle : o + m ≤ n) :
    rd h (a + o) m = slice (rd h a n) o m := by
  rw [show n = o + (m + (n - o - m)) by omega, rd_add, rd_add]
  simp [slice]

/-- A range whose middle part changed is the old range spliced with the new middle. -/
theorem rd_splice {h h' : Heap} {a n o m : Nat} (hle : o + m ≤ n)
    (heq : ∀ i, i < n → (i < o ∨ o + m ≤ i) → h' (UInt64.ofNat (a + i)) = h (UInt64.ofNat (a + i))) :
    rd h' a n = splice (rd h a n) o (rd h' (a + o) m) := by
  rw [show n = o + (m + (n - o - m)) by omega, rd_add, rd_add, rd_add h, rd_add h]
  simp only [splice, rd_length]
  have e1 : rd h' a o = rd h a o := rd_congr fun i hi => heq i (by omega) (Or.inl hi)
  have e2 : rd h' (a + o + m) (n - o - m) = rd h (a + o + m) (n - o - m) :=
    rd_congr fun i hi => by
      have := heq (o + m + i) (by omega) (Or.inr (by omega))
      rw [show a + o + m + i = a + (o + m + i) by omega]; exact this
  rw [e1, e2]
  simp [List.drop_append]

/-! ## Bounded runs -/

/-- An address range `[lo, hi)` below `2^64`, the part of memory that a run may access. -/
structure Span where
  lo : Nat
  hi : Nat
  hi_lt : hi < UInt64.size

/-- The addresses from `first` up to, but not including, `stop` lie inside the span. This is a
proof-only fact, the shape of every hypothesis that says a frame or a buffer is in the run's
memory. -/
abbrev Span.Covers (span : Span) (first stop : Nat) : Prop := span.lo ≤ first ∧ stop ≤ span.hi

/-- An address at most the span's end is a word without wrapping. -/
theorem Span.toNat_ofNat (L : Span) {a : Nat} (h : a ≤ L.hi) : (UInt64.ofNat a).toNat = a := by
  have := L.hi_lt; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold UInt64.size at this; omega)]

/-- The span's first address as a word, which is where the run finds its data region. -/
abbrev Span.base (L : Span) : UInt64 := UInt64.ofNat L.lo

/-- The memory buffers of an extern call lie in the span `L`. -/
def ExtAccIn (L : Span) (f : Frame) : List ExtArg → Prop
  | [] => True
  | .mem a n :: as =>
    (L.lo ≤ (a.eval f).toNat ∧ (a.eval f).toNat + (n.eval f).toNat ≤ L.hi) ∧ ExtAccIn L f as
  | .outMem a n :: as =>
    (L.lo ≤ (a.eval f).toNat ∧ (a.eval f).toNat + (n.eval f).toNat ≤ L.hi) ∧ ExtAccIn L f as
  | .wordOut a :: as => (L.lo ≤ (a.eval f).toNat ∧ (a.eval f).toNat + 8 ≤ L.hi) ∧ ExtAccIn L f as
  | _ :: as => ExtAccIn L f as

/-- The memory access that the state `s` is about to make, if any, lies in the span `L`. -/
def AccIn (L : Span) (s : State) : Prop :=
  match s.cur with
  | .load w _ a off =>
    L.lo ≤ (a.eval s.frame + off).toNat ∧ (a.eval s.frame + off).toNat + w.bytes ≤ L.hi
  | .store w a off _ =>
    L.lo ≤ (a.eval s.frame + off).toNat ∧ (a.eval s.frame + off).toNat + w.bytes ≤ L.hi
  | .ext _ _ _ args _ => ExtAccIn L s.frame args
  | _ => True

/-- The callee of a Flat call statement: its name, declared frame size, memory need, lowered body
and return operands. Hoisting gives one source function several callees `f#h` that share a name,
so a callee, not a name, identifies the function a call runs. This is data. -/
structure Callee where
  /-- the callee's name -/
  name : String
  /-- the callee's declared frame size in words -/
  frame : Nat
  /-- the bytes from the callee's base pointer that it and its own callees use -/
  mem : Nat
  /-- the callee's lowered body -/
  body : Stmt
  /-- the operands the callee returns, read in its final frame -/
  ret : List Operand

/-- What a hooked call leaves behind: the words it returns, the memory and the world. This is
data. -/
structure HookOut where
  /-- the returned words, written to the caller's destination slots -/
  rets : List UInt64
  /-- the memory after the call -/
  mem : Heap
  /-- the world after the call -/
  world : World

/-- How a call of a callee that is not run as code, such as an import of a module, runs in one
step. Its outcome, cost and precondition read the argument words, the memory and the world, and
never the clock. This is data, except `pre`, a proposition. -/
structure CallHook where
  /-- the outcome of the call -/
  out : List UInt64 → Heap → World → HookOut
  /-- the clock ticks the call costs -/
  cost : List UInt64 → Heap → World → Nat
  /-- the precondition the caller must meet -/
  pre : List UInt64 → Heap → World → Prop

/-- The hook of the call that state `s` runs next, with its argument operands and destination
slot, when that statement is a call of a callee that `hooks` hooks. -/
def hookAt (hooks : Callee → Option CallHook) (s : State) : Option (CallHook × List Operand × Nat) :=
  match s.cur with
  | .call name fr mem body ret args d _ => (hooks ⟨name, fr, mem, body, ret⟩).map fun hk => (hk, args, d)
  | _ => none

/-- The hooked call `hk` with argument operands `args` and destination `d` from state `s`, in one
step: it finishes the call statement, writes the returned words from slot `d`, takes the outcome's
memory and world, and adds the call's cost to the clock. -/
def CallHook.step (hk : CallHook) (args : List Operand) (d : Nat) (s : State) : State :=
  let vs := args.map (Operand.eval s.frame)
  let o := hk.out vs s.mem s.world
  { s with cur := .skip, frame := s.frame.writes d o.rets, mem := o.mem, world := o.world,
           clock := s.clock + hk.cost vs s.mem s.world }

/-- One transition with the call hooks `hooks`: a halted state stutters, a hooked call runs its
hook, and every other state steps by `exec1`. -/
def stepH (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook)
    (s : State) : State :=
  if s.world.halted then s
  else
    match hookAt hooks s with
    | some (hk, args, d) => hk.step args d s
    | none => exec1 costModel D oracle s

/-- `n` transitions with the call hooks `hooks`. -/
def stepHN (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook) :
    Nat → State → State
  | 0, s => s
  | n + 1, s => stepHN costModel D oracle hooks n (stepH costModel D oracle hooks s)

/-- A running state at a hooked call meets the hook's precondition. -/
def HookPre (hooks : Callee → Option CallHook) (s : State) : Prop :=
  s.world.halted = false → ∀ hk args d, hookAt hooks s = some (hk, args, d) →
    hk.pre (args.map (Operand.eval s.frame)) s.mem s.world

/-- The state `s` with its clock set to zero, so that two states that differ only in their clocks
become equal. -/
def eraseClock (s : State) : State := { s with clock := 0 }

/-- How one run of compiled code is judged: the cost model that prices each step, the oracle that
answers extern calls, the memory range the code may touch, and, for an open run, the call hooks.
This is data, fixed for a whole run. -/
structure RunSetting where
  /-- the cost model that prices each step of the Flat code -/
  costModel : CostModel
  /-- the oracle that answers extern calls -/
  oracle : Oracle
  /-- the addresses the run may read and write -/
  span : Span
  /-- `none` for a closed run, which runs every call as code and counts the clock exactly; for an
  open run, the hook of each callee that runs in one step, and the clock is not tracked -/
  hooks : Option (Callee → Option CallHook) := none

/-- The hook of callee `c` in the run setting `run`, if `run` is open and hooks `c`. -/
def RunSetting.callHook (run : RunSetting) (c : Callee) : Option CallHook :=
  match run.hooks with
  | none => none
  | some hooks => hooks c

/-- No callee of the run setting `run` is hooked. -/
def RunSetting.Unhooked (run : RunSetting) : Prop := ∀ c, run.callHook c = none

/-- The state `s` is not at a call of a callee hooked in `run`. It holds by `trivial` for every
state whose statement is not a call. -/
def NoHook (run : RunSetting) (s : State) : Prop :=
  match s.cur with
  | .call name fr mem body ret _ _ _ => run.callHook ⟨name, fr, mem, body, ret⟩ = none
  | _ => True

/-- `s'` is reachable from `s` with the data region at `run.span.base`, and every state of the run
before `s'` accesses memory only in the span `run.span`. A closed run reaches `s'` exactly, clock
included. An open run runs each hooked call by its hook, reaches `s'` up to the clock with a clock
at most `s'`'s, and meets each hook's precondition on the way. -/
def ReachL (run : RunSetting) (s s' : State) : Prop :=
  match run.hooks with
  | none => ∃ n, nextN run.costModel run.span.base run.oracle n s = s' ∧
      ∀ m, m < n → AccIn run.span (nextN run.costModel run.span.base run.oracle m s)
  | some hooks => ∃ n, eraseClock (stepHN run.costModel run.span.base run.oracle hooks n s) = eraseClock s' ∧
      (stepHN run.costModel run.span.base run.oracle hooks n s).clock ≤ s'.clock ∧
      ∀ m, m < n → AccIn run.span (stepHN run.costModel run.span.base run.oracle hooks m s) ∧
        HookPre hooks (stepHN run.costModel run.span.base run.oracle hooks m s)

section ReachL
variable {run : RunSetting}

theorem stepHN_add (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook) :
    ∀ (m n : Nat) (s : State), stepHN costModel D oracle hooks (m + n) s =
      stepHN costModel D oracle hooks n (stepHN costModel D oracle hooks m s)
  | 0, n, s => by simp [stepHN]
  | m + 1, n, s => by
    rw [Nat.add_right_comm]; exact stepHN_add costModel D oracle hooks m n (stepH costModel D oracle hooks s)

/-- A step's result, clock aside, does not depend on the clock: only `tick` and a hooked call
read it, and both only add to it. -/
theorem stepH_erase (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook)
    (s : State) : eraseClock (stepH costModel D oracle hooks s) =
      eraseClock (stepH costModel D oracle hooks (eraseClock s)) := by
  obtain ⟨cur, kont, frame, mem, world, clock⟩ := s
  unfold stepH hookAt CallHook.step exec1 eraseClock
  cases cur <;> cases kont <;> simp <;> (repeat' split) <;> simp_all

theorem stepHN_erase (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook) :
    ∀ (n : Nat) {a b : State}, eraseClock a = eraseClock b →
      eraseClock (stepHN costModel D oracle hooks n a) = eraseClock (stepHN costModel D oracle hooks n b)
  | 0, _, _, h => h
  | n + 1, a, b, h => stepHN_erase costModel D oracle hooks n (by
      rw [stepH_erase, h, ← stepH_erase])

/-- A step adds to the clock what it adds from any state equal up to the clock. -/
theorem stepH_clock (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook)
    {a b : State} (h : eraseClock a = eraseClock b) :
    (stepH costModel D oracle hooks a).clock + b.clock = (stepH costModel D oracle hooks b).clock + a.clock := by
  obtain ⟨cur, kont, frame, mem, world, clock⟩ := a
  obtain ⟨cur', kont', frame', mem', world', clock'⟩ := b
  simp only [eraseClock, State.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
  unfold stepH hookAt CallHook.step exec1
  cases cur <;> cases kont <;> simp <;> (repeat' split) <;> (try simp_all) <;> omega

/-- Runs from states equal up to the clock add the same to their clocks. -/
theorem stepHN_clock (costModel : CostModel) (D : UInt64) (oracle : Oracle) (hooks : Callee → Option CallHook) :
    ∀ (n : Nat) {a b : State}, eraseClock a = eraseClock b →
      (stepHN costModel D oracle hooks n a).clock + b.clock = (stepHN costModel D oracle hooks n b).clock + a.clock
  | 0, _, _, _ => by simp only [stepHN]; omega
  | n + 1, a, b, h => by
    simp only [stepHN]
    have h1 := stepH_clock costModel D oracle hooks h
    have h2 := stepHN_clock costModel D oracle hooks n (a := stepH costModel D oracle hooks a)
      (b := stepH costModel D oracle hooks b) (by rw [stepH_erase, h, ← stepH_erase])
    omega

theorem AccIn.erase {L : Span} {a b : State} (h : eraseClock a = eraseClock b) (ha : AccIn L a) :
    AccIn L b := by
  have : AccIn L (eraseClock a) := ha
  rw [h] at this; exact this

theorem HookPre.erase {hooks : Callee → Option CallHook} {a b : State} (h : eraseClock a = eraseClock b)
    (ha : HookPre hooks a) : HookPre hooks b := by
  have : HookPre hooks (eraseClock a) := ha
  rw [h] at this; exact this

/-- At a state that is not at a hooked call, an open run's hooks find no call. -/
theorem NoHook.hookAt {hooks : Callee → Option CallHook} {s : State} (hh : run.hooks = some hooks)
    (hn : NoHook run s) : hookAt hooks s = none := by
  unfold NoHook at hn; unfold Flat.hookAt
  split <;> simp_all [RunSetting.callHook]

/-- A closed run reaches `s'` from `s` when `nextN` does, with every state before it in the span. -/
theorem ReachL.closed (hh : run.hooks = none) {s s' : State} :
    ReachL run s s' ↔ ∃ n, nextN run.costModel run.span.base run.oracle n s = s' ∧
      ∀ m, m < n → AccIn run.span (nextN run.costModel run.span.base run.oracle m s) := by
  unfold ReachL; rw [hh]

theorem ReachL.refl (s : State) : ReachL run s s := by
  unfold ReachL; split
  · exact ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨0, rfl, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem ReachL.trans {s₁ s₂ s₃ : State} (h₁ : ReachL run s₁ s₂) (h₂ : ReachL run s₂ s₃) :
    ReachL run s₁ s₃ := by
  unfold ReachL at *; rcases hh : run.hooks with _ | hooks <;> simp only [hh] at h₁ h₂ ⊢
  · -- closed: the runs compose exactly
    obtain ⟨m, rfl, hm⟩ := h₁; obtain ⟨n, rfl, hn⟩ := h₂
    refine ⟨m + n, nextN_add run.costModel run.span.base run.oracle m n s₁, fun i hi => ?_⟩
    by_cases hi' : i < m
    · exact hm i hi'
    · have := hn (i - m) (by omega)
      rw [← nextN_add] at this
      rwa [show m + (i - m) = i by omega] at this
  · -- open: the second run starts from a state equal to the first one's end up to the clock
    obtain ⟨m, e₁, c₁, hm⟩ := h₁; obtain ⟨n, e₂, c₂, hn⟩ := h₂
    have hrest := stepHN_erase run.costModel run.span.base run.oracle hooks
    refine ⟨m + n, ?_, ?_, fun i hi => ?_⟩
    · rw [stepHN_add, hrest n e₁, e₂]
    · have := stepHN_clock run.costModel run.span.base run.oracle hooks n e₁
      rw [stepHN_add]; omega
    · by_cases hi' : i < m
      · exact hm i hi'
      · have he := hrest (i - m) e₁
        rw [← stepHN_add, show m + (i - m) = i by omega] at he
        have := hn (i - m) (by omega)
        exact ⟨this.1.erase he.symm, this.2.erase he.symm⟩

/-- One transition of a running state that is not at a hooked call, whose access, if any, is in
the span `run.span`. -/
theorem ReachL.step' {s s' : State} (hw : s.world.halted = false)
    (h : ReachL run (exec1 run.costModel run.span.base run.oracle s) s')
    (ha : AccIn run.span s := by trivial) (hn : NoHook run s := by trivial) : ReachL run s s' := by
  unfold ReachL at *; rcases hh : run.hooks with _ | hooks <;> simp only [hh] at h ⊢
  · obtain ⟨n, rfl, hk⟩ := h
    refine ⟨n + 1, by simp [nextN, next_run hw], fun m hm => ?_⟩
    cases m with
    | zero => exact ha
    | succ m => simp only [nextN, next_run hw]; exact hk m (by omega)
  · -- open: the step is `exec1`, and no hook's precondition is due
    have hs : stepH run.costModel run.span.base run.oracle hooks s = exec1 run.costModel run.span.base run.oracle s := by
      simp [stepH, hw, hn.hookAt hh]
    obtain ⟨n, e, c, hk⟩ := h
    refine ⟨n + 1, by simpa [stepHN, hs] using e, by simpa [stepHN, hs] using c, fun m hm => ?_⟩
    cases m with
    | zero => exact ⟨ha, fun _ hk' a d hc => by simp [stepHN, hn.hookAt hh] at hc⟩
    | succ m => simp only [stepHN, hs]; exact hk m (by omega)

/-- In an open run, a run that reaches `s'` from `s` reaches every state `t'` equal to `s'` up to
the clock from every state `t` equal to `s` up to the clock, when `t'`'s clock is ahead of `s'`'s by
at least `t`'s lead over `s`, because a step's result up to the clock and its addition to the clock
do not depend on the clock. -/
theorem ReachL.erase {hooks : Callee → Option CallHook} (hh : run.hooks = some hooks)
    {s t s' t' : State} (hs : eraseClock s = eraseClock t) (hs' : eraseClock s' = eraseClock t')
    (hc : s'.clock + t.clock ≤ t'.clock + s.clock)
    (h : ReachL run s s') : ReachL run t t' := by
  unfold ReachL at *; rw [hh] at *
  obtain ⟨n, e, c, hn⟩ := h
  have hr := stepHN_erase run.costModel run.span.base run.oracle hooks
  have hcl := stepHN_clock run.costModel run.span.base run.oracle hooks n hs
  refine ⟨n, by rw [← hr n hs, e, hs'], by omega, fun m hm => ?_⟩
  have he := hr m hs
  exact ⟨(hn m hm).1.erase he, (hn m hm).2.erase he⟩

/-- In an open run, a running state at a hooked call that meets the hook's precondition steps by
the hook. -/
theorem ReachL.hook {hooks : Callee → Option CallHook} (hh : run.hooks = some hooks) {s s' : State}
    {hk : CallHook} {args : List Operand} {d : Nat} (hw : s.world.halted = false)
    (hc : hookAt hooks s = some (hk, args, d))
    (hpre : hk.pre (args.map (Operand.eval s.frame)) s.mem s.world) (ha : AccIn run.span s)
    (h : ReachL run (hk.step args d s) s') : ReachL run s s' := by
  unfold ReachL at *; rw [hh] at *
  have hs : stepH run.costModel run.span.base run.oracle hooks s = hk.step args d s := by
    simp [stepH, hw, hc]
  obtain ⟨n, e, c, hn⟩ := h
  refine ⟨n + 1, by simpa [stepHN, hs] using e, by simpa [stepHN, hs] using c, fun m hm => ?_⟩
  cases m with
  | zero => exact ⟨ha, fun _ hk' a d' hc' => by simp only [stepHN] at hc' ⊢; rw [hc] at hc'; cases hc'; exact hpre⟩
  | succ m => simp only [stepHN, hs]; exact hn m (by omega)

theorem ExtAccIn.mono {span span' : Span} {f : Frame} (h0 : span'.lo ≤ span.lo)
    (hL : span.hi ≤ span'.hi) : ∀ (as : List ExtArg), ExtAccIn span f as → ExtAccIn span' f as
  | [], _ => trivial
  | .mem _ _ :: as, h | .outMem _ _ :: as, h | .wordOut _ :: as, h =>
    ⟨by have := h.1; omega, ExtAccIn.mono h0 hL as h.2⟩
  | .word _ :: as, h | .bytes _ :: as, h | .out _ :: as, h => ExtAccIn.mono (f := f) h0 hL as h

theorem AccIn.mono {span span' : Span} {s : State} (h0 : span'.lo = span.lo)
    (hL : span.hi ≤ span'.hi) (h : AccIn span s) : AccIn span' s := by
  unfold AccIn at h ⊢
  split <;> simp_all
  all_goals first | omega | exact ExtAccIn.mono (Nat.le_of_eq h0) hL _ h

theorem ReachL.mono {span' : Span} {s s' : State} (h : ReachL run s s')
    (h0 : span'.lo = run.span.lo) (hL : run.span.hi ≤ span'.hi) :
    ReachL { run with span := span' } s s' := by
  have hb : span'.base = run.span.base := by rw [Span.base, Span.base, h0]
  unfold ReachL at *; rcases hh : run.hooks with _ | hooks <;> simp only [hh] at h ⊢
  · obtain ⟨n, h1, h2⟩ := h
    refine ⟨n, ?_, fun m hm => ?_⟩
    · first | (dsimp only; rw [hb]; exact h1) | (simp only [hb]; exact h1)
    · first | (dsimp only; rw [hb]; exact (h2 m hm).mono h0 hL) | (simp only [hb]; exact (h2 m hm).mono h0 hL)
  · obtain ⟨n, h1, hc, h2⟩ := h
    refine ⟨n, ?_, ?_, fun m hm => ?_⟩
    · first | (dsimp only; rw [hb]; exact h1) | (simp only [hb]; exact h1)
    · first | (dsimp only; rw [hb]; exact hc) | (simp only [hb]; exact hc)
    · first | (dsimp only; rw [hb]; exact ⟨(h2 m hm).1.mono h0 hL, (h2 m hm).2⟩) | (simp only [hb]; exact ⟨(h2 m hm).1.mono h0 hL, (h2 m hm).2⟩)

/-- The address `A` of an access, as a word, is in the span `run.span`. -/
theorem acc_ofNat {A b : Nat} (h1 : run.span.Covers A (A + b)) (h2 : A < UInt64.size) :
    run.span.Covers ((UInt64.ofNat A).toNat) ((UInt64.ofNat A).toNat + b) := by
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h2]; exact h1

end ReachL

/-! ## Tick-free, world-free code -/

/-- `st` runs from frame `f` and heap `h` to `f'` and `h'` in every continuation, touching neither
the world nor the clock and accessing memory only in the span `run.span`. -/
def Reaches (run : RunSetting) (st : Stmt) (f : Frame) (h : Heap) (f' : Frame)
    (h' : Heap) : Prop :=
  ∀ {bl : Blocks} (k : List Kont) (w : World) (c : Nat), w.halted = false →
    ReachL run ⟨st, k, f, h, w, c, bl⟩ ⟨.skip, k, f', h', w, c, bl⟩

/-- Scratch code runs: it reaches `f'` and `h'` and keeps every frame slot from `FR` on, where the
slot-resident variables live. -/
structure Runs (run : RunSetting) (st : Stmt) (f : Frame) (h : Heap)
    (f' : Frame)
    (h' : Heap) : Prop where
  run : Reaches run st f h f' h'
  /-- The slots from `FR` on are unchanged. -/
  keep : ∀ x, FR ≤ x → f' x = f x

section Runs
variable {run : RunSetting}

theorem Runs.skip (f : Frame) (h : Heap) : Runs run .skip f h f h :=
  ⟨fun _ _ _ _ => ReachL.refl _, fun _ _ => rfl⟩

theorem Runs.seq {a b : Stmt} {f f₁ f₂ : Frame} {h h₁ h₂ : Heap}
    (ha : Runs run a f h f₁ h₁) (hb : Runs run b f₁ h₁ f₂ h₂) :
    Runs run (.seq a b) f h f₂ h₂ := by
  refine ⟨fun k w c hw => ?_, fun x hx => (hb.keep x hx).trans (ha.keep x hx)⟩
  refine ReachL.step' hw ?_
  simp only [exec1]
  exact (ha.run _ w c hw).trans (ReachL.step' hw (by simp only [exec1]; exact hb.run k w c hw))

theorem Frame.set_keep (f : Frame) {x : Nat} (v : UInt64) (hx : x < FR) :
    ∀ y, FR ≤ y → f.set x v y = f y :=
  fun _ hy => Frame.set_ne _ _ (by omega)

theorem Reaches.mov (x : Nat) (o : Operand) (f : Frame) (h : Heap) :
    Reaches run (.mov x o) f h (f.set x (o.eval f)) h :=
  fun _ _ _ hw => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _)

theorem Reaches.bin (op : BinOp) (x : Nat) (a b : Operand) (f : Frame) (h : Heap) :
    Reaches run (.bin op x a b) f h (f.set x (op.eval (a.eval f) (b.eval f))) h :=
  fun _ _ _ hw => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _)

theorem Reaches.load (w : Width) (x : Nat) (a : Operand) (off : UInt64) (f : Frame) (h : Heap)
    (ha : run.span.Covers ((a.eval f + off).toNat) ((a.eval f + off).toNat + w.bytes)) :
    Reaches run (.load w x a off) f h (f.set x (h.load w (a.eval f + off))) h :=
  fun _ _ _ hw => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _) ha

theorem Reaches.seq {a b : Stmt} {f f₁ f₂ : Frame} {h h₁ h₂ : Heap}
    (ha : Reaches run a f h f₁ h₁) (hb : Reaches run b f₁ h₁ f₂ h₂) :
    Reaches run (.seq a b) f h f₂ h₂ := fun k w c hw =>
  ReachL.step' hw (by
    simp only [exec1]
    exact (ha _ w c hw).trans (ReachL.step' hw (by simp only [exec1]; exact hb k w c hw)))

theorem Reaches.congr {st : Stmt} {f f₁ f' : Frame} {h h₁ h' : Heap}
    (hr : Reaches run st f h f₁ h₁) (hf : f₁ = f') (hh : h₁ = h') :
    Reaches run st f h f' h' := hf ▸ hh ▸ hr

theorem Runs.mov (x : Nat) (o : Operand) (f : Frame) (h : Heap) (hx : x < FR := by decide) :
    Runs run (.mov x o) f h (f.set x (o.eval f)) h :=
  ⟨Reaches.mov x o f h, Frame.set_keep f _ hx⟩

theorem Runs.bin (op : BinOp) (x : Nat) (a b : Operand) (f : Frame) (h : Heap)
    (hx : x < FR := by decide) :
    Runs run (.bin op x a b) f h (f.set x (op.eval (a.eval f) (b.eval f))) h :=
  ⟨fun _ _ _ hw => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _),
    Frame.set_keep f _ hx⟩

theorem Runs.load (w : Width) (x : Nat) (a : Operand) (off : UInt64) (f : Frame) (h : Heap)
    (ha : run.span.Covers ((a.eval f + off).toNat) ((a.eval f + off).toNat + w.bytes))
    (hx : x < FR := by decide) :
    Runs run (.load w x a off) f h (f.set x (h.load w (a.eval f + off))) h :=
  ⟨fun _ _ _ hw => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _) ha,
    Frame.set_keep f _ hx⟩

theorem Runs.store (w : Width) (a : Operand) (off : UInt64) (b : Operand) (f : Frame) (h : Heap)
    (ha : run.span.Covers ((a.eval f + off).toNat) ((a.eval f + off).toNat + w.bytes)) :
    Runs run (.store w a off b) f h f (h.store w (a.eval f + off) (b.eval f)) :=
  ⟨fun _ _ _ hw => ReachL.step' hw (by simp only [exec1]; exact ReachL.refl _) ha,
    fun _ _ => rfl⟩

theorem Runs.ite_false {c : Operand} {t e : Stmt} {f f' : Frame} {h h' : Heap}
    (hc : c.eval f = 0) (he : Runs run e f h f' h') : Runs run (.ite c t e) f h f' h' :=
  ⟨fun k w cl hw => ReachL.step' hw (by simp only [exec1, hc, ↓reduceIte]; exact he.run k w cl hw),
    he.keep⟩

theorem Runs.congr {st : Stmt} {f f₁ f' : Frame} {h h₁ h' : Heap} (hr : Runs run st f h f₁ h₁)
    (hf : f₁ = f') (hh : h₁ = h') : Runs run st f h f' h' := hf ▸ hh ▸ hr

end Runs

/-! ## Address arithmetic -/

theorem ofNat_add_ofNat (a b : Nat) : UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) :=
  (UInt64.ofNat_add a b).symm

/-! ## Byte copies -/

theorem store8_eq (h : Heap) (a : UInt64) (b : UInt8) :
    h.store .w8 a b.toUInt64 = h.store8 a b := by
  simp [Heap.store]

/-! ## Little-endian words -/

/-- A 64-bit load reads the little-endian word of the 8 bytes. -/
theorem load64_eq (h : Heap) (A : Nat) : h.load .w64 (UInt64.ofNat A) = decodeLE (rd h A 8) := by
  simp only [Heap.load, rd, decodeLE, List.range, List.range.loop, List.foldr, ofNat_add_ofNat,
    Nat.add_zero]

/-- A byte load reads the byte. -/
theorem load8_eq (h : Heap) (A : Nat) : h.load .w8 (UInt64.ofNat A) = decodeLE (rd h A 1) := by
  simp [Heap.load, rd, decodeLE]

/-- Storing a 64-bit word writes its 8 little-endian bytes. -/
theorem store64_eq (h : Heap) (A : Nat) (v : UInt64) :
    h.store .w64 (UInt64.ofNat A) v = wr h A (natBytes 8 v.toNat) := by
  rw [natBytes8_eq]
  simp only [Heap.store, List.range, List.range.loop, List.foldl, wr, ofNat_add_ofNat]
  have e : ∀ i : Nat, (8 * UInt64.ofNat i) = UInt64.ofNat (8 * i) := fun i => by
    rw [UInt64.ofNat_mul]; rfl
  simp only [e]
  rfl

/-- Writing a concatenation writes its parts in turn. -/
theorem wr_append : ∀ (h : Heap) (a : Nat) (xs ys : List UInt8),
    wr h a (xs ++ ys) = wr (wr h a xs) (a + xs.length) ys
  | _, _, [], _ => rfl
  | h, a, x :: xs, ys => by
    simp only [List.cons_append, wr, List.length_cons]
    rw [wr_append _ _ xs ys, show a + 1 + xs.length = a + (xs.length + 1) by omega]

/-- `writeB1` writes constant bytes and leaves the frame unchanged. -/
theorem writeB1_runs {run : RunSetting} (db : Operand) :
    ∀ (bs : List UInt8) (d D : Nat) (f : Frame) (h : Heap), db.eval f = UInt64.ofNat D →
      run.span.Covers (D + d) (D + d + bs.length) → D + d + bs.length ≤ UInt64.size →
      Runs run (writeB1 db d bs) f h f (wr h (D + d) bs)
  | [], _, _, f, h, _, _, _ => Runs.skip _ _
  | b :: bs, d, D, f, h, hD, hL, hU => by
    simp only [List.length_cons] at hL hU
    refine Runs.seq (Runs.congr (Runs.store _ _ _ _ _ _ (by
      rw [hD, ofNat_add_ofNat]; exact acc_ofNat (by simp only [Width.bytes]; omega) (by omega)))
      rfl rfl) ?_
    have := writeB1_runs (run := run) db bs (d + 1) D f
      (h.store .w8 (db.eval f + UInt64.ofNat d) (Operand.eval f (.imm b.toUInt64))) hD
      (by omega) (by omega)
    refine Runs.congr this rfl ?_
    rw [hD]
    simp only [eval_imm, store8_eq, ofNat_add_ofNat, wr]
    rw [show D + (d + 1) = D + d + 1 by omega]

/-- `writeB` writes constant bytes and leaves the frame unchanged. -/
theorem writeB_runs {run : RunSetting} (db : Operand) :
    ∀ (bs : List UInt8) (d D : Nat) (f : Frame) (h : Heap), db.eval f = UInt64.ofNat D →
      run.span.Covers (D + d) (D + d + bs.length) → D + d + bs.length ≤ UInt64.size →
      Runs run (writeB db d bs) f h f (wr h (D + d) bs)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs, d, D, f, h, hD, hL, hU => by
    simp only [List.length_cons] at hL hU
    let w := [b0, b1, b2, b3, b4, b5, b6, b7]
    have hw : natBytes 8 (decodeLE w).toNat = w := by
      rw [decodeLE_toNat w (by simp [w])]; exact natBytes_natOfBytes w
    have hs : h.store .w64 (db.eval f + UInt64.ofNat d) (Operand.eval f (.imm (decodeLE w))) =
        wr h (D + d) w := by
      rw [hD, eval_imm, ofNat_add_ofNat, store64_eq, hw]
    simp only [writeB]
    refine Runs.seq (Runs.congr (Runs.store _ _ _ _ _ _ (by
      rw [hD, ofNat_add_ofNat]; exact acc_ofNat (by simp only [Width.bytes]; omega) (by omega)))
      rfl rfl) ?_
    rw [hs]
    have := writeB_runs (run := run) db bs (d + 8) D f (wr h (D + d) w) hD
      (by omega) (by omega)
    refine Runs.congr this rfl ?_
    rw [show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs) = w ++ bs from rfl, wr_append]
    simp only [w, List.length_cons, List.length_nil]
    rw [show D + (d + 8) = D + d + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega]
  | [], _, _, f, h, _, _, _ => Runs.skip _ _
  | [_], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU
  | [_, _], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU
  | [_, _, _], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU
  | [_, _, _, _], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU
  | [_, _, _, _, _], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU
  | [_, _, _, _, _, _], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU
  | [_, _, _, _, _, _, _], d, D, f, h, hD, hL, hU => writeB1_runs db _ d D f h hD hL hU

/-- `copyB` copies `len` bytes between disjoint ranges, and changes only `RT` in the frame. -/
theorem copyB_runs {run : RunSetting} (sb db : Operand) (hsb : sb ≠ .slot RT)
    (hdb : db ≠ .slot RT) :
    ∀ (len so d S D : Nat) (f : Frame) (h : Heap),
      sb.eval f = UInt64.ofNat S → db.eval f = UInt64.ofNat D →
      S + so + len ≤ UInt64.size → D + d + len ≤ UInt64.size →
      (S + so + len ≤ D + d ∨ D + d + len ≤ S + so) →
      (run.span.Covers (S + so) (S + so + len)) → (run.span.Covers (D + d) (D + d + len)) →
      ∃ f', (∀ x, x ≠ RT → f' x = f x) ∧
        Runs run (copyB sb so db d len) f h f' (wr h (D + d) (rd h (S + so) len)) := by
  intro len so d
  induction so, d, len using copyB.induct with
  | case1 => intro _ _ f h _ _ _ _ _ _ _; exact ⟨f, fun _ _ => rfl, Runs.skip _ _⟩
  | case2 so d len ih =>
    intro S D f h hS hD hs hd hdisj hSL hDL
    rw [copyB.eq_2]
    have hevS : ∀ g : Frame, (∀ x, x ≠ RT → g x = f x) → sb.eval g = UInt64.ofNat S := by
      intro g hg; cases sb with
      | imm w => exact hS
      | slot y => simp only [Operand.eval] at hS ⊢; rw [hg y (fun e => hsb (by rw [e]))]; exact hS
    have hevD : ∀ g : Frame, (∀ x, x ≠ RT → g x = f x) → db.eval g = UInt64.ofNat D := by
      intro g hg; cases db with
      | imm w => exact hD
      | slot y => simp only [Operand.eval] at hD ⊢; rw [hg y (fun e => hdb (by rw [e]))]; exact hD
    let B := rd h (S + so) 8
    let f₁ := f.set RT (decodeLE B)
    let h₁ := wr h (D + d) B
    have hf₁ : ∀ x, x ≠ RT → f₁ x = f x := fun x hx => Frame.set_ne _ _ hx
    obtain ⟨f', hf', hr⟩ := ih S D f₁ h₁
      (hevS f₁ hf₁) (hevD f₁ hf₁) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨f', fun x hx => (hf' x hx).trans (hf₁ x hx), ?_⟩
    have hrd : rd h₁ (S + (so + 8)) len = rd h (S + so + 8) len := by
      rw [show S + (so + 8) = S + so + 8 by omega]
      exact rd_congr fun i hi => wr_other _ _ _ _ (by omega) (by simp [B]; omega)
        (by simp [B]; omega)
    have hfinal : wr h₁ (D + (d + 8)) (rd h₁ (S + (so + 8)) len) =
        wr h (D + d) (rd h (S + so) (len + 8)) := by
      rw [hrd, Nat.add_comm len 8, rd_add, wr_append]
      simp [h₁, B]; rw [show D + (d + 8) = D + d + 8 by omega]
    rw [← hfinal]
    have hB : natBytes 8 (decodeLE B).toNat = B := by
      rw [decodeLE_toNat _ (by simp [B])]
      have := natBytes_natOfBytes B; simp only [B, rd_length] at this; exact this
    refine Runs.seq (f₁ := f₁) (h₁ := h) (Runs.congr (Runs.load _ _ _ _ _ _ (by
      rw [hS, ofNat_add_ofNat]; exact acc_ofNat (by simp only [Width.bytes]; omega) (by omega)))
      (by simp only [f₁, B, hS, ofNat_add_ofNat, load64_eq]) rfl) (Runs.seq ?_ hr)
    refine Runs.congr (Runs.store _ _ _ _ _ _ (by
      rw [hevD _ hf₁, ofNat_add_ofNat]; exact acc_ofNat (by simp only [Width.bytes]; omega)
        (by omega))) rfl ?_
    have e1 : Operand.eval f₁ (.slot RT) = decodeLE B := by simp [f₁, Operand.eval]
    rw [e1, hevD _ hf₁, ofNat_add_ofNat, store64_eq, hB]
  | case3 so d len hne ih =>
    intro S D f h hS hD hs hd hdisj hSL hDL
    rw [copyB.eq_3 _ _ _ _ _ hne]
    have hevS : ∀ g : Frame, (∀ x, x ≠ RT → g x = f x) → sb.eval g = UInt64.ofNat S := by
      intro g hg; cases sb with
      | imm w => exact hS
      | slot y => simp only [Operand.eval] at hS ⊢; rw [hg y (fun e => hsb (by rw [e]))]; exact hS
    have hevD : ∀ g : Frame, (∀ x, x ≠ RT → g x = f x) → db.eval g = UInt64.ofNat D := by
      intro g hg; cases db with
      | imm w => exact hD
      | slot y => simp only [Operand.eval] at hD ⊢; rw [hg y (fun e => hdb (by rw [e]))]; exact hD
    let b := h (UInt64.ofNat (S + so))
    let f₁ := f.set RT b.toUInt64
    let h₁ := h.store8 (UInt64.ofNat (D + d)) b
    have hf₁ : ∀ x, x ≠ RT → f₁ x = f x := fun x hx => Frame.set_ne _ _ hx
    obtain ⟨f', hf', hr⟩ := ih S D f₁ h₁
      (hevS f₁ hf₁) (hevD f₁ hf₁) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨f', fun x hx => (hf' x hx).trans (hf₁ x hx), ?_⟩
    have hrd : rd h₁ (S + (so + 1)) len = rd h (S + so + 1) len := by
      rw [show S + (so + 1) = S + so + 1 by omega]
      refine rd_congr fun i hi => ?_
      simp only [h₁, Heap.store8]
      rw [ite_eq_right (ofNat_ne (by omega) (by omega) (by omega))]
    have hfinal : wr h₁ (D + (d + 1)) (rd h₁ (S + (so + 1)) len) =
        wr h (D + d) (rd h (S + so) (len + 1)) := by
      rw [hrd]; simp only [rd, wr, h₁, b]; rw [show D + (d + 1) = D + d + 1 by omega]
    rw [← hfinal]
    have hl : f.set RT (h.load .w8 (sb.eval f + UInt64.ofNat so)) = f₁ := by
      simp only [f₁, b, hS, ofNat_add_ofNat, Heap.load]
    refine Runs.seq (Runs.congr (Runs.load _ _ _ _ _ _ (by
      rw [hS, ofNat_add_ofNat]; exact acc_ofNat (by simp only [Width.bytes]; omega) (by omega))) hl rfl)
      (Runs.seq ?_ hr)
    refine Runs.congr (Runs.store _ _ _ _ _ _ (by
      rw [hevD _ hf₁, ofNat_add_ofNat]; exact acc_ofNat (by simp only [Width.bytes]; omega)
        (by omega))) rfl ?_
    have e1 : Operand.eval f₁ (.slot RT) = b.toUInt64 := by simp [f₁, Operand.eval]
    rw [e1, hevD _ hf₁, ofNat_add_ofNat, store8_eq]


end Millipede.Flat
