module

public import Millipede.Backend.Liveness

/-!
# One step of Lin, instruction by instruction

One rewriting lemma per instruction for `Millipede.Lin.step`, and how `findLabel` depends only on
the labels a code defines, so the checkers' simulations need not unfold `step`.
-/

namespace Millipede.Backend

open Millipede.Lin

/-! ## Labels -/

/-- The label an instruction defines, if it is a label. -/
@[expose]
public def labelOf {L : Type} : Instr L → Option Nat
  | .label l => some l
  | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. |
    .call .. | .syscall .. | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => none

/-- `findLabel` looks at one instruction at a time, and only at the label it defines. -/
public theorem findLabel_cons {L : Type} (instr : Instr L) (code : List (Instr L)) (l : Nat) :
    findLabel (instr :: code) l =
      if labelOf instr = some l then some 0 else (findLabel code l).map (· + 1) := by
  cases instr <;> simp [findLabel, labelOf]

/-- Two codes that define the same labels at the same indices find every label at the same index. -/
public theorem findLabel_congr {L M : Type} {code : List (Instr L)} {code' : List (Instr M)}
    (agree : code.map labelOf = code'.map labelOf) (l : Nat) :
    findLabel code l = findLabel code' l := by
  induction code generalizing code' with
  | nil =>
    cases code' with
    | nil => rfl
    | cons => simp at agree
  | cons _ _ ih =>
    cases code' with
    | nil => simp at agree
    | cons _ _ =>
      simp only [List.map_cons, List.cons.injEq] at agree
      simp [findLabel_cons, agree.1, ih agree.2]

/-- A label that `findLabel` finds is a label instruction at that index. -/
public theorem findLabel_get {L : Type} {code : List (Instr L)} {l pc : Nat}
    (found : findLabel code l = some pc) : code[pc]? = some (.label l) := by
  induction code generalizing pc with
  | nil => simp [findLabel] at found
  | cons instr code ih =>
    rw [findLabel_cons] at found
    split at found
    · rename_i hl
      obtain rfl : instr = .label l := by
        cases instr <;> simp only [labelOf, Option.some.injEq, reduceCtorEq] at hl
        subst hl
        rfl
      cases found
      rfl
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp found
      simpa using ih hq

/-! ## Valuations -/

section Vals

variable {L : Type} [DecidableEq L] {width : Nat}

/-- `setVals` succeeds exactly when the lists have the same length. -/
public theorem setVals_isSome (vals : L → Word width) (dsts : List L) (values : List (Word width))
    (len : dsts.length = values.length) : ∃ vals', setVals vals dsts values = some vals' := by
  induction dsts generalizing vals values <;> cases values <;> simp_all [setVals]

/-- `setVals` leaves a location that is not a destination as it was. -/
public theorem setVals_other {vals vals' : L → Word width} {dsts : List L}
    {values : List (Word width)} (h : setVals vals dsts values = some vals') {l : L}
    (notDst : l ∉ dsts) : vals' l = vals l := by
  induction dsts generalizing vals values with
  | nil =>
    cases values with
    | nil =>
      cases h
      rfl
    | cons _ _ => cases h
  | cons _ _ ih =>
    cases values with
    | nil => cases h
    | cons _ _ =>
      simp only [List.mem_cons, not_or] at notDst
      rw [ih h notDst.2]
      simp [setVal, notDst.1]

/-- Inputs for relating `setVals` on two stores across a location renaming. This is data. -/
public structure SetValsPair (L M : Type) (width : Nat) where
  /-- the renaming from source locations to target locations -/
  rename : L → M
  /-- the source store before writing -/
  srcVals : L → Word width
  /-- the source store after writing -/
  srcVals' : L → Word width
  /-- the target store before writing -/
  dstVals : M → Word width
  /-- the target store after writing -/
  dstVals' : M → Word width
  /-- the source destinations written -/
  dsts : List L
  /-- the values written -/
  values : List (Word width)

/-- Evidence that `setVals` succeeded on both sides of a `SetValsPair` with distinct renamed
destinations. This is proof-only evidence. -/
public structure SetValsPairOk {L M : Type} [DecidableEq L] [DecidableEq M] {width : Nat}
    (pair : SetValsPair L M width) : Prop where
  /-- the source write succeeded -/
  srcOk : setVals pair.srcVals pair.dsts pair.values = some pair.srcVals'
  /-- the renamed target write succeeded -/
  dstOk : setVals pair.dstVals (pair.dsts.map pair.rename) pair.values = some pair.dstVals'
  /-- the renamed destinations are pairwise distinct -/
  distinct : (pair.dsts.map pair.rename).Nodup

/-- Auxiliary induction proving `setVals_map` over the destination and value lists. -/
private theorem setVals_map_go {M : Type} [DecidableEq M] (rename : L → M) :
    ∀ {vals vals' : L → Word width} {mvals mvals' : M → Word width} {dsts : List L}
      {values : List (Word width)},
      setVals vals dsts values = some vals' →
        setVals mvals (dsts.map rename) values = some mvals' →
        (dsts.map rename).Nodup → ∀ {l : L}, l ∈ dsts → mvals' (rename l) = vals' l
  | _, _, _, _, [], _, _, _, _, _, mem => by simp at mem
  | _, _, _, _, dst :: dsts, [], h, _, _, _, _ => by simp [setVals] at h
  | _, _, _, _, dst :: dsts, value :: values, h, h', distinct, l, mem => by
    simp only [List.map_cons, List.nodup_cons, setVals] at distinct h h'
    by_cases hl : l ∈ dsts
    · exact setVals_map_go rename h h' distinct.2 hl
    · obtain rfl : l = dst := by simpa [hl] using mem
      rw [setVals_other h' distinct.1, setVals_other h hl]
      simp [setVal]

/-- Setting distinct destinations' images under a renaming gives each its destination's word. -/
public theorem setVals_map {M : Type} [DecidableEq M] (pair : SetValsPair L M width)
    (ok : SetValsPairOk pair) {l : L} (mem : l ∈ pair.dsts) :
    pair.dstVals' (pair.rename l) = pair.srcVals' l :=
  setVals_map_go pair.rename ok.srcOk ok.dstOk ok.distinct mem

end Vals

/-! ## One step per instruction -/

section Step

variable {L : Type} [DecidableEq L] {width : Nat} (setting : Setting L width)
  {code : List (Instr L)} {state : State L width}

/-- A step past the end of the code is stuck. -/
public theorem step_none (h : code[state.pc]? = none) : step setting code state = none := by
  simp [step, h]

/-- A `mov` sets its destination to the word of its source. -/
public theorem step_mov {dst : L} {src : Operand L} (h : code[state.pc]? = some (.mov dst src)) :
    step setting code state =
      some (state.next (setVal state.vals dst (Operand.eval state.vals src))) := by
  simp [step, h]

/-- A `bin` sets its destination to the operation on the words of its operands. -/
public theorem step_bin {dst : L} {op : Flat.BinOp} {lhs rhs : Operand L}
    (h : code[state.pc]? = some (.bin dst op lhs rhs)) :
    step setting code state =
      some
        (state.next
          (setVal state.vals dst
            (op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)))) := by
  simp [step, h]

/-- A `frameAddr` sets its destination to an address in the frame's data block. -/
public theorem step_frameAddr {dst : L} {offset : Nat}
    (h : code[state.pc]? = some (.frameAddr dst offset)) :
    step setting code state =
      some
        (state.next (setVal state.vals dst (BitVec.ofNat width (setting.dataAddr + offset)))) := by
  simp [step, h]

/-- A `load` sets its destination to the word it reads, and is stuck when it cannot read. -/
public theorem step_load {dst : L} {w : Flat.Width} {addr : Operand L} {offset : Nat}
    (h : code[state.pc]? = some (.load dst w addr offset)) :
    step setting code state =
      (loadWord width state.mem w.bytes (effectiveAddr (Operand.eval state.vals addr) offset)).map
        fun value => state.next (setVal state.vals dst value) := by
  simp [step, h]

/-- A `store` writes memory, and is stuck when it cannot write. -/
public theorem step_store {w : Flat.Width} {addr src : Operand L} {offset : Nat}
    (h : code[state.pc]? = some (.store w addr offset src)) :
    step setting code state =
      (storeWord state.mem w.bytes (effectiveAddr (Operand.eval state.vals addr) offset)
            (Operand.eval state.vals src)).map
        fun mem =>
        .running
          { state with
            pc := state.pc + 1, mem } := by
  simp [step, h]

/-- A `loadIdx` sets its destination to the word it reads, and is stuck when it cannot read. -/
public theorem step_loadIdx {dst : L} {w : Flat.Width} {base index : Operand L} {scale offset : Nat}
    (h : code[state.pc]? = some (.loadIdx dst w base index scale offset)) :
    step setting code state =
      (loadWord width state.mem w.bytes
            (indexedAddr (Operand.eval state.vals base) (Operand.eval state.vals index) scale
              offset)).map
        fun value => state.next (setVal state.vals dst value) := by
  simp [step, h]

/-- A `storeIdx` writes memory, and is stuck when it cannot write. -/
public theorem step_storeIdx {w : Flat.Width} {base index src : Operand L} {scale offset : Nat}
    (h : code[state.pc]? = some (.storeIdx w base index scale offset src)) :
    step setting code state =
      (storeWord state.mem w.bytes
            (indexedAddr (Operand.eval state.vals base) (Operand.eval state.vals index) scale
              offset)
            (Operand.eval state.vals src)).map
        fun mem =>
        .running
          { state with
            pc := state.pc + 1, mem } := by
  simp [step, h]

/-- A `call` runs the callee, destroys the clobbered locations and sets the results. -/
public theorem step_call {sym : String} {args : List (Operand L)} {dsts : List L} {cCall : Bool}
    (h : code[state.pc]? = some (.call sym args dsts cCall)) :
    step setting code state =
      (setting.calls sym state.world (Operand.evalList state.vals args) state.mem).bind
        fun outcome =>
        (setVals
              (fun l =>
                if setting.clobbered l then setting.junk (state.calls + 1) l else state.vals l)
              dsts outcome.results).map
          fun vals =>
          .running
            { state with
              pc := state.pc + 1, vals, mem := outcome.mem, world := outcome.world,
              calls := state.calls + 1 } := by
  simp only [step, h]
  cases setting.calls sym state.world (Operand.evalList state.vals args) state.mem <;> rfl

/-- A `syscall` makes the system call and sets its destination to the result. -/
public theorem step_syscall {args : List (Operand L)} {dst : L}
    (h : code[state.pc]? = some (.syscall args dst)) :
    step setting code state =
      (setting.syscalls.perform setting.oracle state.world state.mem
            (Operand.evalList state.vals args)).bind
        fun outcome =>
        (setVals state.vals [dst] outcome.results).map fun vals =>
          .running
            { state with
              pc := state.pc + 1, vals, mem := outcome.mem, world := outcome.world,
              calls := state.calls + 1 } := by
  simp only [step, h]
  cases
      setting.syscalls.perform setting.oracle state.world state.mem
        (Operand.evalList state.vals args) <;>
    rfl

/-- A `label` does nothing. -/
public theorem step_label {l : Nat} (h : code[state.pc]? = some (.label l)) :
    step setting code state = some (state.next state.vals) := by simp [step, h]

/-- A `tick` charges its cost. -/
public theorem step_tick {n : Nat} (h : code[state.pc]? = some (.tick n)) :
    step setting code state =
      some
        (.running
          { state with
            pc := state.pc + 1, cost := state.cost + n }) := by
  simp [step, h]

/-- A `jmp` jumps to its label. -/
public theorem step_jmp {l : Nat} (h : code[state.pc]? = some (.jmp l)) :
    step setting code state = state.jump code l := by simp [step, h]

/-- A `jnz` jumps when its operand is not zero and goes on otherwise. -/
public theorem step_jnz {cond : Operand L} {l : Nat} (h : code[state.pc]? = some (.jnz cond l)) :
    step setting code state =
      if Operand.eval state.vals cond ≠ 0 then state.jump code l
      else some (state.next state.vals) := by
  simp [step, h]

/-- A `jcmp` jumps when its comparison holds and goes on otherwise. -/
public theorem step_jcmp {cmp : Cmp} {lhs rhs : Operand L} {l : Nat}
    (h : code[state.pc]? = some (.jcmp cmp lhs rhs l)) :
    step setting code state =
      if cmp.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs) then state.jump code l
      else some (state.next state.vals) := by
  simp [step, h]

/-- A `ret` returns the words of its operands, the memory, the world and the cost. -/
public theorem step_ret {vals : List (Operand L)} (h : code[state.pc]? = some (.ret vals)) :
    step setting code state =
      some
        (.returned
          {
            outcome :=
              { results := Operand.evalList state.vals vals, mem := state.mem,
                world := state.world },
            cost := state.cost }) := by
  simp [step, h]

/-- One step depends on the code only through the instruction at the index and the labels. -/
public theorem step_congr {code' : List (Instr L)} (same : code[state.pc]? = code'[state.pc]?)
    (labels : ∀ l, findLabel code l = findLabel code' l) :
    step setting code state = step setting code' state := by
  unfold step
  rw [same]
  cases code'[state.pc]? with
  | none => rfl
  | some instr => cases instr <;> simp [State.jump, labels]

/-- A step that keeps running goes to the next instruction or to a label. -/
public theorem step_pc {state' : State L width}
    (h : step setting code state = some (.running state')) :
    state'.pc = state.pc + 1 ∨ ∃ l, findLabel code l = some state'.pc := by
  cases hget : code[state.pc]? with
  | none =>
    rw [step_none setting hget] at h
    cases h
  | some
    instr =>
    have ofJump :
      ∀ {l},
        state.jump code l = some (.running state') →
          state'.pc = state.pc + 1 ∨ ∃ l, findLabel code l = some state'.pc :=
      fun {l} hj => by
      simp only [State.jump, Option.map_eq_some_iff, Config.running.injEq] at hj
      obtain ⟨_, hq, rfl⟩ := hj
      exact .inr ⟨l, hq⟩
    cases instr <;> simp only [step, hget] at h
    case mov | bin | frameAddr | label |
      tick =>
      simp only [State.next, Option.some.injEq, Config.running.injEq] at h
      subst h
      exact .inl rfl
    case load | store | loadIdx |
      storeIdx =>
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      simp only [State.next, Config.running.injEq] at h
      rw [← h]
      exact .inl rfl
    case call | syscall =>
      split at h
      · cases h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Config.running.injEq] at h
      rw [← h]
      exact .inl rfl
    case jmp => exact ofJump h
    case jnz | jcmp =>
      split at h
      · exact ofJump h
      simp only [State.next, Option.some.injEq, Config.running.injEq] at h
      subst h
      exact .inl rfl
    case ret => cases h

/-- A step of an instruction that is not a jump goes to `state.pc + 1`. -/
public theorem step_nonJump_pc {state' : State L width} {instr : Instr L}
    (hi : code[state.pc]? = some instr)
    (hnj :
      match instr with
      | .jmp _ | .jnz _ _ | .jcmp _ _ _ _ => False
      | _ => True)
    (h : step setting code state = some (.running state')) : state'.pc = state.pc + 1 := by
  cases instr <;> simp only [step, hi] at h
  case jmp | jnz | jcmp => exact False.elim hnj
  case ret => cases h
  case mov | bin | frameAddr | label |
    tick =>
    simp only [State.next, Option.some.injEq, Config.running.injEq] at h
    subst h
    rfl
  case load | store | loadIdx |
    storeIdx =>
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    simp only [State.next, Config.running.injEq] at h
    rw [← h]
  case call | syscall =>
    split at h
    · cases h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Config.running.injEq] at h
    rw [← h]

end Step

/-! ## Label mapping -/

/-- Apply `f` to every label defined or targeted by an instruction. -/
@[expose]
public def mapInstrLabels {L : Type} (f : Nat → Nat) : Instr L → Instr L
  | .label l => .label (f l)
  | .jmp l => .jmp (f l)
  | .jnz c l => .jnz c (f l)
  | .jcmp cmp lhs rhs l => .jcmp cmp lhs rhs (f l)
  | i => i

/-- Mapping labels with `id` leaves every instruction unchanged. -/
@[simp]
public theorem mapInstrLabels_id {L : Type} (instr : Instr L) :
    mapInstrLabels id instr = instr := by cases instr <;> rfl

/-! ## Memory view algebra -/

section Memory

/-- The byte `Memory.writeNat` leaves at address `a`. -/
public theorem Memory.writeNat_bytes (mem : Memory) (addr count value a : Nat) :
    (mem.writeNat addr count value).bytes a =
      if addr ≤ a ∧ a < addr + count then UInt8.ofNat (value / 256 ^ (a - addr))
      else mem.bytes a := by
  simp only [Memory.writeNat, Memory.writeBytes,
    show (Memory.natBytes value count).length = count by simp [Memory.natBytes]]
  split
  · simp [Memory.natBytes, List.getD_eq_getElem?_getD, show a - addr < count by omega]
  · rfl

/-- `Memory.writeNat` leaves every byte outside `[addr, addr + count)` unchanged. -/
public theorem Memory.writeNat_bytes_apart (mem : Memory) {addr count : Nat} (value : Nat) {a : Nat}
    (apart : a < addr ∨ addr + count ≤ a) : (mem.writeNat addr count value).bytes a = mem.bytes a :=
  (Memory.writeNat_bytes mem addr count value a).trans (ite_eq_right_iff.mpr (by omega))

/-- Two `Memory.writeNat`s of the same value at `[addr, addr + count)` agree on that range. -/
public theorem Memory.writeNat_bytes_inside (mem mem' : Memory) {addr count value a : Nat}
    (inside : addr ≤ a ∧ a < addr + count) :
    (mem.writeNat addr count value).bytes a = (mem'.writeNat addr count value).bytes a := by
  simp [Memory.writeNat_bytes, inside]

/-- Reading `count + 1` bytes reads `addr` as the low byte and `count` bytes from `addr + 1`. -/
public theorem Memory.readNat_succ (mem : Memory) (addr count : Nat) :
    mem.readNat addr (count + 1) = mem.readNat (addr + 1) count * 256 + (mem.bytes addr).toNat := by
  simp only [Memory.readNat, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  congr 2
  simp only [Nat.succ_eq_add_one, Nat.add_comm _ 1, Nat.add_assoc, Nat.add_left_comm addr 1]

/-- `Memory.readNat` depends only on the bytes in `[addr, addr + count)`. -/
public theorem Memory.readNat_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readNat addr count = mem.readNat addr count := by
  induction count generalizing addr with
  | zero => rfl
  | succ _ ih =>
    rw [Memory.readNat_succ, Memory.readNat_succ,
      ih
        (fun i lt => by
          have hSame := same (i + 1) (by omega)
          rwa [Nat.add_assoc, Nat.add_comm 1 i]),
      show mem'.bytes addr = mem.bytes addr from same 0 (by omega)]

/-- `Memory.readNat` over bytes matching `value / 256 ^ i` equals `value % 256 ^ count`. -/
public theorem Memory.readNat_of_bytes (mem : Memory) (addr count value : Nat)
    (holds : ∀ i, i < count → mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) :
    mem.readNat addr count = value % 256 ^ count := by
  induction count generalizing addr value with
  | zero => simp [Memory.readNat, Nat.mod_one]
  | succ count
    ih =>
    rw [Memory.readNat_succ,
      ih (addr + 1) (value / 256)
        (fun i lt => by
          have hAt := holds (i + 1) (by omega)
          rw [Nat.add_assoc, Nat.add_comm 1 i, hAt, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

/-- Reading `count` bytes yields a number below `2 ^ (8 * count)`. -/
public theorem Memory.readNat_lt_two_pow (mem : Memory) (addr count : Nat) :
    mem.readNat addr count < 2 ^ (8 * count) := by
  have hpow : 256 ^ count = 2 ^ (8 * count) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  rw [← hpow]
  clear hpow
  induction count generalizing addr with
  | zero => simp [Memory.readNat]
  | succ n ih =>
    rw [Memory.readNat_succ, Nat.pow_succ']
    have ih1 : mem.readNat (addr + 1) n + 1 ≤ 256 ^ n := ih (addr + 1)
    have hb : (mem.bytes addr).toNat < 256 := UInt8.toNat_lt (mem.bytes addr)
    calc
      mem.readNat (addr + 1) n * 256 + (mem.bytes addr).toNat
      _ < (mem.readNat (addr + 1) n + 1) * 256 := by omega
      _ ≤ 256 ^ n * 256 := Nat.mul_le_mul_right 256 ih1
      _ = 256 * 256 ^ n := Nat.mul_comm _ _

/-- Whether bytes may be read or written depends only on `regions`. -/
public theorem Memory.access_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    (addr count : Nat) :
    mem'.readable addr count = mem.readable addr count ∧
      mem'.writable addr count = mem.writable addr count := by
  simp [Memory.readable, Memory.writable, regions]

/-- Reading back `count` bytes immediately after `Memory.writeNat` returns `value % 2 ^ (8 * count)`. -/
public theorem Memory.loadWord_writeNat {width : Nat} {mem : Memory} {addr count value : Nat}
    (writable : mem.writable addr count = true) :
    loadWord width (mem.writeNat addr count value) count addr =
      some (BitVec.ofNat width (value % 2 ^ (8 * count))) := by
  have hpow : 256 ^ count = 2 ^ (8 * count) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  have read : (mem.writeNat addr count value).readNat addr count = value % 2 ^ (8 * count) := by
    rw [Memory.readNat_of_bytes _ addr count value fun i lt => by
        rw [Memory.writeNat_bytes]
        simp [lt],
      hpow]
  have readable :=
    (Memory.access_of_regions (mem := mem) (mem' := mem.writeNat addr count value) rfl addr count).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

/-- A loaded word of `count` bytes fits below `2 ^ (8 * count)`. -/
public theorem loadWord_toNat_lt_bytes {width : Nat} {mem : Memory} {count addr : Nat}
    {value : Word width} (hload : loadWord width mem count addr = some value) :
    value.toNat < 2 ^ (8 * count) := by
  simp only [loadWord] at hload
  split at hload
  · cases hload
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Memory.readNat_lt_two_pow mem addr count)
  · cases hload

end Memory

end Millipede.Backend
