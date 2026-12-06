module

public import Millipede.Backend.LinStep

/-!
# The checker of register allocation

Register allocation turns a Lin function over frame slots into one over locations. The allocator
proposes an `Allocation`, which gives every slot one location, the new code as one entry per old
instruction, and the slots live before every old instruction. Each entry is the old instruction
with every slot replaced by its location, or nothing, when the instruction is a definition that
nothing reads or a move of a slot to itself. `checkAlloc` validates the proposal one instruction
at a time and refuses it with a message naming the instruction, so the allocator and the liveness
analysis that feeds it are not trusted.

At each instruction the checker asks four things. The slots the instruction reads are live before
it. The live annotation is closed under the flow of the code, so a slot live after the instruction
is written by it or live before it. A slot the instruction writes does not share its location
with another slot live after it, unless that slot is the source of a move. A slot live across a
call sits in a location the call keeps. At the entry, every live slot is a parameter, and the
parameters have distinct locations.

`AllocCheck.sound` says that when the checker accepts, the new function returns whatever the old
function returns, for every setting of the old function and every setting of the new one that
agree on everything but the locations a call destroys and the junk words they receive. The proof
is a forward simulation, `alloc_step`, in which each location holds the word of every live slot
assigned to it, and `AllocCheck.runSteps_sim` extends it to runs of any length, which also covers
runs that have not returned yet.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin

variable {M : Type} [DecidableEq M]

/-! ## Renaming -/

/-- An operand with its slot replaced by the slot's location. -/
def renameOperand (loc : Nat → M) : Operand Nat → Operand M
  | .loc x => .loc (loc x)
  | .imm value => .imm value

/-- An instruction with every slot replaced by the slot's location. -/
def renameInstr (loc : Nat → M) : Instr Nat → Instr M
  | .mov dst src => .mov (loc dst) (renameOperand loc src)
  | .bin dst op lhs rhs => .bin (loc dst) op (renameOperand loc lhs) (renameOperand loc rhs)
  | .frameAddr dst offset => .frameAddr (loc dst) offset
  | .load dst w addr offset => .load (loc dst) w (renameOperand loc addr) offset
  | .store w addr offset src => .store w (renameOperand loc addr) offset (renameOperand loc src)
  | .call sym args dsts => .call sym (args.map (renameOperand loc)) (dsts.map loc)
  | .syscall args dst => .syscall (args.map (renameOperand loc)) (loc dst)
  | .label l => .label l
  | .jmp l => .jmp l
  | .jnz cond l => .jnz (renameOperand loc cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (renameOperand loc lhs) (renameOperand loc rhs) l
  | .ret vals => .ret (vals.map (renameOperand loc))
  | .tick n => .tick n

/-- Renaming keeps the labels. -/
@[simp] theorem labelOf_renameInstr (loc : Nat → M) (instr : Instr Nat) :
    labelOf (renameInstr loc instr) = labelOf instr := by
  cases instr <;> rfl

/-! ## Allocations -/

/-- What the allocator proposes for one function. This is data the compiler computes and the
checker validates; nothing in it is trusted. -/
structure Allocation (M : Type) where
  /-- the location of each slot, slot `n` at index `n`; a slot past the end is at `default` -/
  locs : List M
  /-- the new code, one entry per old instruction, `none` where the instruction is dropped -/
  code : List (Option (Instr M))
  /-- the slots live before each old instruction -/
  live : List (List Nat)
  /-- the number of stack slots the locations use -/
  stackSlots : Nat
  deriving Repr

variable [Inhabited M]

/-- The location of a slot. -/
def Allocation.loc (alloc : Allocation M) (slot : Nat) : M := alloc.locs.getD slot default

/-- The function the allocation makes of `fn`. -/
def Allocation.apply (alloc : Allocation M) (fn : Fn Nat) : Fn M where
  name := fn.name
  params := fn.params.map alloc.loc
  results := fn.results
  dataBytes := fn.dataBytes
  stackSlots := alloc.stackSlots
  code := alloc.code.filterMap id

/-- The slots live before the instruction at `pc`. -/
def liveAt (live : List (List Nat)) (pc : Nat) : List Nat := live.getD pc []

/-- The slots live after the instruction `instr` at `pc`: those live before its successors. -/
def liveAfter (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat) (instr : Instr Nat) :
    List Nat :=
  (successors code pc instr).flatMap (liveAt live)

/-! ## The checker -/

/-- Whether the locations of the slots `instr` writes are free of the other slots live after it,
`out`, and whether every slot live across a call is at a location the call keeps. A move may
share the location of its source. -/
def keptOk (loc : Nat → M) (clobbers : M → Bool) (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst src => out.all fun x => x == dst || src == .loc x || loc x != loc dst
  | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .syscall _ dst =>
    out.all fun x => x == dst || loc x != loc dst
  | .call _ _ dsts =>
    decide (dsts.map loc).Nodup &&
      out.all fun x => dsts.contains x || (!(dsts.map loc).contains (loc x) && !clobbers (loc x))
  | _ => true

/-- Whether the allocation may drop `instr`: a definition of a slot that is dead after it, `out`,
or a move between two slots at one location. -/
def droppable (loc : Nat → M) (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst (.loc src) => loc dst == loc src || !out.contains dst
  | .mov dst (.imm _) | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ => !out.contains dst
  | _ => false

/-- Check the entry of the allocation for the instruction `instr` at `pc`. -/
def checkAt (loc : Nat → M) (clobbers : M → Bool) (code : List (Instr Nat))
    (live : List (List Nat)) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) :
    Except String Unit :=
  let inn : List Nat := liveAt live pc
  let out : List Nat := liveAfter code live pc instr
  if !(usesOf instr).all inn.contains then
    .error s!"instruction {pc} reads a slot that is not live before it"
  else if !out.all (fun x => (defsOf instr).contains x || inn.contains x) then
    .error s!"the slots live after instruction {pc} are not live before it"
  else match entry with
    | some instr' =>
      if instr' = renameInstr loc instr then
        if keptOk loc clobbers instr out then .ok ()
        else .error s!"instruction {pc} overwrites the location of a live slot"
      else .error s!"instruction {pc} is not the old instruction over locations"
    | none =>
      if droppable loc instr out then .ok ()
      else .error s!"instruction {pc} is dropped but its result is live"

/-- Check every entry of the allocation from index `pc` on. -/
def checkCode (loc : Nat → M) (clobbers : M → Bool) (code : List (Instr Nat))
    (live : List (List Nat)) : Nat → List (Instr Nat) → List (Option (Instr M)) → Except String Unit
  | _, [], [] => .ok ()
  | pc, instr :: rest, entry :: entries => do
    checkAt loc clobbers code live pc instr entry
    checkCode loc clobbers code live (pc + 1) rest entries
  | _, _, _ => .error "the allocation does not give one entry per instruction"

/-- Check the allocation `alloc` of `fn`, where a call destroys the locations `clobbers` marks,
and give the allocated function when the check passes. -/
def checkAlloc (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) : Except String (Fn M) := do
  if !(liveAt alloc.live 0).all fn.params.contains then
    throw s!"{fn.name} reads a slot before writing it"
  if !decide (fn.params.map alloc.loc).Nodup then
    throw s!"two parameters of {fn.name} share a location"
  checkCode alloc.loc clobbers fn.code alloc.live 0 fn.code alloc.code
  return alloc.apply fn

/-! ## What the checker establishes -/

/-- What the checker establishes about the instruction at one index. This is proof-only
evidence. -/
structure CheckedAt (loc : Nat → M) (clobbers : M → Bool) (code : List (Instr Nat))
    (live : List (List Nat)) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) : Prop where
  /-- the slots the instruction reads are live before it -/
  uses : ∀ x ∈ usesOf instr, x ∈ liveAt live pc
  /-- a slot live after the instruction is written by it or live before it -/
  closed : ∀ x ∈ liveAfter code live pc instr, x ∈ defsOf instr ∨ x ∈ liveAt live pc
  /-- a kept instruction is renamed and keeps the live slots; a dropped one may be dropped -/
  entryOk : match entry with
    | some instr' => instr' = renameInstr loc instr ∧
        keptOk loc clobbers instr (liveAfter code live pc instr) = true
    | none => droppable loc instr (liveAfter code live pc instr) = true

theorem checkAt_ok {loc : Nat → M} {clobbers : M → Bool} {code : List (Instr Nat)}
    {live : List (List Nat)} {pc : Nat} {instr : Instr Nat} {entry : Option (Instr M)}
    (ok : checkAt loc clobbers code live pc instr entry = .ok ()) :
    CheckedAt loc clobbers code live pc instr entry := by
  unfold checkAt at ok
  simp only at ok
  split at ok
  · simp at ok
  · rename_i uses
    split at ok
    · simp at ok
    · rename_i closed
      simp only [Bool.not_eq_true', List.all_eq_false, List.contains_iff_mem, Bool.or_eq_true,
        decide_eq_true_eq, not_exists, not_and, not_or, Bool.not_eq_false] at uses closed
      refine ⟨fun x hx => by simpa using uses x hx, fun x hx => ?_, ?_⟩
      · by_cases hd : x ∈ defsOf instr
        · exact .inl hd
        · exact .inr (by simpa [hd] using closed x hx)
      · cases entry with
        | some instr' =>
          simp only at ok ⊢
          split at ok
          · split at ok
            · exact ⟨by assumption, by assumption⟩
            · simp at ok
          · simp at ok
        | none =>
          simp only at ok ⊢
          split at ok
          · assumption
          · simp at ok

theorem checkCode_ok {loc : Nat → M} {clobbers : M → Bool} {code : List (Instr Nat)}
    {live : List (List Nat)} {pc : Nat} {instrs : List (Instr Nat)}
    {entries : List (Option (Instr M))}
    (ok : checkCode loc clobbers code live pc instrs entries = .ok ()) :
    entries.length = instrs.length ∧
      ∀ i instr, instrs[i]? = some instr → ∃ entry, entries[i]? = some entry ∧
        CheckedAt loc clobbers code live (pc + i) instr entry := by
  induction instrs generalizing pc entries with
  | nil => cases entries <;> simp_all [checkCode]
  | cons instr rest ih =>
    cases entries with
    | nil => simp [checkCode] at ok
    | cons entry entries =>
      simp only [checkCode, bind, Except.bind] at ok
      split at ok
      · simp at ok
      · rename_i here
        obtain ⟨len, later⟩ := ih ok
        refine ⟨by simpa using len, fun i instr' hi => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact ⟨entry, rfl, by simpa using checkAt_ok here⟩
        | succ i =>
          obtain ⟨e, he, checked⟩ := later i instr' (by simpa using hi)
          exact ⟨e, by simpa using he, by rw [show pc + (i + 1) = pc + 1 + i by omega]; exact checked⟩

/-- What `checkAlloc` establishes about the whole function. This is proof-only evidence. -/
structure AllocChecked (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) : Prop where
  /-- every slot live at the entry is a parameter -/
  entryLive : ∀ x ∈ liveAt alloc.live 0, x ∈ fn.params
  /-- the parameters have distinct locations -/
  paramsDistinct : (fn.params.map alloc.loc).Nodup
  /-- there is one entry per instruction -/
  length : alloc.code.length = fn.code.length
  /-- every instruction passes the check -/
  at_ : ∀ pc instr, fn.code[pc]? = some instr → ∃ entry, alloc.code[pc]? = some entry ∧
    CheckedAt alloc.loc clobbers fn.code alloc.live pc instr entry

theorem checkAlloc_ok {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M} {fn' : Fn M}
    (ok : checkAlloc clobbers fn alloc = .ok fn') :
    AllocChecked clobbers fn alloc ∧ fn' = alloc.apply fn := by
  unfold checkAlloc at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp at ok
  · rename_i entryLive
    split at ok
    · simp at ok
    · rename_i distinct
      split at ok
      · simp at ok
      · rename_i checked
        simp only [Except.ok.injEq] at ok
        obtain ⟨len, at_⟩ := checkCode_ok checked
        simp only [Bool.not_eq_true', List.all_eq_false, List.contains_iff_mem, not_exists,
          not_and, Bool.not_eq_false, decide_eq_true_eq] at entryLive distinct
        refine ⟨⟨fun x hx => by simpa using entryLive x hx, distinct, len,
          fun pc instr h => by simpa using at_ pc instr h⟩, ok.symm⟩

end Millipede.Backend

/-! ## Positions in the new code -/

namespace Millipede.Backend

open Millipede.Lin

/-- The index in `entries.filterMap id` of the entry at `pc`: the number of kept entries before
it. -/
def keptBefore {α : Type} (entries : List (Option α)) (pc : Nat) : Nat :=
  ((entries.take pc).filterMap id).length

theorem keptBefore_get {α : Type} {entries : List (Option α)} {pc : Nat} {a : α}
    (h : entries[pc]? = some (some a)) : (entries.filterMap id)[keptBefore entries pc]? = some a := by
  induction entries generalizing pc with
  | nil => simp at h
  | cons e entries ih =>
    cases pc with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [keptBefore]
    | succ pc =>
      simp only [List.getElem?_cons_succ] at h
      cases e with
      | none => simpa [keptBefore] using ih h
      | some b => simpa [keptBefore] using ih h

theorem keptBefore_succ {α : Type} {entries : List (Option α)} {pc : Nat} {e : Option α}
    (h : entries[pc]? = some e) :
    keptBefore entries (pc + 1) = keptBefore entries pc + (if e.isSome then 1 else 0) := by
  simp only [keptBefore, List.take_add_one, h, Option.toList_some, List.filterMap_append,
    List.length_append]
  cases e <;> simp

@[simp] theorem keptBefore_zero {α : Type} (entries : List (Option α)) :
    keptBefore entries 0 = 0 := by
  simp [keptBefore]

@[simp] theorem keptBefore_cons_none {α : Type} (entries : List (Option α)) (pc : Nat) :
    keptBefore (none :: entries) (pc + 1) = keptBefore entries pc := by
  simp [keptBefore]

@[simp] theorem keptBefore_cons_some {α : Type} (entries : List (Option α)) (a : α) (pc : Nat) :
    keptBefore (some a :: entries) (pc + 1) = keptBefore entries pc + 1 := by
  simp [keptBefore]

/-- In the new code, a label lies at the index of the kept entry of the old label, when the
entries keep exactly the old labels. -/
theorem findLabel_filterMap {L M : Type} {code : List (Instr L)} {entries : List (Option (Instr M))}
    (labels : entries.map (·.bind labelOf) = code.map labelOf) (l : Nat) :
    findLabel (entries.filterMap id) l = (findLabel code l).map (keptBefore entries) := by
  induction code generalizing entries with
  | nil => cases entries <;> simp_all [findLabel]
  | cons instr rest ih =>
    cases entries with
    | nil => simp at labels
    | cons e entries =>
      simp only [List.map_cons, List.cons.injEq] at labels
      obtain ⟨head, tail⟩ := labels
      cases e with
      | none =>
        simp only [Option.bind_none] at head
        rw [List.filterMap_cons_none rfl, ih tail, findLabel_cons, ← head]
        simp only [reduceCtorEq, ↓reduceIte, Option.map_map]
        congr 1
      | some j =>
        simp only [Option.bind_some] at head
        rw [List.filterMap_cons_some (f := id) (b := j) rfl, findLabel_cons, findLabel_cons, head, ih tail]
        split
        · simp
        · simp only [Option.map_map]
          congr 1

/-! ## The simulation -/

variable {M : Type} [DecidableEq M] [Inhabited M] {width : Nat}

/-- Two settings agree for an allocation: the setting `dst` of the new function has the oracle,
system calls, calls and data block of the setting `src` of the old one, no call destroys a slot
of the old function, and a call destroys in the new function only locations that `clobbers`
marks. Junk words are free on both sides. This is proof-only evidence. -/
structure SettingsAgree (clobbers : M → Bool) (src : Setting Nat width) (dst : Setting M width) :
    Prop where
  /-- the same oracle -/
  oracle : dst.oracle = src.oracle
  /-- the same system calls -/
  syscalls : dst.syscalls = src.syscalls
  /-- the same meaning of every symbol -/
  calls : dst.calls = src.calls
  /-- the same data block -/
  dataAddr : dst.dataAddr = src.dataAddr
  /-- a call destroys no slot of the old function -/
  srcKeeps : ∀ x, src.clobbered x = false
  /-- a call destroys only locations that the checker knows it destroys -/
  dstClobbers : ∀ l, dst.clobbered l = true → clobbers l = true

/-- A state of the old function and a state of the new one correspond: the new one is at the
kept entry of the old instruction, memory, world, cost and calls agree, and the location of every
live slot holds the slot's word. This is proof-only evidence. -/
structure Matches (alloc : Allocation M) (state : State Nat width) (state' : State M width) :
    Prop where
  /-- the new state is at the position of the old instruction in the new code -/
  pc : state'.pc = keptBefore alloc.code state.pc
  /-- the same memory -/
  mem : state'.mem = state.mem
  /-- the same events -/
  world : state'.world = state.world
  /-- the same cost -/
  cost : state'.cost = state.cost
  /-- the same number of calls -/
  calls : state'.calls = state.calls
  /-- every live slot's location holds the slot's word -/
  vals : ∀ x ∈ liveAt alloc.live state.pc, state'.vals (alloc.loc x) = state.vals x

/-- Configurations of the old and the new function correspond: running states that match, or the
same outcome. -/
def ConfigMatches (alloc : Allocation M) : Config Nat width → Config M width → Prop
  | .running state, .running state' => Matches alloc state state'
  | .returned out, .returned out' => out' = out
  | _, _ => False

/-- An operand whose slots have their words at their locations evaluates alike after renaming. -/
theorem eval_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {op : Operand Nat} (agree : ∀ x ∈ operandLocs op, vals' (loc x) = vals x) :
    Operand.eval vals' (renameOperand loc op) = Operand.eval vals op := by
  cases op <;> simp_all [operandLocs, renameOperand, Operand.eval]

theorem evalList_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {ops : List (Operand Nat)} (agree : ∀ x ∈ ops.flatMap operandLocs, vals' (loc x) = vals x) :
    Operand.evalList vals' (ops.map (renameOperand loc)) = Operand.evalList vals ops := by
  simp only [Operand.evalList, List.map_map]
  apply List.map_congr_left
  intro op hop
  exact eval_rename fun x hx => agree x (List.mem_flatMap.mpr ⟨op, hop, hx⟩)

/-- The slots live before a successor are live after the instruction. -/
theorem liveAt_succ_sub {code : List (Instr Nat)} {live : List (List Nat)} {pc q : Nat}
    {instr : Instr Nat} (hq : q ∈ successors code pc instr) :
    ∀ x ∈ liveAt live q, x ∈ liveAfter code live pc instr :=
  fun _ hx => List.mem_flatMap.mpr ⟨q, hq, hx⟩

/-- After a definition of `d` that the allocation drops, the live slots keep their words. -/
theorem vals_drop {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {inn out : List Nat} {d : Nat} {value : Word width}
    (agree : ∀ x ∈ inn, vals' (loc x) = vals x) (closed : ∀ x ∈ out, x ∈ [d] ∨ x ∈ inn)
    (dead : d ∉ out) : ∀ x ∈ out, vals' (loc x) = setVal vals d value x := by
  intro x hx
  have hne : x ≠ d := fun e => dead (e ▸ hx)
  rcases closed x hx with h | h
  · simp_all
  · simp [setVal, hne, agree x h]

/-- After a definition of `d` that the allocation keeps, every live slot's location holds the
slot's word, when no other live slot shares `d`'s location or the one that does holds the
defined word. -/
theorem vals_def {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {inn out : List Nat} {d : Nat} {value : Word width}
    (agree : ∀ x ∈ inn, vals' (loc x) = vals x) (closed : ∀ x ∈ out, x ∈ [d] ∨ x ∈ inn)
    (keep : ∀ x ∈ out, x ≠ d → loc x ≠ loc d ∨ value = vals x) :
    ∀ x ∈ out, setVal vals' (loc d) value (loc x) = setVal vals d value x := by
  intro x hx
  by_cases hxd : x = d
  · subst hxd; simp [setVal]
  · have hin : x ∈ inn := by simpa [hxd] using closed x hx
    simp only [setVal, hxd, ↓reduceIte]
    split
    · rcases keep x hx hxd with h | h
      · exact absurd ‹_› h
      · exact h
    · exact agree x hin

/-- Running one step from a running configuration is `step`. -/
theorem runSteps_one {L : Type} [DecidableEq L] (setting : Setting L width)
    (code : List (Instr L)) (state : State L width) :
    runSteps setting code 1 (.running state) = step setting code state := by
  simp only [runSteps]
  cases step setting code state <;> rfl

/-- `setVals` of one destination succeeds exactly on one value. -/
theorem setVals_single {L : Type} [DecidableEq L] {vals vals' : L → Word width} {d : L}
    {values : List (Word width)} (h : setVals vals [d] values = some vals') :
    ∃ value, values = [value] ∧ vals' = setVal vals d value := by
  match values, h with
  | [value], h => exact ⟨value, rfl, by simpa [setVals] using h.symm⟩

/-- `setVals` succeeds only on lists of the same length. -/
theorem setVals_length {L : Type} [DecidableEq L] {vals vals' : L → Word width} {dsts : List L}
    {values : List (Word width)} (h : setVals vals dsts values = some vals') :
    dsts.length = values.length := by
  induction dsts generalizing vals values with
  | nil => cases values <;> simp_all [setVals]
  | cons d dsts ih =>
    cases values with
    | nil => simp [setVals] at h
    | cons v values => simpa using ih h

end Millipede.Backend
