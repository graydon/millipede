module

public import Millipede.Backend.LinStep

/-!
# The checker of register allocation

The allocator proposes an `Allocation` of a Lin function over frame slots, and `checkAlloc`
validates it one instruction at a time, so neither the allocator nor its liveness is trusted. It
asks that the slots an instruction reads are live before it, that liveness is closed under the
flow of the code, that a slot written shares its location with no other live slot but a move's
source, that a slot live across a call sits where calls keep it, and that the parameters have
distinct locations.

`AllocCheck.sound` says that when the checker accepts, the new function returns whatever the old
one returns. The proof is a forward simulation, `runSteps_sim`, in which each location holds the
word of every live slot assigned to it, and `AllocCheck.run_sim` states it for whole functions.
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
  | .loadIdx dst w base index scale offset =>
    .loadIdx (loc dst) w (renameOperand loc base) (renameOperand loc index) scale offset
  | .storeIdx w base index scale offset src =>
    .storeIdx w (renameOperand loc base) (renameOperand loc index) scale offset
      (renameOperand loc src)
  | .call sym args dsts cCall => .call sym (args.map (renameOperand loc)) (dsts.map loc) cCall
  | .syscall args dst => .syscall (args.map (renameOperand loc)) (loc dst)
  | .label l => .label l
  | .jmp l => .jmp l
  | .jnz cond l => .jnz (renameOperand loc cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (renameOperand loc lhs) (renameOperand loc rhs) l
  | .ret vals => .ret (vals.map (renameOperand loc))
  | .tick n => .tick n

omit [DecidableEq M] in
/-- Renaming keeps the labels. -/
@[simp] theorem labelOf_renameInstr (loc : Nat → M) (instr : Instr Nat) :
    labelOf (renameInstr loc instr) = labelOf instr := by
  cases instr <;> rfl

/-! ## Allocations -/

/-- What the allocator proposes for one function. This is data the checker validates, untrusted. -/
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
  hiddenResult := fn.hiddenResult
  hiddenCalls := fn.hiddenCalls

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
  | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ | .syscall _ dst =>
    out.all fun x => x == dst || loc x != loc dst
  | .call _ _ dsts _ =>
    decide (dsts.map loc).Nodup &&
      out.all fun x => dsts.contains x || (!(dsts.map loc).contains (loc x) && !clobbers (loc x))
  | .store .. | .storeIdx .. | .label _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => true

/-- Whether the allocation may drop `instr`: a definition dead in `out`, or a move in place. -/
def droppable (loc : Nat → M) (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst (.loc src) => loc dst == loc src || !out.contains dst
  | .mov dst (.imm _) | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _
  | .loadIdx dst _ _ _ _ _ => !out.contains dst
  | .store .. | .storeIdx .. | .call .. | .syscall .. | .label _ | .jmp _ | .jnz ..
  | .jcmp .. | .ret _ | .tick _ => false

/-- What the checker holds fixed while it checks the entries of one function. This is data, built
by `checkAlloc` from the function and the proposal. -/
structure CheckCtx (M : Type) where
  /-- the location of each slot -/
  loc : Nat → M
  /-- the locations a call destroys -/
  clobbers : M → Bool
  /-- the old code, over slots -/
  code : List (Instr Nat)
  /-- the slots live before each old instruction -/
  live : List (List Nat)

/-- The slots live after the instruction `instr` at `pc` of the checked code. -/
abbrev CheckCtx.liveAfter (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) : List Nat :=
  Backend.liveAfter ctx.code ctx.live pc instr

/-- Check the allocation's entry for `instr` at `pc`, given the slots live after it, `out`. -/
def checkEntry (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (out : List Nat) :
    Option (Instr M) → Except String Unit
  | some instr' =>
    if instr' = renameInstr ctx.loc instr then
      if keptOk ctx.loc ctx.clobbers instr out then .ok ()
      else .error s!"instruction {pc} overwrites the location of a live slot"
    else .error s!"instruction {pc} is not the old instruction over locations"
  | none =>
    if droppable ctx.loc instr out then .ok ()
    else .error s!"instruction {pc} is dropped but its result is live"

/-- Check the instruction `instr` at `pc` and its entry `entry` of the allocation. -/
def checkAt (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) :
    Except String Unit :=
  let inn : List Nat := liveAt ctx.live pc
  let out : List Nat := ctx.liveAfter pc instr
  if !(usesOf instr).all inn.contains && !(entry.isNone && (defsOf instr).all (!out.contains ·)) then
    .error s!"instruction {pc} reads a slot that is not live before it"
  else if !out.all (fun x => (defsOf instr).contains x || inn.contains x) then
    .error s!"the slots live after instruction {pc} are not live before it"
  else checkEntry ctx pc instr out entry

/-- Check every entry of the allocation from index `pc` on. -/
def checkCode (ctx : CheckCtx M) :
    Nat → List (Instr Nat) → List (Option (Instr M)) → Except String Unit
  | _, [], [] => .ok ()
  | pc, instr :: rest, entry :: entries => do
    checkAt ctx pc instr entry
    checkCode ctx (pc + 1) rest entries
  | _, _, _ => .error "the allocation does not give one entry per instruction"

/-- The checker's view of the allocation `alloc` of `fn`, where calls destroy `clobbers`. -/
abbrev Allocation.checkCtx (alloc : Allocation M) (clobbers : M → Bool) (fn : Fn Nat) :
    CheckCtx M :=
  { loc := alloc.loc, clobbers, code := fn.code, live := alloc.live }

/-- Check the allocation `alloc` of `fn`, where a call destroys the locations `clobbers` marks,
and give the allocated function when the check passes. -/
def checkAlloc (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) : Except String (Fn M) := do
  if !(liveAt alloc.live 0).all fn.params.contains then
    throw s!"{fn.name} reads a slot before writing it"
  if !decide (fn.params.map alloc.loc).Nodup then
    throw s!"two parameters of {fn.name} share a location"
  checkCode (alloc.checkCtx clobbers fn) 0 fn.code alloc.code
  return alloc.apply fn

/-! ## What the checker establishes -/

/-- What the checker establishes of `instr` at `pc` and its entry. This is proof-only evidence. -/
structure CheckedAt (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) :
    Prop where
  /-- the slots the instruction reads are live before it -/
  uses : (∀ x ∈ usesOf instr, x ∈ liveAt ctx.live pc) ∨
    (entry = none ∧ ∀ d ∈ defsOf instr, d ∉ ctx.liveAfter pc instr)
  /-- a slot live after the instruction is written by it or live before it -/
  closed : ∀ x ∈ ctx.liveAfter pc instr, x ∈ defsOf instr ∨ x ∈ liveAt ctx.live pc
  /-- a kept instruction is renamed and keeps the live slots; a dropped one may be dropped -/
  entryOk : match entry with
    | some instr' => instr' = renameInstr ctx.loc instr ∧
        keptOk ctx.loc ctx.clobbers instr (ctx.liveAfter pc instr) = true
    | none => droppable ctx.loc instr (ctx.liveAfter pc instr) = true

omit [Inhabited M] in
/-- The facts of `CheckedAt` follow from the success of `checkAt`. -/
theorem checkAt_ok {ctx : CheckCtx M} {pc : Nat} {instr : Instr Nat} {entry : Option (Instr M)}
    (ok : checkAt ctx pc instr entry = .ok ()) : CheckedAt ctx pc instr entry := by
  simp only [checkAt] at ok
  split at ok; · cases ok
  rename_i notUses; split at ok; · cases ok
  rename_i notClosed
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at notUses
  simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at notClosed
  refine ⟨?_, notClosed, ?_⟩
  · cases huses : (usesOf instr).all (liveAt ctx.live pc).contains with
    | true => exact .inl fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp huses x hx)
    | false =>
      cases hnone : entry.isNone && (defsOf instr).all (!(ctx.liveAfter pc instr).contains ·) with
      | false => exact False.elim (notUses ⟨huses, hnone⟩)
      | true =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
          Bool.not_eq_true'] at hnone
        exact .inr ⟨hnone.1, fun d hd hm =>
          Bool.false_ne_true ((hnone.2 d hd).symm.trans (List.contains_iff_mem.mpr hm))⟩
  · cases entry with
    | none =>
      simp only [checkEntry] at ok
      split at ok <;> first | (cases ok; done) | (rename_i h; exact h)
    | some _ =>
      simp only [checkEntry] at ok
      split at ok <;> (try split at ok) <;>
        first | (cases ok; done) | (rename_i h1 h2; exact ⟨h1, h2⟩)

omit [Inhabited M] in
/-- A passing `checkCode` gives one entry per instruction and `CheckedAt` at every index. -/
theorem checkCode_ok {ctx : CheckCtx M} {pc : Nat} {instrs : List (Instr Nat)}
    {entries : List (Option (Instr M))} (ok : checkCode ctx pc instrs entries = .ok ()) :
    entries.length = instrs.length ∧
      ∀ i instr, instrs[i]? = some instr → ∃ entry, entries[i]? = some entry ∧
        CheckedAt ctx (pc + i) instr entry := by
  induction instrs generalizing pc entries with
  | nil => cases entries with
    | nil => exact ⟨rfl, fun _ _ h => by cases h⟩
    | cons => simp [checkCode] at ok
  | cons instr rest ih =>
    cases entries with
    | nil => simp [checkCode] at ok
    | cons entry entries =>
      simp only [checkCode, bind, Except.bind] at ok
      split at ok; · simp at ok
      obtain ⟨len, later⟩ := ih ok
      refine ⟨by simpa using len, fun i instr' hi => ?_⟩
      cases i with
      | zero => cases hi; exact ⟨entry, rfl, checkAt_ok ‹_›⟩
      | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using later i instr' hi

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
    CheckedAt (alloc.checkCtx clobbers fn) pc instr entry

/-- A passing `checkAlloc` gives `AllocChecked`, and its function is the allocation applied. -/
theorem checkAlloc_ok {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M} {fn' : Fn M}
    (ok : checkAlloc clobbers fn alloc = .ok fn') :
    AllocChecked clobbers fn alloc ∧ fn' = alloc.apply fn := by
  simp only [checkAlloc, bind, Except.bind, pure, Except.pure] at ok
  split at ok; · cases ok
  rename_i entryLive; split at ok; · cases ok
  rename_i distinct; split at ok; · cases ok
  rename_i hcode; obtain ⟨len, at_⟩ := checkCode_ok hcode; cases ok
  exact ⟨⟨by simpa [Bool.not_eq_true'] using entryLive,
    by simpa [Bool.not_eq_true'] using distinct, len,
    fun pc instr h => by simpa using at_ pc instr h⟩, rfl⟩

/-! ## Positions in the new code -/

/-- The index in `entries.filterMap id` of the entry at `pc`: the kept entries before it. -/
def keptBefore {α : Type} (entries : List (Option α)) (pc : Nat) : Nat :=
  ((entries.take pc).filterMap id).length

theorem keptBefore_get {α : Type} {entries : List (Option α)} {pc : Nat} {a : α}
    (h : entries[pc]? = some (some a)) : (entries.filterMap id)[keptBefore entries pc]? = some a := by
  induction entries generalizing pc with
  | nil => simp at h
  | cons e _ ih =>
    cases pc with
    | zero => cases h; simp [keptBefore]
    | succ _ => cases e <;> simpa [keptBefore] using ih h

theorem keptBefore_succ {α : Type} {entries : List (Option α)} {pc : Nat} {e : Option α}
    (h : entries[pc]? = some e) :
    keptBefore entries (pc + 1) = keptBefore entries pc + (if e.isSome then 1 else 0) := by
  simp only [keptBefore, List.take_add_one, h, Option.toList_some, List.filterMap_append,
    List.length_append]
  cases e <;> simp

@[simp] theorem keptBefore_zero {α : Type} (entries : List (Option α)) :
    keptBefore entries 0 = 0 := by
  simp [keptBefore]

/-- A label of the new code is at the old label's kept entry, when entries keep the old labels. -/
theorem findLabel_filterMap {L M : Type} {code : List (Instr L)} {entries : List (Option (Instr M))}
    (labels : entries.map (·.bind labelOf) = code.map labelOf) (l : Nat) :
    findLabel (entries.filterMap id) l = (findLabel code l).map (keptBefore entries) := by
  induction code generalizing entries with
  | nil => cases entries <;> first | rfl | simp at labels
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
        rfl
      | some j =>
        simp only [Option.bind_some] at head
        rw [List.filterMap_cons_some (f := id) (b := j) rfl, findLabel_cons, findLabel_cons, head,
          ih tail]
        split <;> simp [Option.map_map] <;> rfl

/-! ## The simulation -/

variable {width : Nat}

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

/-- Configurations of the old and new function correspond: matching states, or one outcome. -/
def ConfigMatches (alloc : Allocation M) : Config Nat width → Config M width → Prop
  | .running state, .running state' => Matches alloc state state'
  | .returned out, .returned out' => out' = out
  | _, _ => False

omit [DecidableEq M] [Inhabited M] in
/-- An operand whose slots have their words at their locations evaluates alike after renaming. -/
theorem eval_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {op : Operand Nat} (agree : ∀ x ∈ operandLocs op, vals' (loc x) = vals x) :
    Operand.eval vals' (renameOperand loc op) = Operand.eval vals op := by
  cases op <;> simp_all [operandLocs, renameOperand, Operand.eval]

omit [DecidableEq M] [Inhabited M] in
/-- Operands whose slots have their words at their locations evaluate alike after renaming. -/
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

omit [DecidableEq M] [Inhabited M] in
/-- After a definition of `d` that the allocation drops, the live slots keep their words. -/
theorem vals_drop {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {inn out : List Nat} {d : Nat} {value : Word width}
    (agree : ∀ x ∈ inn, vals' (loc x) = vals x) (closed : ∀ x ∈ out, x ∈ [d] ∨ x ∈ inn)
    (dead : d ∉ out) : ∀ x ∈ out, vals' (loc x) = setVal vals d value x := by
  intro x hx
  rcases closed x hx with h | h <;> grind [setVal]

omit [Inhabited M] in
/-- After a definition of `d` that the allocation keeps, every live slot's location holds the slot's
word, when no other live slot shares `d`'s location or the one that does holds the defined word. -/
theorem vals_def {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {inn out : List Nat} {d : Nat} {value : Word width}
    (agree : ∀ x ∈ inn, vals' (loc x) = vals x) (closed : ∀ x ∈ out, x ∈ [d] ∨ x ∈ inn)
    (keep : ∀ x ∈ out, x ≠ d → loc x ≠ loc d ∨ value = vals x) :
    ∀ x ∈ out, setVal vals' (loc d) value (loc x) = setVal vals d value x := by
  intro x hx
  rcases closed x hx with h | h <;> grind [setVal]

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
  | nil => cases values <;> first | rfl | cases h
  | cons _ dsts ih =>
    cases values <;> first | (cases h; done) | (simp only [setVals] at h; simp [ih h])

/-- The kept entries keep exactly the old code's labels, since a dropped entry is a definition. -/
theorem AllocChecked.labels {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M}
    (checked : AllocChecked clobbers fn alloc) :
    alloc.code.map (·.bind labelOf) = fn.code.map labelOf := by
  refine List.ext_getElem? fun n => ?_
  simp only [List.getElem?_map]
  cases h : fn.code[n]? with
  | none =>
    have := checked.length
    simp_all
  | some instr =>
    obtain ⟨entry, he, chk⟩ := checked.at_ n instr h
    have entryOk := chk.entryOk
    rw [he]
    cases entry with
    | some j => simp [entryOk.1]
    | none => cases instr <;> simp only [droppable, Bool.false_eq_true] at entryOk ⊢ <;> rfl

/-- An allocation the checker accepted, with the settings the old and the new function run under.
This is a mix: `clobbers`, `fn`, `alloc`, `src` and `dst` are data, and `checked` and `agree` are
proof-only evidence. The lemmas of the simulation take it whole. -/
structure CheckedSim (M : Type) [DecidableEq M] [Inhabited M] (width : Nat) where
  /-- the locations a call destroys -/
  clobbers : M → Bool
  /-- the old function, over slots -/
  fn : Fn Nat
  /-- the allocation the checker accepted -/
  alloc : Allocation M
  /-- the setting the old function runs under -/
  src : Setting Nat width
  /-- the setting the new function runs under -/
  dst : Setting M width
  /-- what the checker established about `alloc` -/
  checked : AllocChecked clobbers fn alloc
  /-- the two settings agree -/
  agree : SettingsAgree clobbers src dst

/-- The states `state'` and `tstate'` after a step of the old and of the new function are both at
the next instruction, the new one has the old one's memory, events, cost and calls, and every slot
live at the next instruction has its word at its location. This is proof-only evidence. -/
structure StepsToNext (alloc : Allocation M) (state state' : State Nat width)
    (tstate tstate' : State M width) : Prop where
  /-- the old function is at its next instruction -/
  oldPc : state'.pc = state.pc + 1
  /-- the new function is at its next instruction -/
  newPc : tstate'.pc = tstate.pc + 1
  /-- the same memory -/
  mem : tstate'.mem = state'.mem
  /-- the same events -/
  world : tstate'.world = state'.world
  /-- the same cost -/
  cost : tstate'.cost = state'.cost
  /-- the same number of calls -/
  calls : tstate'.calls = state'.calls
  /-- every slot live at the next instruction has its word at its location -/
  vals : ∀ x ∈ liveAt alloc.live (state.pc + 1), tstate'.vals (alloc.loc x) = state'.vals x

omit [DecidableEq M] in
/-- When both functions step to their next instructions past a kept entry, the new states match. -/
theorem matches_next {alloc : Allocation M} {state state' : State Nat width}
    {tstate tstate' : State M width} {j : Instr M} (m : Matches alloc state tstate)
    (he : alloc.code[state.pc]? = some (some j))
    (next : StepsToNext alloc state state' tstate tstate') : Matches alloc state' tstate' where
  pc := by rw [next.newPc, next.oldPc, m.pc, keptBefore_succ he]; simp
  mem := next.mem
  world := next.world
  cost := next.cost
  calls := next.calls
  vals := by rw [next.oldPc]; exact next.vals

omit [Inhabited M] in
/-- A kept instruction that defines one slot `d` leaves every other slot live after it at a
location other than `d`'s, unless the instruction is a move from that slot. -/
theorem keptOk_def {loc : Nat → M} {clobbers : M → Bool} {instr : Instr Nat} {out : List Nat}
    {d y : Nat} (keep : keptOk loc clobbers instr out = true) (defs : defsOf instr = [d])
    (hy : y ∈ out) (hyd : y ≠ d) : loc y ≠ loc d ∨ instr = .mov d (.loc y) := by
  cases instr
  case mov =>
    cases defs
    have h := List.all_eq_true.mp keep y hy
    simp only [Bool.or_eq_true, beq_iff_eq, hyd, false_or, bne_iff_ne] at h
    exact h.elim (fun e => .inr (e ▸ rfl)) .inl
  case bin | frameAddr | load | loadIdx | syscall =>
    cases defs; exact .inl (by simpa [hyd] using List.all_eq_true.mp keep y hy)
  case call =>
    cases defs
    simp only [keptOk, Bool.and_eq_true, List.all_eq_true] at keep
    have h := keep.2 y hy; rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact False.elim (hyd (List.mem_singleton.mp (List.contains_iff_mem.mp h)))
    · exact .inl fun he => by rw [Bool.and_eq_true] at h; rw [he] at h; simp at h
  case store | storeIdx | label | jmp | jnz | jcmp | ret | tick => cases defs

/-- A step of the old function over a dropped instruction is no step of the new function. -/
theorem alloc_step_drop (sim : CheckedSim M width) {instr : Instr Nat} {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (hi : sim.fn.code[state.pc]? = some instr) (he : sim.alloc.code[state.pc]? = some none)
    (h : step sim.src sim.fn.code state = some config) :
    ConfigMatches sim.alloc config (.running tstate) := by
  obtain ⟨clobbers, fn, alloc, src, dst, checked, _⟩ := sim
  dsimp only at m hi he h ⊢
  obtain ⟨entry, he', chk⟩ := checked.at_ state.pc instr hi
  obtain rfl : entry = none := by simpa [he] using he'.symm
  have drop := chk.entryOk
  have next : ∀ x ∈ liveAt alloc.live (state.pc + 1),
      x ∈ liveAfter fn.code alloc.live state.pc instr :=
    liveAt_succ_sub (by cases instr <;> simp [droppable, successors] at drop ⊢)
  -- the new state stays where it is, which is the position of the next old instruction
  have stay : ∀ vals : Nat → Word width,
      (∀ x ∈ liveAfter fn.code alloc.live state.pc instr, tstate.vals (alloc.loc x) = vals x) →
      ConfigMatches alloc (state.next vals) (.running tstate) := fun vals agree =>
    { pc := by rw [m.pc, keptBefore_succ he]; simp
      mem := m.mem, world := m.world, cost := m.cost, calls := m.calls,
      vals := fun x hx => agree x (next x hx) }
  -- a definition of a slot dead after it
  have dead : ∀ d value, defsOf instr = [d] → d ∉ liveAfter fn.code alloc.live state.pc instr →
      ConfigMatches alloc (state.next (setVal state.vals d value)) (.running tstate) :=
    fun d value defs notLive => stay _ (vals_drop m.vals (by simpa [defs] using chk.closed) notLive)
  cases instr
  case mov d source =>
    rw [step_mov src hi] at h
    cases h
    cases source with
    | loc y =>
      simp only [droppable, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at drop
      rcases drop with same | notLive
      · -- `d` and `y` share a location, which holds `y`'s word
        refine stay _ fun x hout => ?_
        by_cases hxd : x = d
        · subst hxd
          have used := chk.uses.resolve_right fun ⟨_, dead⟩ => dead x (by simp [defsOf]) hout
          rw [same, m.vals y (used y (by simp [usesOf, operandLocs]))]
          simp [setVal, Operand.eval]
        · simp [setVal, hxd, m.vals x (by simpa [defsOf, hxd] using chk.closed x hout)]
      · exact dead d _ rfl (by simpa using notLive)
    | imm _ => exact dead d _ rfl (by simpa [droppable] using drop)
  case bin d _ _ _ =>
    rw [step_bin src hi] at h; cases h; exact dead d _ rfl (by simpa [droppable] using drop)
  case frameAddr d _ =>
    rw [step_frameAddr src hi] at h; cases h; exact dead d _ rfl (by simpa [droppable] using drop)
  case load d _ _ _ =>
    rw [step_load src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; exact dead d _ rfl (by simpa [droppable] using drop)
  case loadIdx d _ _ _ _ _ =>
    rw [step_loadIdx src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; exact dead d _ rfl (by simpa [droppable] using drop)
  case store | storeIdx | call | syscall | label | jmp | jnz | jcmp | ret | tick =>
    simp [droppable] at drop

/-- A step of the old function over a kept instruction is one step of the new function. -/
theorem alloc_step_kept (sim : CheckedSim M width) {instr : Instr Nat} {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (hi : sim.fn.code[state.pc]? = some instr)
    (he : sim.alloc.code[state.pc]? = some (some (renameInstr sim.alloc.loc instr)))
    (h : step sim.src sim.fn.code state = some config) :
    ∃ config', step sim.dst (sim.alloc.code.filterMap id) tstate = some config' ∧
      ConfigMatches sim.alloc config config' := by
  have labels := sim.checked.labels
  obtain ⟨clobbers, fn, alloc, src, dst, checked, agree⟩ := sim
  dsimp only at m hi he h labels ⊢
  obtain ⟨entry, he', chk⟩ := checked.at_ state.pc instr hi
  obtain rfl : entry = some (renameInstr alloc.loc instr) := by simpa [he] using he'.symm
  have keep := chk.entryOk.2
  have hat : (alloc.code.filterMap id)[tstate.pc]? = some (renameInstr alloc.loc instr) := by
    rw [m.pc]; exact keptBefore_get he
  -- the slots the instruction reads have their words at their locations
  have uses : ∀ x ∈ usesOf instr, tstate.vals (alloc.loc x) = state.vals x :=
    fun x hx => m.vals x (chk.uses.resolve_right (fun ⟨e, _⟩ => by cases e) x hx)
  -- an instruction that writes nothing keeps every slot live after it
  have keepAll : defsOf instr = [] →
      ∀ x ∈ liveAfter fn.code alloc.live state.pc instr, tstate.vals (alloc.loc x) = state.vals x :=
    fun nodefs x hx => m.vals x (by simpa [nodefs] using chk.closed x hx)
  have next : (state.pc + 1) ∈ successors fn.code state.pc instr →
      ∀ x ∈ liveAt alloc.live (state.pc + 1), x ∈ liveAfter fn.code alloc.live state.pc instr :=
    fun hq => liveAt_succ_sub hq
  -- a step to the next instruction after which every live slot has its word at its location
  have toNext : ∀ {state' : State Nat width} {tstate' : State M width},
      StepsToNext alloc state state' tstate tstate' →
      ∃ config', some (Config.running tstate') = some config' ∧
        ConfigMatches alloc (.running state') config' :=
    fun next => ⟨_, rfl, matches_next m he next⟩
  -- a kept definition of the one slot `d`, whose word is `value` on both sides
  have define : ∀ d value, defsOf instr = [d] → (state.pc + 1) ∈ successors fn.code state.pc instr →
      (∀ y, instr = .mov d (.loc y) → value = state.vals y) →
      ∃ config', some (tstate.next (setVal tstate.vals (alloc.loc d) value)) = some config' ∧
        ConfigMatches alloc (state.next (setVal state.vals d value)) config' :=
    fun d value defs hsucc movValue => toNext ⟨rfl, rfl, m.mem, m.world, m.cost, m.calls,
      fun x hx => vals_def m.vals (by simpa [defs] using chk.closed)
        (fun y hy hyd => (keptOk_def keep defs hy hyd).imp_right (movValue y))
        x (next hsucc x hx)⟩
  -- a jump of the old function to `l` is a jump of the new function to the same label
  have jump : defsOf instr = [] → ∀ l q, findLabel fn.code l = some q →
      q ∈ successors fn.code state.pc instr →
      ∃ config', tstate.jump (alloc.code.filterMap id) l = some config' ∧
        ConfigMatches alloc (.running { state with pc := q }) config' :=
    fun nodefs l q hq hsucc => ⟨.running { tstate with pc := keptBefore alloc.code q },
      by simp [State.jump, findLabel_filterMap labels, hq],
      { pc := rfl, mem := m.mem, world := m.world, cost := m.cost, calls := m.calls,
        vals := fun x hx => keepAll nodefs x (liveAt_succ_sub hsucc x hx) }⟩
  -- a step to the next instruction that keeps the valuation
  have stay : defsOf instr = [] → (state.pc + 1) ∈ successors fn.code state.pc instr →
      ConfigMatches alloc (state.next state.vals) (tstate.next tstate.vals) :=
    fun nodefs hsucc => matches_next m he ⟨rfl, rfl, m.mem, m.world, m.cost, m.calls,
      fun x hx => keepAll nodefs x (next hsucc x hx)⟩
  have nextLive := fun (hsucc : successors fn.code state.pc instr = [state.pc + 1])
    (nodefs : defsOf instr = []) x hx => keepAll nodefs x (next (by simp [hsucc]) x hx)
  cases instr with
  | mov d source =>
    rw [step_mov src hi] at h; cases h
    rw [step_mov dst hat, eval_rename fun y hy => uses y (by simpa [usesOf] using hy)]
    exact define d _ rfl (by simp [successors]) fun y h => by cases h; rfl
  | bin d op lhs rhs =>
    rw [step_bin src hi] at h; cases h
    rw [step_bin dst hat, eval_rename fun y hy => uses y (by simp [usesOf, hy]),
      eval_rename fun y hy => uses y (by simp [usesOf, hy])]
    exact define d _ rfl (by simp [successors]) fun _ h => by cases h
  | frameAddr d offset =>
    rw [step_frameAddr src hi] at h; cases h
    rw [step_frameAddr dst hat, agree.dataAddr]
    exact define d _ rfl (by simp [successors]) fun _ h => by cases h
  | load d w addr offset =>
    rw [step_load src hi, Option.map_eq_some_iff] at h
    obtain ⟨value, hload, rfl⟩ := h
    rw [step_load dst hat, eval_rename fun y hy => uses y (by simpa [usesOf] using hy),
      m.mem, hload]
    exact define d _ rfl (by simp [successors]) fun _ h => by cases h
  | store w addr offset source =>
    rw [step_store src hi, Option.map_eq_some_iff] at h
    obtain ⟨mem', hstore, rfl⟩ := h
    rw [step_store dst hat, eval_rename fun y hy => uses y (by simp [usesOf, hy]),
      eval_rename fun y hy => uses y (by simp [usesOf, hy]), m.mem, hstore]
    exact toNext ⟨rfl, rfl, rfl, m.world, m.cost, m.calls,
      fun x hx => keepAll rfl x (next (by simp [successors]) x hx)⟩
  | loadIdx d w base index scale offset =>
    rw [step_loadIdx src hi, Option.map_eq_some_iff] at h
    obtain ⟨value, hload, rfl⟩ := h
    rw [step_loadIdx dst hat, eval_rename fun y hy => uses y (by simp [usesOf, hy]),
      eval_rename fun y hy => uses y (by simp [usesOf, hy]), m.mem, hload]
    exact define d _ rfl (by simp [successors]) fun _ h => by cases h
  | storeIdx w base index scale offset source =>
    rw [step_storeIdx src hi, Option.map_eq_some_iff] at h
    obtain ⟨mem', hstore, rfl⟩ := h
    rw [step_storeIdx dst hat, eval_rename fun y hy => uses y (by simp [usesOf, hy]),
      eval_rename fun y hy => uses y (by simp [usesOf, hy]),
      eval_rename fun y hy => uses y (by simp [usesOf, hy]), m.mem, hstore]
    exact toNext ⟨rfl, rfl, rfl, m.world, m.cost, m.calls,
      fun x hx => keepAll rfl x (next (by simp [successors]) x hx)⟩
  | call sym args dsts =>
    rw [step_call src hi, Option.bind_eq_some_iff] at h
    obtain ⟨outcome, hcall, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨vals', hset, rfl⟩ := h
    have kept : (fun l => if src.clobbered l = true then src.junk (state.calls + 1) l
        else state.vals l) = state.vals := funext fun l => by simp [agree.srcKeeps]
    rw [kept] at hset
    simp only [keptOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true] at keep
    obtain ⟨distinct, across⟩ := keep
    obtain ⟨tvals', htset⟩ := setVals_isSome
      (fun l => if dst.clobbered l = true then dst.junk (tstate.calls + 1) l else tstate.vals l)
      (dsts.map alloc.loc) outcome.results (by simpa using setVals_length hset)
    rw [step_call dst hat, evalList_rename fun y hy => uses y (by simpa [usesOf] using hy),
      agree.calls, m.world, m.mem, hcall]
    simp only [Option.bind_some, htset, Option.map_some]
    refine toNext ⟨rfl, rfl, rfl, rfl, m.cost, (by simp [m.calls]), fun x hx => ?_⟩
    have hout := next (by simp [successors]) x hx
    show tvals' (alloc.loc x) = vals' x
    by_cases hd : x ∈ dsts
    · exact setVals_map alloc.loc hset htset distinct hd
    · obtain ⟨notImage, keptLoc⟩ := (across x hout).resolve_left hd
      have notClobbered : dst.clobbered (alloc.loc x) = false := by
        cases hc : dst.clobbered (alloc.loc x)
        · rfl
        · simp [agree.dstClobbers _ hc] at keptLoc
      rw [setVals_other htset (by simpa using notImage), setVals_other hset hd]
      simp only [notClobbered, Bool.false_eq_true, ↓reduceIte]
      exact m.vals x (by simpa [defsOf, hd] using chk.closed x hout)
  | syscall args d =>
    rw [step_syscall src hi, Option.bind_eq_some_iff] at h
    obtain ⟨outcome, hperf, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨vals', hset, rfl⟩ := h
    obtain ⟨value, hres, rfl⟩ := setVals_single hset
    rw [step_syscall dst hat, evalList_rename fun y hy => uses y (by simpa [usesOf] using hy),
      agree.syscalls, agree.oracle, m.world, m.mem, hperf]
    simp only [Option.bind_some, hres, setVals, Option.map_some]
    refine toNext ⟨rfl, rfl, rfl, rfl, m.cost, (by simp [m.calls]), fun x hx => ?_⟩
    exact vals_def m.vals (by simpa [defsOf] using chk.closed)
      (fun y hy hyd => .inl ((keptOk_def keep rfl hy hyd).resolve_right (by simp)))
      x (next (by simp [successors]) x hx)
  | label l =>
    rw [step_label src hi] at h
    cases h
    exact ⟨_, step_label dst hat, stay rfl (by simp [successors])⟩
  | tick n =>
    rw [step_tick src hi] at h; cases h; rw [step_tick dst hat]
    exact toNext ⟨rfl, rfl, m.mem, m.world, (by simp [m.cost]), m.calls, nextLive rfl rfl⟩
  | jmp l =>
    rw [step_jmp src hi] at h; simp only [State.jump, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h; rw [step_jmp dst hat]
    exact jump rfl l q hq (by simp [successors, hq])
  | jnz cond l =>
    rw [step_jnz src hi] at h
    rw [step_jnz dst hat, eval_rename fun y hy => uses y (by simpa [usesOf] using hy)]
    split at h
    · simp only [State.jump, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      simp only [ne_eq, ‹¬_›, not_false_eq_true, ↓reduceIte]
      exact jump rfl l q hq (by simp [successors, hq])
    · cases h
      simp only [‹¬¬_›, ↓reduceIte, Option.some.injEq, exists_eq_left']
      exact stay rfl (by simp [successors])
  | jcmp cmp lhs rhs l =>
    rw [step_jcmp src hi] at h
    rw [step_jcmp dst hat, eval_rename fun y hy => uses y (by simp [usesOf, hy]),
      eval_rename fun y hy => uses y (by simp [usesOf, hy])]
    split at h
    · simp only [State.jump, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      simp only [‹_ = true›, ↓reduceIte]
      exact jump rfl l q hq (by simp [successors, hq])
    · cases h
      simp only [‹¬_ = true›, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, exists_eq_left']
      exact stay rfl (by simp [successors])
  | ret vals =>
    rw [step_ret src hi] at h
    cases h
    rw [step_ret dst hat, evalList_rename fun y hy => uses y (by simpa [usesOf] using hy)]
    exact ⟨_, rfl, by simp [ConfigMatches, m.mem, m.world, m.cost]⟩

/-- Every run of the old function from a state corresponds to a run of the new function from a
matching state, which reaches a matching configuration. Each step of the old function is no step
or one step of the new one, by `alloc_step_drop` and `alloc_step_kept`. -/
theorem runSteps_sim (sim : CheckedSim M width) {state : State Nat width} {tstate : State M width}
    {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (ran : ∃ steps, runSteps sim.src sim.fn.code steps (.running state) = some config) :
    ∃ steps' config', runSteps sim.dst (sim.alloc.code.filterMap id) steps' (.running tstate) =
      some config' ∧ ConfigMatches sim.alloc config config' := by
  obtain ⟨steps, h⟩ := ran
  induction steps generalizing state tstate with
  | zero => simp only [runSteps, Option.some.injEq] at h; exact ⟨0, _, rfl, h ▸ m⟩
  | succ steps ih =>
    simp only [runSteps] at h
    cases hs : step sim.src sim.fn.code state with | none => simp [hs] at h | some config₁ =>
      rw [hs] at h
      obtain ⟨k, config₁', hrun, hm⟩ : ∃ k config₁', runSteps sim.dst (sim.alloc.code.filterMap id)
          k (.running tstate) = some config₁' ∧ ConfigMatches sim.alloc config₁ config₁' := by
        cases hi : sim.fn.code[state.pc]? with
        | none => simp [step_none sim.src hi] at hs
        | some instr =>
          obtain ⟨entry, he, chk⟩ := sim.checked.at_ state.pc instr hi
          cases entry with
          | none => exact ⟨0, _, rfl, alloc_step_drop sim m hi he hs⟩
          | some _ =>
            obtain ⟨rfl, -⟩ := chk.entryOk
            obtain ⟨config', hstep, hm⟩ := alloc_step_kept sim m hi he hs
            exact ⟨1, config', by rw [runSteps_one]; exact hstep, hm⟩
      cases config₁ with
      | returned _ =>
        simp only [runSteps_returned, Option.some.injEq] at h; exact ⟨k, _, hrun, h ▸ hm⟩
      | running _ =>
        cases config₁' with | returned _ => simp [ConfigMatches] at hm | running _ =>
          obtain ⟨k', config', hrun', hm'⟩ := ih hm h
          exact ⟨k + k', config', by rw [runSteps_add, hrun]; exact hrun', hm'⟩

/-- The entries of the old and the new function match: the parameters' locations hold the
arguments, and every slot live at the entry is a parameter. -/
theorem entry_matches (sim : CheckedSim M width) (call : CallInputs width) {state : State Nat width}
    (h : sim.fn.entry sim.src call.args call.mem call.world = some state) :
    ∃ tstate, (sim.alloc.apply sim.fn).entry sim.dst call.args call.mem call.world = some tstate ∧
      Matches sim.alloc state tstate := by
  obtain ⟨clobbers, fn, alloc, src, dst, checked, agree⟩ := sim
  obtain ⟨args, mem, world⟩ := call
  dsimp only at h ⊢
  simp only [Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨entryMem, entered, vals, hset, rfl⟩ := h
  obtain ⟨tvals, htset⟩ := setVals_isSome (dst.junk 0) (fn.params.map alloc.loc) args
    (by simpa using setVals_length hset)
  exact ⟨{ pc := 0, vals := tvals, mem := entryMem, world, cost := 0, calls := 0 },
    by simp [Fn.entry, Allocation.apply, htset, agree.dataAddr, entered],
    ⟨by simp, rfl, rfl, rfl, rfl, fun x hx =>
      setVals_map alloc.loc hset htset checked.paramsDistinct (checked.entryLive x hx)⟩⟩

/-- Two settings that agree for an allocation whose calls destroy the locations `clobbers` marks.
This is a mix: `src` and `dst` are data, and `agree` is proof-only evidence. -/
structure AgreeingSettings (clobbers : M → Bool) (width : Nat) where
  /-- the setting the old function runs under -/
  src : Setting Nat width
  /-- the setting the new function runs under -/
  dst : Setting M width
  /-- the two settings agree -/
  agree : SettingsAgree clobbers src dst

/-- An allocation that `checkAlloc` accepted, and the function it gave. This is a mix: `clobbers`,
`fn`, `alloc` and `result` are data, and `ok` is the checker's success. -/
structure AllocAccepted (M : Type) [DecidableEq M] [Inhabited M] where
  /-- the locations a call destroys -/
  clobbers : M → Bool
  /-- the old function, over slots -/
  fn : Fn Nat
  /-- the proposed allocation -/
  alloc : Allocation M
  /-- the function the checker gave -/
  result : Fn M
  /-- the checker accepted the allocation and gave `result` -/
  ok : checkAlloc clobbers fn alloc = .ok result

/-- When `checkAlloc` accepts an allocation of `fn` and gives `fn'`, every run of `fn` for any
number of steps corresponds to a run of `fn'` on the same call that reaches a matching
configuration, for every pair of settings that agree as `SettingsAgree` says. -/
theorem AllocCheck.run_sim (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width) :
    ∀ config : Config Nat width,
      (∃ steps, accepted.fn.run settings.src call.args call.mem call.world steps = some config) →
      ∃ steps' config', accepted.result.run settings.dst call.args call.mem call.world steps' =
        some config' ∧ ConfigMatches accepted.alloc config config' := by
  intro config ⟨steps, h⟩
  obtain ⟨checked, hres⟩ := checkAlloc_ok accepted.ok
  let sim : CheckedSim M width := ⟨accepted.clobbers, accepted.fn, accepted.alloc, settings.src,
    settings.dst, checked, settings.agree⟩
  simp only [Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨state, hentry, inner, hrun, rfl⟩ := h
  obtain ⟨tstate, htentry, m⟩ := entry_matches sim call hentry
  obtain ⟨steps', config', hrun', hm⟩ := runSteps_sim sim m ⟨steps, hrun⟩
  simp only [sim] at htentry hrun' hm
  refine ⟨steps', config'.leave settings.src.dataAddr accepted.fn.dataBytes, ?_, ?_⟩
  · rw [hres]
    simp only [Fn.run, htentry, Option.bind_some, settings.agree.dataAddr]
    exact (congrArg (Option.map _) hrun').trans rfl
  · cases inner <;> cases config' <;> simp_all [ConfigMatches, Config.leave]

/-- When `checkAlloc` accepts an allocation of `fn` and gives `fn'`, whatever `fn` returns under
`src`, `fn'` returns under `dst`, for settings that agree, by `AllocCheck.run_sim`. -/
theorem AllocCheck.sound (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width) :
    ∀ out : Returned width, accepted.fn.Runs settings.src call.args call.mem call.world out →
      accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out ⟨⟨steps, hrun⟩, hlen⟩
  obtain ⟨steps', config', hrun', hm⟩ := AllocCheck.run_sim accepted settings call _ ⟨steps, hrun⟩
  cases config' with
  | running _ => simp [ConfigMatches] at hm
  | returned out' =>
    simp only [ConfigMatches] at hm
    subst hm
    exact ⟨⟨steps', hrun'⟩, by simpa [(checkAlloc_ok accepted.ok).2, Allocation.apply] using hlen⟩

end Millipede.Backend
