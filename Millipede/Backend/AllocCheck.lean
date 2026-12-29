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

namespace Millipede.Backend

open Millipede.Lin
variable {M : Type} [DecidableEq M]

/-! ## Renaming -/

/-- An operand with its slot replaced by the slot's location. -/
@[expose]
public def renameOperand (loc : Nat → M) : Operand Nat → Operand M
  | .loc x => .loc (loc x)
  | .imm value => .imm value

/-- An instruction with every slot replaced by the slot's location. -/
@[expose]
public def renameInstr (loc : Nat → M) : Instr Nat → Instr M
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
@[simp]
private theorem labelOf_renameInstr (loc : Nat → M) (instr : Instr Nat) :
    labelOf (renameInstr loc instr) = labelOf instr := by cases instr <;> rfl

/-! ## Allocations -/

/-- What the allocator proposes for one function. This is data the checker validates, untrusted. -/
public structure Allocation (M : Type) where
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
@[expose]
public def Allocation.loc (alloc : Allocation M) (slot : Nat) : M :=
  alloc.locs.getD slot default

/-- The function the allocation makes of `fn`. -/
@[expose]
public def Allocation.apply (alloc : Allocation M) (fn : Fn Nat) : Fn M where
  name := fn.name
  params := fn.params.map alloc.loc
  results := fn.results
  dataBytes := fn.dataBytes
  stackSlots := alloc.stackSlots
  code := alloc.code.filterMap id
  hiddenResult := fn.hiddenResult
  hiddenCalls := fn.hiddenCalls

/-- The slots live before the instruction at `pc`. -/
@[expose]
public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

/-- The slots live after the instruction `instr` at `pc`: those live before its successors. -/
@[expose]
public def liveAfter (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat)
    (instr : Instr Nat) : List Nat :=
  (successors code pc instr).flatMap (liveAt live)

/-! ## The checker -/

/-- Whether the locations of the slots `instr` writes are free of the other slots live after it,
`out`, and whether every slot live across a call is at a location the call keeps. A move may
share the location of its source. -/
@[expose]
public def keptOk (loc : Nat → M) (clobbers : M → Bool) (instr : Instr Nat) (out : List Nat) :
    Bool :=
  match instr with
  | .mov dst src => out.all fun x => x == dst || src == .loc x || loc x != loc dst
  | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ | .syscall _ dst =>
    out.all fun x => x == dst || loc x != loc dst
  | .call _ _ dsts _ =>
    decide (dsts.map loc).Nodup &&
      out.all fun x => dsts.contains x || (!(dsts.map loc).contains (loc x) && !clobbers (loc x))
  | .store .. | .storeIdx .. | .label _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => true

/-- Whether the allocation may drop `instr`: a definition dead in `out`, or a move in place. -/
@[expose]
public def droppable (loc : Nat → M) (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst (.loc src) => loc dst == loc src || !out.contains dst
  | .mov dst (.imm _) | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ |
    .loadIdx dst _ _ _ _ _ => !out.contains dst
  | .store .. | .storeIdx .. | .call .. | .syscall .. | .label _ | .jmp _ | .jnz .. | .jcmp .. |
    .ret _ | .tick _ => false

/-- What the checker holds fixed while it checks the entries of one function. This is data, built
by `checkAlloc` from the function and the proposal. -/
public structure CheckCtx (M : Type) where
  /-- the location of each slot -/
  loc : Nat → M
  /-- the locations a call destroys -/
  clobbers : M → Bool
  /-- the old code, over slots -/
  code : List (Instr Nat)
  /-- the slots live before each old instruction -/
  live : List (List Nat)

/-- The slots live after the instruction `instr` at `pc` of the checked code. -/
public abbrev CheckCtx.liveAfter (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) : List Nat :=
  Backend.liveAfter ctx.code ctx.live pc instr

/-- Check the allocation's entry for `instr` at `pc`, given the slots live after it, `out`. -/
@[expose]
public def checkEntry (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (out : List Nat) :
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
@[expose]
public def checkAt (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) :
    Except String Unit :=
  let inn : List Nat := liveAt ctx.live pc
  let out : List Nat := ctx.liveAfter pc instr
  if
      !(usesOf instr).all inn.contains &&
        !(entry.isNone && (defsOf instr).all (!out.contains ·)) then
    .error s!"instruction {pc} reads a slot that is not live before it"
  else
    if !out.all (fun x => (defsOf instr).contains x || inn.contains x) then
      .error s!"the slots live after instruction {pc} are not live before it"
    else checkEntry ctx pc instr out entry

/-- Check every entry of the allocation from index `pc` on. -/
@[expose]
public def checkCode (ctx : CheckCtx M) :
    Nat → List (Instr Nat) → List (Option (Instr M)) → Except String Unit
  | _, [], [] => .ok ()
  | pc, instr :: rest, entry :: entries => do
    checkAt ctx pc instr entry
    checkCode ctx (pc + 1) rest entries
  | _, _, _ => .error "the allocation does not give one entry per instruction"

/-- The checker's view of the allocation `alloc` of `fn`, where calls destroy `clobbers`. -/
public abbrev Allocation.checkCtx (alloc : Allocation M) (clobbers : M → Bool) (fn : Fn Nat) :
    CheckCtx M :=
  { loc := alloc.loc, clobbers, code := fn.code, live := alloc.live }

/-- Check the allocation `alloc` of `fn`, where a call destroys the locations `clobbers` marks,
and give the allocated function when the check passes. -/
@[expose]
public def checkAlloc (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) :
    Except String (Fn M) := do
  if !(liveAt alloc.live 0).all fn.params.contains then
    throw s!"{fn.name} reads a slot before writing it"
  if !decide (fn.params.map alloc.loc).Nodup then
    throw s!"two parameters of {fn.name} share a location"
  checkCode (alloc.checkCtx clobbers fn) 0 fn.code alloc.code
  return alloc.apply fn

/-! ## What the checker establishes -/

/-- What the checker establishes of `instr` at `pc` and its entry. This is proof-only evidence. -/
public structure CheckedAt (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat)
    (entry : Option (Instr M)) : Prop where
  /-- the slots the instruction reads are live before it -/
  uses :
    (∀ x ∈ usesOf instr, x ∈ liveAt ctx.live pc) ∨
      (entry = none ∧ ∀ d ∈ defsOf instr, d ∉ ctx.liveAfter pc instr)
  /-- a slot live after the instruction is written by it or live before it -/
  closed : ∀ x ∈ ctx.liveAfter pc instr, x ∈ defsOf instr ∨ x ∈ liveAt ctx.live pc
  /-- a kept instruction is renamed and keeps the live slots; a dropped one may be dropped -/
  entryOk :
    match entry with
    | some instr' =>
      instr' = renameInstr ctx.loc instr ∧
        keptOk ctx.loc ctx.clobbers instr (ctx.liveAfter pc instr) = true
    | none => droppable ctx.loc instr (ctx.liveAfter pc instr) = true

omit [Inhabited M] in
/-- The facts of `CheckedAt` follow from the success of `checkAt`. -/
private theorem checkAt_ok {ctx : CheckCtx M} {pc : Nat} {instr : Instr Nat}
    {entry : Option (Instr M)} (ok : checkAt ctx pc instr entry = .ok ()) :
    CheckedAt ctx pc instr entry := by
  simp only [checkAt] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i u c
  simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at c
  refine ⟨?_, c, ?_⟩
  · by_cases h : (usesOf instr).all (liveAt ctx.live pc).contains = true
    · exact .inl fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at u
      have h' :=
        Classical.not_not.mp fun hf => u ⟨Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr hf⟩
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
        Bool.not_eq_true'] at h'
      exact
        .inr
          ⟨h'.1, fun d hd hm =>
            Bool.false_ne_true ((h'.2 d hd).symm.trans (List.contains_iff_mem.mpr hm))⟩
  · cases entry with
    | none =>
      simp only [checkEntry] at ok
      split at ok
      · rename_i hDrop
        exact hDrop
      · cases ok
    | some instr' =>
      simp only [checkEntry] at ok
      split at ok
      · rename_i hRen
        split at ok
        · rename_i hKept
          exact ⟨hRen, hKept⟩
        · cases ok
      · cases ok

omit [Inhabited M] in
/-- A passing `checkCode` gives one entry per instruction and `CheckedAt` at every index. -/
private theorem checkCode_ok {ctx : CheckCtx M} {pc : Nat} {instrs : List (Instr Nat)}
    {entries : List (Option (Instr M))} (ok : checkCode ctx pc instrs entries = .ok ()) :
    entries.length = instrs.length ∧
      ∀ i instr,
        instrs[i]? = some instr →
          ∃ entry, entries[i]? = some entry ∧ CheckedAt ctx (pc + i) instr entry :=
  match instrs, entries with
  | [], [] => ⟨rfl, fun _ _ h => by cases h⟩
  | [], _ :: _ | _ :: _, [] => by cases ok
  | instr :: _, entry :: _ => by
    simp only [checkCode, bind, Except.bind] at ok
    cases h1 : checkAt ctx pc instr entry with
    | error _ =>
      rw [h1] at ok
      cases ok
    | ok _ =>
      rw [h1] at ok
      obtain ⟨len, later⟩ := checkCode_ok ok
      refine ⟨congrArg Nat.succ len, fun i instr' hi => ?_⟩
      cases i with
      | zero =>
        cases hi
        exact ⟨entry, rfl, checkAt_ok h1⟩
      | succ i =>
        rw [show pc + (i + 1) = pc + 1 + i by omega]
        exact later i instr' hi

/-- What `checkAlloc` establishes about the whole function. This is proof-only evidence. -/
public structure AllocChecked (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) :
    Prop where
  /-- every slot live at the entry is a parameter -/
  entryLive : ∀ x ∈ liveAt alloc.live 0, x ∈ fn.params
  /-- the parameters have distinct locations -/
  paramsDistinct : (fn.params.map alloc.loc).Nodup
  /-- there is one entry per instruction -/
  length : alloc.code.length = fn.code.length
  /-- every instruction passes the check -/
  at_ :
    ∀ pc instr,
      fn.code[pc]? = some instr →
        ∃ entry,
          alloc.code[pc]? = some entry ∧ CheckedAt (alloc.checkCtx clobbers fn) pc instr entry

/-- A passing `checkAlloc` gives `AllocChecked`, and its function is the allocation applied. -/
private theorem checkAlloc_ok {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M}
    {fn' : Fn M} (ok : checkAlloc clobbers fn alloc = .ok fn') :
    AllocChecked clobbers fn alloc ∧ fn' = alloc.apply fn := by
  simp only [checkAlloc, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i entryLive
  split at ok
  · cases ok
  rename_i distinct
  split at ok
  · cases ok
  rename_i hcode
  obtain ⟨len, at_⟩ := checkCode_ok hcode
  cases ok
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at entryLive distinct
  refine ⟨⟨entryLive, distinct, len, fun pc instr h => ?_⟩, rfl⟩
  obtain ⟨entry, he, hc⟩ := at_ pc instr h
  rw [Nat.zero_add] at hc
  exact ⟨entry, he, hc⟩

/-! ## Positions in the new code -/

/-- The index in `entries.filterMap id` of the entry at `pc`: the kept entries before it. -/
@[expose]
public def keptBefore {α : Type} (entries : List (Option α)) (pc : Nat) : Nat :=
  ((entries.take pc).filterMap id).length

/-- Reading the filtered list at `keptBefore entries pc` recovers the kept entry at `pc`. -/
private theorem keptBefore_get {α : Type} {entries : List (Option α)} {pc : Nat} {a : α}
    (h : entries[pc]? = some (some a)) : (entries.filterMap id)[keptBefore entries pc]? = some a :=
  match entries, pc, h with
  | some _ :: _, 0, rfl => rfl
  | none :: es, pc + 1, h => by
    simp only [keptBefore, List.take_succ_cons,
      List.filterMap_cons_none (rfl : id (none : Option α) = none)]
    exact keptBefore_get (entries := es) h
  | some _ :: es, pc + 1, h => by
    simp only [keptBefore, List.take_succ_cons, List.filterMap_cons_some (f := id) rfl,
      List.length_cons, List.getElem?_cons_succ]
    exact keptBefore_get (entries := es) h

/-- Advancing `pc` by one increases `keptBefore` by one if and only if the entry is kept. -/
private theorem keptBefore_succ {α : Type} {entries : List (Option α)} {pc : Nat} {e : Option α}
    (h : entries[pc]? = some e) :
    keptBefore entries (pc + 1) = keptBefore entries pc + (if e.isSome then 1 else 0) := by
  simp only [keptBefore, List.take_add_one, h, Option.toList_some, List.filterMap_append,
    List.length_append]
  cases e <;> rfl

/-- No kept entries precede index 0. -/
@[simp]
public theorem keptBefore_zero {α : Type} (entries : List (Option α)) : keptBefore entries 0 = 0 :=
  rfl

/-- A label of the new code is at the old label's kept entry, when entries keep the old labels. -/
private theorem findLabel_filterMap {L M : Type} {code : List (Instr L)}
    {entries : List (Option (Instr M))} (labels : entries.map (·.bind labelOf) = code.map labelOf)
    (l : Nat) : findLabel (entries.filterMap id) l = (findLabel code l).map (keptBefore entries) :=
  match code, entries with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by cases labels
  | _ :: _, none :: _ => by
    simp only [List.map_cons, List.cons.injEq, Option.bind_none] at labels
    rw [List.filterMap_cons_none (rfl : id (none : Option (Instr M)) = none),
      findLabel_filterMap labels.2, findLabel_cons, ← labels.1]
    split
    · cases ‹_›
    · simp only [Option.map_map]
      rfl
  | _ :: _, some _ :: _ => by
    simp only [List.map_cons, List.cons.injEq, Option.bind_some] at labels
    rw [List.filterMap_cons_some (f := id) rfl, findLabel_cons, findLabel_cons, labels.1,
      findLabel_filterMap labels.2]
    split
    · rfl
    · rw [Option.map_map, Option.map_map]
      rfl

/-! ## The simulation -/

variable {width : Nat}

/-- Two settings agree for an allocation: the setting `dst` of the new function has the oracle,
system calls, calls and data block of the setting `src` of the old one, no call destroys a slot
of the old function, and a call destroys in the new function only locations that `clobbers`
marks. Junk words are free on both sides. This is proof-only evidence. -/
public structure SettingsAgree (clobbers : M → Bool) (src : Setting Nat width)
    (dst : Setting M width) : Prop where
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
public structure Matches (alloc : Allocation M) (state : State Nat width) (state' : State M width) :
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
public def ConfigMatches (alloc : Allocation M) : Config Nat width → Config M width → Prop
  | .running state, .running state' => Matches alloc state state'
  | .returned out, .returned out' => out' = out
  | _, _ => False

omit [DecidableEq M] [Inhabited M] in
/-- An operand whose slots have their words at their locations evaluates alike after renaming. -/
private theorem eval_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {op : Operand Nat} (agree : ∀ x ∈ operandLocs op, vals' (loc x) = vals x) :
    Operand.eval vals' (renameOperand loc op) = Operand.eval vals op :=
  match op with
  | .imm _ => rfl
  | .loc x => agree x (List.mem_singleton_self _)

omit [DecidableEq M] [Inhabited M] in
/-- Operands whose slots have their words at their locations evaluate alike after renaming. -/
private theorem evalList_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {ops : List (Operand Nat)} (agree : ∀ x ∈ ops.flatMap operandLocs, vals' (loc x) = vals x) :
    Operand.evalList vals' (ops.map (renameOperand loc)) = Operand.evalList vals ops := by
  simp only [Operand.evalList, List.map_map]
  exact
    List.map_congr_left fun _ ho =>
      eval_rename fun _ hx => agree _ (List.mem_flatMap.mpr ⟨_, ho, hx⟩)

/-- The slots live before a successor are live after the instruction. -/
private theorem liveAt_succ_sub {code : List (Instr Nat)} {live : List (List Nat)} {pc q : Nat}
    {instr : Instr Nat} (hq : q ∈ successors code pc instr) :
    ∀ x ∈ liveAt live q, x ∈ liveAfter code live pc instr := fun _ hx =>
  List.mem_flatMap.mpr ⟨q, hq, hx⟩

/-- Context for updating a single defined slot `dst` across a renaming `loc`. This is data. -/
private structure DefUpdateCtx (M : Type) (width : Nat) where
  /-- slot-to-location map -/
  loc : Nat → M
  /-- source store before the definition -/
  vals : Nat → Word width
  /-- target store before the definition -/
  vals' : M → Word width
  /-- slots live before the instruction -/
  inn : List Nat
  /-- slots live after the instruction -/
  out : List Nat
  /-- slot defined by the instruction -/
  dst : Nat
  /-- value written to `dst` -/
  value : Word width

omit [DecidableEq M] [Inhabited M] in
/-- After a definition of `ctx.dst` that the allocation drops, the live slots keep their words. -/
private theorem vals_drop (ctx : DefUpdateCtx M width)
    (agree : ∀ x ∈ ctx.inn, ctx.vals' (ctx.loc x) = ctx.vals x)
    (closed : ∀ x ∈ ctx.out, x ∈ [ctx.dst] ∨ x ∈ ctx.inn) (dead : ctx.dst ∉ ctx.out) :
    ∀ x ∈ ctx.out, ctx.vals' (ctx.loc x) = setVal ctx.vals ctx.dst ctx.value x := fun x hx => by
  have hne : x ≠ ctx.dst := by
    intro hEq
    rw [hEq] at hx
    exact dead hx
  simp only [setVal, hne, ite_false]
  exact agree x ((closed x hx).resolve_left (mt List.mem_singleton.mp hne))

omit [Inhabited M] in
/-- After a definition of `ctx.dst` that the allocation keeps, every live slot's location holds the
slot's word, when no other live slot shares `ctx.dst`'s location or the one that does holds the
defined word. -/
private theorem vals_def (ctx : DefUpdateCtx M width)
    (agree : ∀ x ∈ ctx.inn, ctx.vals' (ctx.loc x) = ctx.vals x)
    (closed : ∀ x ∈ ctx.out, x ∈ [ctx.dst] ∨ x ∈ ctx.inn)
    (keep : ∀ x ∈ ctx.out, x ≠ ctx.dst → ctx.loc x ≠ ctx.loc ctx.dst ∨ ctx.value = ctx.vals x) :
    ∀ x ∈ ctx.out,
      setVal ctx.vals' (ctx.loc ctx.dst) ctx.value (ctx.loc x) =
        setVal ctx.vals ctx.dst ctx.value x :=
  fun x hx => by
  by_cases hxd : x = ctx.dst
  · subst hxd
    simp only [setVal, ↓reduceIte]
  simp only [setVal, hxd, ite_false]
  split
  · exact (keep x hx hxd).elim (absurd ‹_›) id
  · exact agree x ((closed x hx).resolve_left (mt List.mem_singleton.mp hxd))

/-- Running one step from a running configuration is `step`. -/
private theorem runSteps_one {L : Type} [DecidableEq L] (setting : Setting L width)
    (code : List (Instr L)) (state : State L width) :
    runSteps setting code 1 (.running state) = step setting code state := by
  simp only [runSteps]
  cases step setting code state <;> rfl

/-- `setVals` of one destination succeeds exactly on one value. -/
private theorem setVals_single {L : Type} [DecidableEq L] {vals vals' : L → Word width} {d : L}
    {values : List (Word width)} (h : setVals vals [d] values = some vals') :
    ∃ value, values = [value] ∧ vals' = setVal vals d value :=
  match values, h with
  | [value], h =>
    ⟨value, rfl, by
      simp only [setVals, Option.some.injEq] at h
      exact h.symm⟩

/-- `setVals` succeeds only on lists of the same length. -/
private theorem setVals_length {L : Type} [DecidableEq L] {vals vals' : L → Word width}
    {dsts : List L} {values : List (Word width)} (h : setVals vals dsts values = some vals') :
    dsts.length = values.length :=
  match dsts, values with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by cases h
  | _ :: _, _ :: _ => by
    simp only [setVals] at h
    exact congrArg Nat.succ (setVals_length h)

/-- The kept entries keep exactly the old code's labels, since a dropped entry is a definition. -/
public theorem AllocChecked.labels {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M}
    (checked : AllocChecked clobbers fn alloc) :
    alloc.code.map (·.bind labelOf) = fn.code.map labelOf :=
  List.ext_getElem? fun n => by
    simp only [List.getElem?_map]
    cases h : fn.code[n]? with
    | none =>
      have hGe : alloc.code.length ≤ n := by
        rw [checked.length]
        exact List.getElem?_eq_none_iff.mp h
      simp only [Option.map_none, List.getElem?_eq_none hGe]
    | some instr =>
      obtain ⟨entry, he, chk⟩ := checked.at_ n instr h
      rw [he]
      cases entry with
      | some _ => simp only [chk.entryOk.1, Option.map_some, Option.bind_some, labelOf_renameInstr]
      | none =>
        cases instr <;>
          first
          | rfl
          | exact absurd chk.entryOk Bool.false_ne_true

/-- An allocation the checker accepted, with the settings the old and the new function run under.
This is a mix: `clobbers`, `fn`, `alloc`, `src` and `dst` are data, and `checked` and `agree` are
proof-only evidence. The lemmas of the simulation take it whole. -/
public structure CheckedSim (M : Type) [DecidableEq M] [Inhabited M] (width : Nat) where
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
private structure StepsToNext (alloc : Allocation M) (state state' : State Nat width)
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
private theorem matches_next {alloc : Allocation M} {state state' : State Nat width}
    {tstate tstate' : State M width} (m : Matches alloc state tstate)
    (he : ∃ j, alloc.code[state.pc]? = some (some j))
    (next : StepsToNext alloc state state' tstate tstate') : Matches alloc state' tstate' := by
  obtain ⟨_, he⟩ := he
  refine ⟨?_, next.mem, next.world, next.cost, next.calls, ?_⟩
  · rw [next.newPc, next.oldPc, m.pc, keptBefore_succ he]
    rfl
  · rw [next.oldPc]
    exact next.vals

/-- Query for checking that a kept single-slot definition avoids clobbering another live slot.
This is data. -/
private structure KeptDefQuery (M : Type) where
  /-- checker context providing slot locations and clobbers -/
  ctx : CheckCtx M
  /-- instruction under consideration -/
  instr : Instr Nat
  /-- slots live after `instr` -/
  out : List Nat
  /-- slot defined by `instr` -/
  dst : Nat
  /-- other live slot tested against `dst` -/
  other : Nat

/-- Hypotheses for `keptOk_def` on a `KeptDefQuery`. This is proof-only evidence. -/
private structure KeptDefOk (q : KeptDefQuery M) : Prop where
  /-- `keptOk` accepts `q.instr` with live-out set `q.out` -/
  keep : keptOk q.ctx.loc q.ctx.clobbers q.instr q.out = true
  /-- `q.instr` defines exactly `q.dst` -/
  defs : defsOf q.instr = [q.dst]
  /-- `q.other` is live after `q.instr` -/
  inOut : q.other ∈ q.out
  /-- `q.other` differs from `q.dst` -/
  neDst : q.other ≠ q.dst

omit [Inhabited M] in
/-- A kept instruction that defines one slot `q.dst` leaves every other slot live after it at a
location other than `q.dst`'s, unless the instruction is a move from that slot. -/
private theorem keptOk_def (q : KeptDefQuery M) (ok : KeptDefOk q) :
    q.ctx.loc q.other ≠ q.ctx.loc q.dst ∨ q.instr = .mov q.dst (.loc q.other) := by
  have keep := ok.keep
  have defs := ok.defs
  have hy := ok.inOut
  have hyd := ok.neDst
  cases hI : q.instr <;> rw [hI] at defs keep <;> cases defs
  · have h := List.all_eq_true.mp keep q.other hy
    simp only [Bool.or_eq_true, beq_iff_eq, hyd, false_or, bne_iff_ne] at h
    rcases h with hSrc | hNe
    · rw [hSrc]
      exact .inr rfl
    · exact .inl hNe
  all_goals
    first
    | ( have h := List.all_eq_true.mp keep q.other hy
        simp only [Bool.or_eq_true, beq_iff_eq, hyd, false_or, bne_iff_ne] at h
        exact .inl h)
    | ( simp only [keptOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          List.contains_iff_mem] at keep
        refine
          (keep.2 q.other hy).elim (fun h => absurd (List.mem_singleton.mp h) hyd) fun h =>
            .inl fun he => ?_
        rw [he,
          List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_singleton_self q.dst))] at h
        cases h.1)

omit [Inhabited M] in
/-- Every droppable instruction falls through to `pc + 1`. -/
private theorem droppable_succ {loc : Nat → M} {instr : Instr Nat} {out : List Nat}
    (h : droppable loc instr out = true) {code : List (Instr Nat)} {pc : Nat} :
    pc + 1 ∈ successors code pc instr := by
  cases instr <;>
    first
    | cases h
    | exact List.mem_singleton_self _

/-- One step of `sim.fn` from matching states `state` and `tstate` at instruction `instr`. This is
data. -/
private structure StepCase (M : Type) [DecidableEq M] [Inhabited M] (width : Nat) where
  /-- the checked simulation context -/
  sim : CheckedSim M width
  /-- the source instruction at `state.pc` -/
  instr : Instr Nat
  /-- the source state before the step -/
  state : State Nat width
  /-- the target state before the step -/
  tstate : State M width
  /-- the source configuration after the step -/
  config : Config Nat width

/-- Common hypotheses shared by single-step simulation lemmas for `StepCase`. This is proof-only
evidence. -/
private structure StepCaseOk (sc : StepCase M width) : Prop where
  /-- the source and target states match -/
  matched : Matches sc.sim.alloc sc.state sc.tstate
  /-- `sc.instr` is the instruction at `sc.state.pc` -/
  atOld : sc.sim.fn.code[sc.state.pc]? = some sc.instr
  /-- the source function steps to `sc.config` -/
  stepped : step sc.sim.src sc.sim.fn.code sc.state = some sc.config

/-- Evidence that `sc.instr` is a dead single-slot definition whose value is discarded. This is
proof-only evidence. -/
private structure DeadDropOk (sc : StepCase M width) (d : Nat) (v : Word width) : Prop where
  /-- `sc.instr` defines only slot `d` -/
  defs : defsOf sc.instr = [d]
  /-- the source step only writes `v` to `d` and advances `pc` -/
  nextCfg : sc.config = sc.state.next (setVal sc.state.vals d v)
  /-- `d` is not live after `sc.instr` -/
  dead : !((liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr).contains d) = true

/-- Dropping a dead single-slot definition leaves `ConfigMatches` intact with no target step. -/
private theorem alloc_step_drop_dead (sc : StepCase M width) (ok : StepCaseOk sc)
    (he : sc.sim.alloc.code[sc.state.pc]? = some none) {d : Nat} {v : Word width}
    (drop : DeadDropOk sc d v) : ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr ok.atOld
  rw [he] at he'
  cases he'
  have defs := drop.defs
  have hCfg := drop.nextCfg
  have nl := drop.dead
  have closed' :
    ∀ x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr,
      x ∈ [d] ∨ x ∈ liveAt sc.sim.alloc.live sc.state.pc := by
    rw [← defs]
    exact chk.closed
  have notLive : d ∉ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr := by
    intro hm
    rw [List.contains_iff_mem.mpr hm] at nl
    cases nl
  let ctx : DefUpdateCtx M width :=
    { loc := sc.sim.alloc.loc, vals := sc.state.vals, vals' := sc.tstate.vals,
      inn := liveAt sc.sim.alloc.live sc.state.pc,
      out := liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr, dst := d, value := v }
  have m := ok.matched
  rw [hCfg]
  refine
    ⟨by
      rw [m.pc, keptBefore_succ he]
      rfl, m.mem, m.world, m.cost, m.calls, fun x hx => ?_⟩
  exact vals_drop ctx m.vals closed' notLive x (liveAt_succ_sub (droppable_succ chk.entryOk) x hx)

/-- Dropping a `mov` instruction leaves `ConfigMatches` intact with no target step. -/
private theorem alloc_step_drop_mov (sc : StepCase M width) (ok : StepCaseOk sc)
    (he : sc.sim.alloc.code[sc.state.pc]? = some none) {d : Nat} {source : Operand Nat}
    (hI : sc.instr = .mov d source) :
    ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr ok.atOld
  rw [he] at he'
  cases he'
  have drop :
    droppable sc.sim.alloc.loc (.mov d source)
        (liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc (.mov d source)) =
      true := by
    simpa [hI] using chk.entryOk
  have hi := ok.atOld
  rw [hI] at hi
  have h := ok.stepped
  rw [step_mov sc.sim.src hi] at h
  have hCfg := Option.some.inj h
  cases source with
  | imm =>
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], hCfg.symm, by simpa [hI, droppable] using drop⟩
  | loc y =>
    simp only [droppable, Bool.or_eq_true, beq_iff_eq] at drop
    rcases drop with same | deadFlag
    · have m := ok.matched
      rw [← hCfg]
      refine
        ⟨by
          rw [m.pc, keptBefore_succ he]
          rfl, m.mem, m.world, m.cost, m.calls, fun x hx => ?_⟩
      have hxOut := liveAt_succ_sub (code := sc.sim.fn.code) (droppable_succ chk.entryOk) x hx
      rw [hI] at hxOut
      by_cases hxd : x = d
      · subst hxd
        have hUses := chk.uses
        rw [hI] at hUses
        have used := hUses.resolve_right fun ⟨_, dd⟩ => dd x (List.mem_singleton_self _) hxOut
        rw [same, m.vals y (used y (List.mem_singleton_self _))]
        simp only [setVal, Operand.eval, ↓reduceIte]
      · have hClosed := chk.closed x
        rw [hI] at hClosed
        simp only [setVal, hxd, ite_false]
        exact m.vals x ((hClosed hxOut).resolve_left (mt List.mem_singleton.mp hxd))
    · exact
        alloc_step_drop_dead sc ok he
          ⟨by simp [hI, defsOf], hCfg.symm, by simpa [hI] using deadFlag⟩

/-- A step of the old function over a dropped instruction is no step of the new function. -/
private theorem alloc_step_drop (sc : StepCase M width) (ok : StepCaseOk sc)
    (he : sc.sim.alloc.code[sc.state.pc]? = some none) :
    ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr ok.atOld
  rw [he] at he'
  cases he'
  have drop :
    droppable sc.sim.alloc.loc sc.instr
        (liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr) =
      true :=
    chk.entryOk
  have hi := ok.atOld
  have h := ok.stepped
  cases hI : sc.instr with
  | mov d source => exact alloc_step_drop_mov sc ok he hI
  | bin d op lhs rhs =>
    rw [hI] at hi
    simp only [hI] at drop
    rw [step_bin sc.sim.src hi] at h
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], (Option.some.inj h).symm, by simpa [hI, droppable] using drop⟩
  | frameAddr d off =>
    rw [hI] at hi
    simp only [hI] at drop
    rw [step_frameAddr sc.sim.src hi] at h
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], (Option.some.inj h).symm, by simpa [hI, droppable] using drop⟩
  | load d w addr off =>
    rw [hI] at hi
    simp only [hI] at drop
    rw [step_load sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, -, hCfg⟩ := h
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], hCfg.symm, by simpa [hI, droppable] using drop⟩
  | loadIdx d w base idx scale off =>
    rw [hI] at hi
    simp only [hI] at drop
    rw [step_loadIdx sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, -, hCfg⟩ := h
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], hCfg.symm, by simpa [hI, droppable] using drop⟩
  | _ =>
    simp only [hI] at drop
    cases drop

/-- Additional hypotheses for a kept instruction in `StepCase`. This is proof-only evidence. -/
private structure KeptStepOk (sc : StepCase M width) extends StepCaseOk sc where
  /-- the allocation keeps `sc.instr` as its renamed form -/
  atEntry : sc.sim.alloc.code[sc.state.pc]? = some (some (renameInstr sc.sim.alloc.loc sc.instr))
  /-- the checker validated `sc.instr` with its kept entry -/
  chk :
    CheckedAt (sc.sim.alloc.checkCtx sc.sim.clobbers sc.sim.fn) sc.state.pc sc.instr
      (some (renameInstr sc.sim.alloc.loc sc.instr))

/-- The renamed instruction sits at `sc.tstate.pc` in the filtered allocated code. -/
private theorem KeptStepOk.atFiltered {sc : StepCase M width} (ok : KeptStepOk sc) :
    (sc.sim.alloc.code.filterMap id)[sc.tstate.pc]? =
      some (renameInstr sc.sim.alloc.loc sc.instr) := by
  rw [ok.matched.pc]
  exact keptBefore_get ok.atEntry

/-- Every operand whose slots belong to `usesOf sc.instr` evaluates alike in both states. -/
private theorem KeptStepOk.usesOp {sc : StepCase M width} (ok : KeptStepOk sc) {op : Operand Nat}
    (sub : operandLocs op ⊆ usesOf sc.instr) :
    Operand.eval sc.tstate.vals (renameOperand sc.sim.alloc.loc op) =
      Operand.eval sc.state.vals op := by
  have ul := ok.chk.uses.resolve_right fun ⟨e, _⟩ => by cases e
  exact eval_rename fun y hy => ok.matched.vals y (ul y (sub hy))

/-- Every operand list whose slots belong to `usesOf sc.instr` evaluates alike in both states. -/
private theorem KeptStepOk.usesOps {sc : StepCase M width} (ok : KeptStepOk sc)
    {ops : List (Operand Nat)} (sub : ops.flatMap operandLocs ⊆ usesOf sc.instr) :
    Operand.evalList sc.tstate.vals (ops.map (renameOperand sc.sim.alloc.loc)) =
      Operand.evalList sc.state.vals ops := by
  have ul := ok.chk.uses.resolve_right fun ⟨e, _⟩ => by cases e
  exact evalList_rename fun y hy => ok.matched.vals y (ul y (sub hy))

/-- Side conditions for a kept instruction that defines a single slot `d` with `value`. This is
proof-only evidence. -/
private structure DefineStepReq (sc : StepCase M width) (d : Nat) (value : Word width) : Prop where
  /-- `sc.instr` defines only slot `d` -/
  defs : defsOf sc.instr = [d]
  /-- if `sc.instr` is a register move from `y`, `value` is `sc.state.vals y` -/
  movV : ∀ y, sc.instr = .mov d (.loc y) → value = sc.state.vals y
  /-- fallthrough to `pc + 1` is a successor of `sc.instr` -/
  succ : sc.state.pc + 1 ∈ successors sc.sim.fn.code sc.state.pc sc.instr

/-- When a kept instruction defines a single slot `d`, writing `value` preserves `ConfigMatches`. -/
private theorem KeptStepOk.defineStep {sc : StepCase M width} (ok : KeptStepOk sc) {d : Nat}
    (value : Word width) (req : DefineStepReq sc d value) :
    ∃ c',
      some (sc.tstate.next (setVal sc.tstate.vals (sc.sim.alloc.loc d) value)) = some c' ∧
        ConfigMatches sc.sim.alloc (sc.state.next (setVal sc.state.vals d value)) c' := by
  have m := ok.matched
  have closed' :
    ∀ x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr,
      x ∈ [d] ∨ x ∈ liveAt sc.sim.alloc.live sc.state.pc := by
    rw [← req.defs]
    exact ok.chk.closed
  let ctx : DefUpdateCtx M width :=
    { loc := sc.sim.alloc.loc, vals := sc.state.vals, vals' := sc.tstate.vals,
      inn := liveAt sc.sim.alloc.live sc.state.pc,
      out := liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr, dst := d, value }
  refine
    ⟨_, rfl,
      matches_next m ⟨_, ok.atEntry⟩ ⟨rfl, rfl, m.mem, m.world, m.cost, m.calls, fun x hx => ?_⟩⟩
  refine
    vals_def ctx m.vals closed'
      (fun y hy hyd =>
        let q : KeptDefQuery M :=
          { ctx := sc.sim.alloc.checkCtx sc.sim.clobbers sc.sim.fn, instr := sc.instr,
            out := liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr, dst := d,
            other := y }
        (keptOk_def q ⟨ok.chk.entryOk.2, req.defs, hy, hyd⟩).imp_right (req.movV y))
      x (liveAt_succ_sub req.succ x hx)

/-- When a kept jump takes label `l` to `q`, both states jump to matching positions. -/
private theorem KeptStepOk.jumpStep {sc : StepCase M width} (ok : KeptStepOk sc) {l q : Nat}
    (hq : findLabel sc.sim.fn.code l = some q) (nd : defsOf sc.instr = [])
    (hs : q ∈ successors sc.sim.fn.code sc.state.pc sc.instr) :
    ∃ c',
      sc.tstate.jump (sc.sim.alloc.code.filterMap id) l = some c' ∧
        ConfigMatches sc.sim.alloc (.running { sc.state with pc := q }) c' := by
  have m := ok.matched
  refine
    ⟨.running { sc.tstate with pc := keptBefore sc.sim.alloc.code q }, by
      simp only [State.jump, findLabel_filterMap sc.sim.checked.labels, hq, Option.map_some],
      ⟨rfl, m.mem, m.world, m.cost, m.calls, fun x hx => ?_⟩⟩
  have hClosed := ok.chk.closed x (liveAt_succ_sub hs x hx)
  rw [nd] at hClosed
  exact m.vals x (hClosed.resolve_left List.not_mem_nil)

/-- When a kept non-defining instruction steps to `pc + 1`, matching memory and cost preserve
`ConfigMatches`. -/
private theorem KeptStepOk.keepStep {sc : StepCase M width} (ok : KeptStepOk sc) {mem : Memory}
    {cost : Nat} (nd : defsOf sc.instr = [])
    (hs : sc.state.pc + 1 ∈ successors sc.sim.fn.code sc.state.pc sc.instr) :
    ∃ c',
      some
            (Config.running
              { sc.tstate with
                pc := sc.tstate.pc + 1, mem, cost }) =
          some c' ∧
        ConfigMatches sc.sim.alloc
          (.running
            { sc.state with
              pc := sc.state.pc + 1, mem, cost })
          c' := by
  have m := ok.matched
  refine
    ⟨_, rfl, matches_next m ⟨_, ok.atEntry⟩ ⟨rfl, rfl, rfl, m.world, rfl, m.calls, fun x hx => ?_⟩⟩
  have hClosed := ok.chk.closed x (liveAt_succ_sub hs x hx)
  rw [nd] at hClosed
  exact m.vals x (hClosed.resolve_left List.not_mem_nil)

/-- A step of the old function over a kept `call` is one step of the new function. -/
private theorem alloc_step_call (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .call .. => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have he := ok.atEntry
  have hat := ok.atFiltered
  have keep := ok.chk.entryOk.2
  have h := ok.stepped
  have m := ok.matched
  cases hI : sc.instr with
  | call sym args dsts
    cCall =>
    have uses := ok.usesOps (ops := args) (by simp [hI, usesOf])
    rw [hI] at hi he hat keep
    rw [step_call sc.sim.src hi] at h
    cases hc :
      sc.sim.src.calls sym sc.state.world (Operand.evalList sc.state.vals args) sc.state.mem with
    | none => simp [hc] at h
    | some out =>
      simp only [hc, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨vals', hset, hCfg⟩ := h
      simp only [sc.sim.agree.srcKeeps, Bool.false_eq_true, ↓reduceIte] at hset
      simp only [keptOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true] at keep
      let clobVals : M → Word width := fun l =>
        if sc.sim.dst.clobbered l = true then sc.sim.dst.junk (sc.tstate.calls + 1) l
        else sc.tstate.vals l
      obtain ⟨tvals', htset⟩ :=
        setVals_isSome clobVals (dsts.map sc.sim.alloc.loc) out.results
          (by simp only [List.length_map, setVals_length hset])
      have htset' := htset
      dsimp only [clobVals] at htset'
      rw [step_call sc.sim.dst hat, uses, sc.sim.agree.calls, m.world, m.mem, hc, Option.bind_some,
        htset', Option.map_some, ← hCfg]
      refine
        ⟨_, rfl,
          matches_next m ⟨_, he⟩
            ⟨rfl, rfl, rfl, rfl, m.cost, congrArg (· + 1) m.calls, fun x hx => ?_⟩⟩
      have hout :=
        liveAt_succ_sub (code := sc.sim.fn.code) (live := sc.sim.alloc.live) (pc := sc.state.pc)
          (q := sc.state.pc + 1) (instr := .call sym args dsts cCall) (List.mem_singleton_self _) x
          hx
      by_cases hd : x ∈ dsts
      · exact
          setVals_map ⟨sc.sim.alloc.loc, sc.state.vals, vals', clobVals, tvals', dsts, out.results⟩
            ⟨hset, htset, keep.1⟩ hd
      obtain ⟨notImg, keptLoc⟩ := (keep.2 x hout).resolve_left hd
      have nc : sc.sim.dst.clobbered (sc.sim.alloc.loc x) = false :=
        Bool.eq_false_iff.mpr fun hclob =>
          Bool.false_ne_true (keptLoc.symm.trans (sc.sim.agree.dstClobbers _ hclob))
      dsimp only
      rw [setVals_other htset (mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp notImg)),
        setVals_other hset hd]
      have hClosed := ok.chk.closed x
      rw [hI] at hClosed
      simpa [clobVals, nc] using m.vals x ((hClosed hout).resolve_left hd)
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- A step of the old function over a kept `syscall` is one step of the new function. -/
private theorem alloc_step_syscall (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .syscall .. => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have he := ok.atEntry
  have hat := ok.atFiltered
  have keep := ok.chk.entryOk.2
  have h := ok.stepped
  have m := ok.matched
  cases hI : sc.instr with
  | syscall args d =>
    have uses := ok.usesOps (ops := args) (by simp [hI, usesOf])
    rw [hI] at hi he hat keep
    rw [step_syscall sc.sim.src hi] at h
    cases hp :
      sc.sim.src.syscalls.perform sc.sim.src.oracle sc.state.world sc.state.mem
        (Operand.evalList sc.state.vals args) with
    | none => simp [hp] at h
    | some out =>
      simp only [hp, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨vals', hset, hCfg⟩ := h
      obtain ⟨value, hres, rfl⟩ := setVals_single hset
      rw [step_syscall sc.sim.dst hat, uses, sc.sim.agree.syscalls, sc.sim.agree.oracle, m.world,
        m.mem, hp]
      simp only [Option.bind_some, hres, setVals, Option.map_some]
      rw [← hCfg]
      refine
        ⟨_, rfl,
          matches_next m ⟨_, he⟩
            ⟨rfl, rfl, rfl, rfl, m.cost, congrArg (· + 1) m.calls, fun x hx => ?_⟩⟩
      let ctx : DefUpdateCtx M width :=
        { loc := sc.sim.alloc.loc, vals := sc.state.vals, vals' := sc.tstate.vals,
          inn := liveAt sc.sim.alloc.live sc.state.pc,
          out := liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc (.syscall args d), dst := d,
          value }
      have hClosed := ok.chk.closed
      rw [hI] at hClosed
      refine
        vals_def ctx m.vals hClosed
          (fun y hy hyd =>
            let q : KeptDefQuery M :=
              { ctx := sc.sim.alloc.checkCtx sc.sim.clobbers sc.sim.fn, instr := .syscall args d,
                out := liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc (.syscall args d),
                dst := d, other := y }
            .inl ((keptOk_def q ⟨keep, rfl, hy, hyd⟩).resolve_right (by cases ·)))
          x (liveAt_succ_sub (List.mem_singleton_self _) x hx)
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- A step of the old function over a kept `mov`, `bin`, or `frameAddr` instruction is one step of
the new function. -/
private theorem alloc_step_arith (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .mov .. | .bin .. | .frameAddr .. => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have hat := ok.atFiltered
  have h := ok.stepped
  cases hI : sc.instr with
  | mov d src =>
    rw [hI] at hi hat
    rw [step_mov sc.sim.src hi] at h
    rw [← Option.some.inj h, step_mov sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf])]
    have hMovVal :
      ∀ y, sc.instr = .mov d (.loc y) → Operand.eval sc.state.vals src = sc.state.vals y := by
      intro _ hMov
      rw [hI] at hMov
      cases hMov
      rfl
    exact ok.defineStep _ ⟨by simp [hI, defsOf], hMovVal, by simp [hI, successors]⟩
  | bin d op lhs rhs =>
    rw [hI] at hi hat
    rw [step_bin sc.sim.src hi] at h
    rw [← Option.some.inj h, step_bin sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf]),
      ok.usesOp (by simp [hI, usesOf])]
    exact ok.defineStep _ ⟨by simp [hI, defsOf], by simp [hI], by simp [hI, successors]⟩
  | frameAddr d _ =>
    rw [hI] at hi hat
    rw [step_frameAddr sc.sim.src hi] at h
    rw [← Option.some.inj h, step_frameAddr sc.sim.dst hat, sc.sim.agree.dataAddr]
    exact ok.defineStep _ ⟨by simp [hI, defsOf], by simp [hI], by simp [hI, successors]⟩
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- A step of the old function over a kept `load` or `loadIdx` instruction is one step of the new
function. -/
private theorem alloc_step_load (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .load .. | .loadIdx .. => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have hat := ok.atFiltered
  have h := ok.stepped
  have m := ok.matched
  cases hI : sc.instr with
  | load d _ addr _ =>
    rw [hI] at hi hat
    rw [step_load sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, hl, hCfg⟩ := h
    rw [← hCfg, step_load sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf]), m.mem, hl]
    exact ok.defineStep _ ⟨by simp [hI, defsOf], by simp [hI], by simp [hI, successors]⟩
  | loadIdx d _ base idx _ _ =>
    rw [hI] at hi hat
    rw [step_loadIdx sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, hl, hCfg⟩ := h
    rw [← hCfg, step_loadIdx sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf]),
      ok.usesOp (by simp [hI, usesOf]), m.mem, hl]
    exact ok.defineStep _ ⟨by simp [hI, defsOf], by simp [hI], by simp [hI, successors]⟩
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- Side conditions for a kept `jnz` or `jcmp` conditional branch. This is a mix: `l` is data,
while `stepped` and `isBranch` are proofs. -/
private structure CondBranchReq (sc : StepCase M width) (cond : Prop) [Decidable cond] where
  /-- branch target label -/
  l : Nat
  /-- the source step evaluates the branch condition `cond` -/
  stepped :
    (if cond then sc.state.jump sc.sim.fn.code l else some (sc.state.next sc.state.vals)) =
      some sc.config
  /-- `sc.instr` is a `jnz` or `jcmp` targeting `l` -/
  isBranch :
    match sc.instr with
    | .jnz _ t | .jcmp _ _ _ t => t = l
    | _ => False

/-- Shared conditional branch transition for kept `jnz` and `jcmp` instructions. -/
private theorem KeptStepOk.condBranch {sc : StepCase M width} (ok : KeptStepOk sc) {cond : Prop}
    [Decidable cond] (req : CondBranchReq sc cond) :
    ∃ c',
      (if cond then sc.tstate.jump (sc.sim.alloc.code.filterMap id) req.l
          else some (sc.tstate.next sc.tstate.vals)) =
          some c' ∧
        ConfigMatches sc.sim.alloc sc.config c' := by
  have h := req.stepped
  have hB := req.isBranch
  have hnd : defsOf sc.instr = [] := by cases hI : sc.instr <;> rw [hI] at hB <;> cases hB <;> rfl
  have hFall : sc.state.pc + 1 ∈ successors sc.sim.fn.code sc.state.pc sc.instr := by
    cases hI : sc.instr <;> rw [hI] at hB <;> cases hB <;> exact List.mem_cons_self
  split at h
  · obtain ⟨q, hq, hCfg⟩ := Option.map_eq_some_iff.mp h
    rw [← hCfg]
    split
    · have hTgt : q ∈ successors sc.sim.fn.code sc.state.pc sc.instr := by
        cases hI : sc.instr <;> rw [hI] at hB <;> cases hB <;> simp [successors, hq]
      exact ok.jumpStep hq hnd hTgt
    · contradiction
  · rw [← Option.some.inj h]
    split
    · contradiction
    · dsimp only [State.next]
      rw [ok.matched.mem, ok.matched.cost]
      exact ok.keepStep hnd hFall

/-- A step of the old function over a kept `jmp`, `jnz`, or `jcmp` instruction is one step of the
new function. -/
private theorem alloc_step_jump (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .jmp _ | .jnz .. | .jcmp .. => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have hat := ok.atFiltered
  have h := ok.stepped
  cases hI : sc.instr with
  | jmp l =>
    rw [hI] at hi hat
    rw [step_jmp sc.sim.src hi] at h
    obtain ⟨q, hq, hCfg⟩ := Option.map_eq_some_iff.mp h
    rw [← hCfg, step_jmp sc.sim.dst hat]
    exact ok.jumpStep hq (by simp [hI, defsOf]) (by simp [hI, successors, hq])
  | jnz cond l =>
    rw [hI] at hi hat
    rw [step_jnz sc.sim.src hi] at h
    rw [step_jnz sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf])]
    exact ok.condBranch ⟨l, h, by rw [hI]⟩
  | jcmp cmp lhs rhs l =>
    rw [hI] at hi hat
    rw [step_jcmp sc.sim.src hi] at h
    rw [step_jcmp sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf]),
      ok.usesOp (by simp [hI, usesOf])]
    exact ok.condBranch ⟨l, h, by rw [hI]⟩
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- A step of the old function over a kept `store` or `storeIdx` instruction is one step of the new
function. -/
private theorem alloc_step_store (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .store .. | .storeIdx .. => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have hat := ok.atFiltered
  have h := ok.stepped
  have m := ok.matched
  cases hI : sc.instr with
  | store _ addr _ src =>
    rw [hI] at hi hat
    rw [step_store sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, hs, hCfg⟩ := h
    rw [← hCfg, step_store sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf]),
      ok.usesOp (by simp [hI, usesOf]), m.mem, hs]
    dsimp only [Option.map_some]
    rw [m.cost]
    exact ok.keepStep (by simp [hI, defsOf]) (by simp [hI, successors])
  | storeIdx _ base idx _ _ src =>
    rw [hI] at hi hat
    rw [step_storeIdx sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, hs, hCfg⟩ := h
    rw [← hCfg, step_storeIdx sc.sim.dst hat, ok.usesOp (by simp [hI, usesOf]),
      ok.usesOp (by simp [hI, usesOf]), ok.usesOp (by simp [hI, usesOf]), m.mem, hs]
    dsimp only [Option.map_some]
    rw [m.cost]
    exact ok.keepStep (by simp [hI, defsOf]) (by simp [hI, successors])
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- A step of the old function over a kept `label`, `tick`, or `ret` instruction is one step of
the new function. -/
private theorem alloc_step_misc (sc : StepCase M width) (ok : KeptStepOk sc)
    (hKind :
      match sc.instr with
      | .label _ | .tick _ | .ret _ => True
      | _ => False) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  have hi := ok.atOld
  have hat := ok.atFiltered
  have h := ok.stepped
  have m := ok.matched
  cases hI : sc.instr with
  | label _ =>
    rw [hI] at hi hat
    rw [step_label sc.sim.src hi] at h
    rw [← Option.some.inj h, step_label sc.sim.dst hat]
    dsimp only [State.next]
    rw [m.mem, m.cost]
    exact ok.keepStep (by simp [hI, defsOf]) (by simp [hI, successors])
  | tick n =>
    rw [hI] at hi hat
    rw [step_tick sc.sim.src hi] at h
    rw [← Option.some.inj h, step_tick sc.sim.dst hat]
    rw [m.mem, m.cost]
    exact ok.keepStep (by simp [hI, defsOf]) (by simp [hI, successors])
  | ret vals =>
    rw [hI] at hi hat
    rw [step_ret sc.sim.src hi] at h
    rw [← Option.some.inj h, step_ret sc.sim.dst hat, ok.usesOps (by simp [hI, usesOf])]
    exact ⟨_, rfl, by simp only [ConfigMatches, m.mem, m.world, m.cost]⟩
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- A step of the old function over a kept instruction is one step of the new function. -/
private theorem alloc_step_kept (sc : StepCase M width) (ok : StepCaseOk sc)
    (he : sc.sim.alloc.code[sc.state.pc]? = some (some (renameInstr sc.sim.alloc.loc sc.instr))) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr ok.atOld
  rw [he] at he'
  cases he'
  have kept : KeptStepOk sc := { toStepCaseOk := ok, atEntry := he, chk }
  cases hI : sc.instr with
  | mov d src
  | bin d op lhs rhs
  | frameAddr d off =>
    exact
      alloc_step_arith sc kept
        (by
          rw [hI]
          trivial)
  | load d w addr off
  | loadIdx d w base idx scale off =>
    exact
      alloc_step_load sc kept
        (by
          rw [hI]
          trivial)
  | store w addr off src
  | storeIdx w base idx scale off src =>
    exact
      alloc_step_store sc kept
        (by
          rw [hI]
          trivial)
  | call sym args dsts cCall =>
    exact
      alloc_step_call sc kept
        (by
          rw [hI]
          trivial)
  | syscall args dst =>
    exact
      alloc_step_syscall sc kept
        (by
          rw [hI]
          trivial)
  | jmp l
  | jnz cond l
  | jcmp cmp lhs rhs l =>
    exact
      alloc_step_jump sc kept
        (by
          rw [hI]
          trivial)
  | label _
  | tick _
  | ret _ =>
    exact
      alloc_step_misc sc kept
        (by
          rw [hI]
          trivial)

/-- Outcome of matching a source configuration in the allocated function's code. This is proof-only
evidence. -/
private structure SimStepsOut (sim : CheckedSim M width) (tstate : State M width)
    (config : Config Nat width) (steps' : Nat) (config' : Config M width) : Prop where
  /-- the allocated code reaches `config'` in `steps'` steps -/
  ran : runSteps sim.dst (sim.alloc.code.filterMap id) steps' (.running tstate) = some config'
  /-- `config'` matches `config` under `sim.alloc` -/
  matched : ConfigMatches sim.alloc config config'

/-- Bundled-outcome version of `runSteps_sim`. -/
private theorem runSteps_sim_out (sim : CheckedSim M width) {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (ran : ∃ steps, runSteps sim.src sim.fn.code steps (.running state) = some config) :
    ∃ steps' config', SimStepsOut sim tstate config steps' config' := by
  obtain ⟨steps, h⟩ := ran
  induction steps generalizing state tstate with
  | zero =>
    cases h
    exact ⟨0, _, rfl, m⟩
  | succ steps ih =>
    simp only [runSteps] at h
    cases hs : step sim.src sim.fn.code state with
    | none =>
      rw [hs] at h
      cases h
    | some config₁ =>
      rw [hs] at h
      have hOne : ∃ k c', SimStepsOut sim tstate config₁ k c' := by
        cases hi : sim.fn.code[state.pc]? with
        | none =>
          rw [step_none sim.src hi] at hs
          cases hs
        | some instr =>
          obtain ⟨entry, he, chk⟩ := sim.checked.at_ state.pc instr hi
          let sc : StepCase M width := { sim, instr, state, tstate, config := config₁ }
          have scOk : StepCaseOk sc := { matched := m, atOld := hi, stepped := hs }
          cases entry with
          | none => exact ⟨0, _, rfl, alloc_step_drop sc scOk he⟩
          | some _ =>
            obtain ⟨rfl, -⟩ := chk.entryOk
            obtain ⟨c', hs', hm⟩ := alloc_step_kept sc scOk he
            have hRunOne :
              runSteps sim.dst (sim.alloc.code.filterMap id) 1 (.running tstate) = some c' := by
              rw [runSteps_one]
              exact hs'
            exact ⟨1, c', hRunOne, hm⟩
      obtain ⟨k, c', hStep⟩ := hOne
      cases config₁ with
      | returned _ =>
        simp only [runSteps_returned, Option.some.injEq] at h
        rw [← h]
        exact ⟨k, _, hStep.ran, hStep.matched⟩
      | running _ =>
        cases c' with
        | returned _ => cases hStep.matched
        | running _ =>
          obtain ⟨k', c'', hTail⟩ := ih hStep.matched h
          have hAdd :
            runSteps sim.dst (sim.alloc.code.filterMap id) (k + k') (.running tstate) =
              some c'' := by
            rw [runSteps_add, hStep.ran]
            exact hTail.ran
          exact ⟨k + k', c'', hAdd, hTail.matched⟩

/-- Every run of the old function from a state corresponds to a run of the new function from a
matching state, which reaches a matching configuration. Each step of the old function is no step
or one step of the new one, by `alloc_step_drop` and `alloc_step_kept`. -/
public theorem runSteps_sim (sim : CheckedSim M width) {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (ran : ∃ steps, runSteps sim.src sim.fn.code steps (.running state) = some config) :
    ∃ steps' config',
      runSteps sim.dst (sim.alloc.code.filterMap id) steps' (.running tstate) = some config' ∧
        ConfigMatches sim.alloc config config' := by
  obtain ⟨steps', config', out⟩ := runSteps_sim_out sim m ran
  exact ⟨steps', config', out.ran, out.matched⟩

/-- The entries of the old and the new function match: the parameters' locations hold the
arguments, and every slot live at the entry is a parameter. -/
private theorem entry_matches (sim : CheckedSim M width) (call : CallInputs width)
    {state : State Nat width}
    (h : sim.fn.entry sim.src call.args call.mem call.world = some state) :
    ∃ tstate,
      (sim.alloc.apply sim.fn).entry sim.dst call.args call.mem call.world = some tstate ∧
        Matches sim.alloc state tstate := by
  simp only [Fn.entry] at h
  cases entered : enterFrame call.mem sim.src.dataAddr sim.fn.dataBytes with
  | none => simp [entered] at h
  | some entryMem =>
    simp only [entered, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨vals, hset, rfl⟩ := h
    have hLen : (sim.fn.params.map sim.alloc.loc).length = call.args.length := by
      rw [List.length_map]
      exact setVals_length hset
    obtain ⟨tvals, htset⟩ :=
      setVals_isSome (sim.dst.junk 0) (sim.fn.params.map sim.alloc.loc) call.args hLen
    let pair : SetValsPair Nat M width :=
      { rename := sim.alloc.loc, srcVals := sim.src.junk 0, srcVals' := vals,
        dstVals := sim.dst.junk 0, dstVals' := tvals, dsts := sim.fn.params, values := call.args }
    exact
      ⟨{ pc := 0, vals := tvals, mem := entryMem, world := call.world, cost := 0, calls := 0 }, by
        simp only [Fn.entry, Allocation.apply, sim.agree.dataAddr, entered, Option.bind_some, htset,
          Option.map_some],
        ⟨keptBefore_zero sim.alloc.code, rfl, rfl, rfl, rfl, fun x hx =>
          setVals_map pair ⟨hset, htset, sim.checked.paramsDistinct⟩ (sim.checked.entryLive x hx)⟩⟩

/-- Two settings that agree for an allocation whose calls destroy the locations `clobbers` marks.
This is a mix: `src` and `dst` are data, and `agree` is proof-only evidence. -/
public structure AgreeingSettings (clobbers : M → Bool) (width : Nat) where
  /-- the setting the old function runs under -/
  src : Setting Nat width
  /-- the setting the new function runs under -/
  dst : Setting M width
  /-- the two settings agree -/
  agree : SettingsAgree clobbers src dst

/-- An allocation that `checkAlloc` accepted, and the function it gave. This is a mix: `clobbers`,
`fn`, `alloc` and `result` are data, and `ok` is the checker's success. -/
public structure AllocAccepted (M : Type) [DecidableEq M] [Inhabited M] where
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

/-- Outcome of matching a whole-function run of `accepted.fn` in `accepted.result`. This is
proof-only evidence. -/
private structure FnSimOut (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width)
    (config : Config Nat width) (steps' : Nat) (config' : Config M width) : Prop where
  /-- the allocated function reaches `config'` in `steps'` steps -/
  ran : accepted.result.run settings.dst call.args call.mem call.world steps' = some config'
  /-- `config'` matches `config` under `accepted.alloc` -/
  matched : ConfigMatches accepted.alloc config config'

/-- Bundled-outcome version of `AllocCheck.run_sim`. -/
private theorem run_sim_out (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width)
    {config : Config Nat width}
    (ran :
      ∃ steps, accepted.fn.run settings.src call.args call.mem call.world steps = some config) :
    ∃ steps' config', FnSimOut accepted settings call config steps' config' := by
  obtain ⟨steps, h⟩ := ran
  obtain ⟨checked, hres⟩ := checkAlloc_ok accepted.ok
  simp only [Fn.run] at h
  cases hentry : accepted.fn.entry settings.src call.args call.mem call.world with
  | none => simp [hentry] at h
  | some state =>
    simp only [hentry, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨inner, hrun, rfl⟩ := h
    obtain ⟨tstate, htentry, m⟩ :=
      entry_matches ⟨_, _, _, _, _, checked, settings.agree⟩ call hentry
    obtain ⟨steps', config', hSim⟩ := runSteps_sim_out _ m ⟨steps, hrun⟩
    have hResRun :
      accepted.result.run settings.dst call.args call.mem call.world steps' =
        some (config'.leave settings.src.dataAddr accepted.fn.dataBytes) := by
      rw [hres]
      simp only [Fn.run, htentry, Option.bind_some, settings.agree.dataAddr]
      exact congrArg (Option.map _) hSim.ran
    refine ⟨steps', config'.leave settings.src.dataAddr accepted.fn.dataBytes, hResRun, ?_⟩
    cases inner with
    | running _ =>
      cases config' with
      | running _ => exact hSim.matched
      | returned _ => exact False.elim hSim.matched
    | returned _ =>
      cases config' with
      | running _ => exact False.elim hSim.matched
      | returned _ =>
        have hm := hSim.matched
        simp only [ConfigMatches, Config.leave] at hm ⊢
        cases hm
        rfl

/-- When `checkAlloc` accepts an allocation of `fn` and gives `fn'`, every run of `fn` for any
number of steps corresponds to a run of `fn'` on the same call that reaches a matching
configuration, for every pair of settings that agree as `SettingsAgree` says. -/
public theorem AllocCheck.run_sim (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width) :
    ∀ config : Config Nat width,
      (∃ steps, accepted.fn.run settings.src call.args call.mem call.world steps = some config) →
        ∃ steps' config',
          accepted.result.run settings.dst call.args call.mem call.world steps' = some config' ∧
            ConfigMatches accepted.alloc config config' := by
  intro config ran
  obtain ⟨steps', config', out⟩ := run_sim_out accepted settings call ran
  exact ⟨steps', config', out.ran, out.matched⟩

/-- When `checkAlloc` accepts an allocation of `fn` and gives `fn'`, whatever `fn` returns under
`src`, `fn'` returns under `dst`, for settings that agree, by `AllocCheck.run_sim`. -/
public theorem AllocCheck.sound (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width) :
    ∀ out : Returned width,
      accepted.fn.Runs settings.src call.args call.mem call.world out →
        accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out ⟨⟨steps, hrun⟩, hlen⟩
  obtain ⟨steps', config', hSim⟩ := run_sim_out accepted settings call ⟨steps, hrun⟩
  cases config' with
  | running _ => cases hSim.matched
  | returned out' =>
    have hrun' := hSim.ran
    rw [show out' = out from hSim.matched] at hrun'
    exact
      ⟨⟨steps', hrun'⟩, by simpa only [(checkAlloc_ok accepted.ok).2, Allocation.apply] using hlen⟩

end Millipede.Backend
