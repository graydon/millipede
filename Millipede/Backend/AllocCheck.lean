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
@[expose] public def renameOperand (loc : Nat → M) : Operand Nat → Operand M
  | .loc x => .loc (loc x)
  | .imm value => .imm value

/-- An instruction with every slot replaced by the slot's location. -/
@[expose] public def renameInstr (loc : Nat → M) : Instr Nat → Instr M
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
@[expose] public def Allocation.loc (alloc : Allocation M) (slot : Nat) : M :=
  alloc.locs.getD slot default

/-- The function the allocation makes of `fn`. -/
@[expose] public def Allocation.apply (alloc : Allocation M) (fn : Fn Nat) : Fn M where
  name := fn.name
  params := fn.params.map alloc.loc
  results := fn.results
  dataBytes := fn.dataBytes
  stackSlots := alloc.stackSlots
  code := alloc.code.filterMap id
  hiddenResult := fn.hiddenResult
  hiddenCalls := fn.hiddenCalls

/-- The slots live before the instruction at `pc`. -/
@[expose] public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

/-- The slots live after the instruction `instr` at `pc`: those live before its successors. -/
@[expose] public def liveAfter (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat) (instr : Instr Nat) :
    List Nat :=
  (successors code pc instr).flatMap (liveAt live)

/-! ## The checker -/

/-- Whether the locations of the slots `instr` writes are free of the other slots live after it,
`out`, and whether every slot live across a call is at a location the call keeps. A move may
share the location of its source. -/
@[expose] public def keptOk (loc : Nat → M) (clobbers : M → Bool) (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst src => out.all fun x => x == dst || src == .loc x || loc x != loc dst
  | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ | .syscall _ dst =>
    out.all fun x => x == dst || loc x != loc dst
  | .call _ _ dsts _ =>
    decide (dsts.map loc).Nodup &&
      out.all fun x => dsts.contains x || (!(dsts.map loc).contains (loc x) && !clobbers (loc x))
  | .store .. | .storeIdx .. | .label _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => true

/-- Whether the allocation may drop `instr`: a definition dead in `out`, or a move in place. -/
@[expose] public def droppable (loc : Nat → M) (instr : Instr Nat) (out : List Nat) : Bool :=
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
@[expose] public def checkEntry (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (out : List Nat) :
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
@[expose] public def checkAt (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) :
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
@[expose] public def checkCode (ctx : CheckCtx M) :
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
@[expose] public def checkAlloc (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) : Except String (Fn M) :=
  do
  if !(liveAt alloc.live 0).all fn.params.contains then
    throw s!"{fn.name} reads a slot before writing it"
  if !decide (fn.params.map alloc.loc).Nodup then
    throw s!"two parameters of {fn.name} share a location"
  checkCode (alloc.checkCtx clobbers fn) 0 fn.code alloc.code
  return alloc.apply fn

/-! ## What the checker establishes -/

/-- What the checker establishes of `instr` at `pc` and its entry. This is proof-only evidence. -/
public structure CheckedAt (ctx : CheckCtx M) (pc : Nat) (instr : Instr Nat) (entry : Option (Instr M)) :
    Prop where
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
private theorem checkAt_ok {ctx : CheckCtx M} {pc : Nat} {instr : Instr Nat} {entry : Option (Instr M)}
    (ok : checkAt ctx pc instr entry = .ok ()) : CheckedAt ctx pc instr entry := by
  simp only [checkAt] at ok
  (split at ok; · cases ok); (split at ok; · cases ok); rename_i u c
  simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at c
  refine ⟨?_, c, by
    cases entry <;> simp only [checkEntry] at ok <;> split at ok <;> (try split at ok) <;>
      first | (cases ok; done) | (rename_i h; exact h) | exact ⟨‹_›, ‹_›⟩⟩
  by_cases h : (usesOf instr).all (liveAt ctx.live pc).contains = true
  · exact .inl fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at u
    have h' := Classical.not_not.mp fun hf => u ⟨Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr hf⟩
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
      Bool.not_eq_true'] at h'
    exact .inr ⟨h'.1, fun d hd hm => Bool.false_ne_true ((h'.2 d hd).symm.trans (List.contains_iff_mem.mpr hm))⟩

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
    cases h1 : checkAt ctx pc instr entry <;> simp only [h1] at ok; · cases ok
    obtain ⟨len, later⟩ := checkCode_ok ok
    exact ⟨congrArg Nat.succ len, fun
      | 0, _, rfl => ⟨entry, rfl, checkAt_ok h1⟩
      | i + 1, _, hi => Nat.add_right_comm pc i 1 ▸ later i _ hi⟩

/-- What `checkAlloc` establishes about the whole function. This is proof-only evidence. -/
public structure AllocChecked (clobbers : M → Bool) (fn : Fn Nat) (alloc : Allocation M) : Prop where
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
private theorem checkAlloc_ok {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M} {fn' : Fn M}
    (ok : checkAlloc clobbers fn alloc = .ok fn') :
    AllocChecked clobbers fn alloc ∧ fn' = alloc.apply fn := by
  simp only [checkAlloc, bind, Except.bind, pure, Except.pure] at ok
  (split at ok; · cases ok); rename_i entryLive
  (split at ok; · cases ok); rename_i distinct
  (split at ok; · cases ok); rename_i hcode
  obtain ⟨len, at_⟩ := checkCode_ok hcode; cases ok
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at entryLive distinct
  exact ⟨⟨entryLive, distinct, len, fun pc instr h =>
    (at_ pc instr h).imp fun _ ⟨he, hc⟩ => ⟨he, Nat.zero_add pc ▸ hc⟩⟩, rfl⟩

/-! ## Positions in the new code -/

/-- The index in `entries.filterMap id` of the entry at `pc`: the kept entries before it. -/
@[expose] public def keptBefore {α : Type} (entries : List (Option α)) (pc : Nat) : Nat :=
  ((entries.take pc).filterMap id).length

private theorem keptBefore_get {α : Type} {entries : List (Option α)} {pc : Nat} {a : α}
    (h : entries[pc]? = some (some a)) : (entries.filterMap id)[keptBefore entries pc]? = some a :=
  match entries, pc, h with
  | some _ :: _, 0, rfl => rfl
  | none :: es, pc + 1, h => by
    simp only [keptBefore, List.take_succ_cons,
      List.filterMap_cons_none (rfl : id (none : Option α) = none)];
    exact keptBefore_get (entries := es) h
  | some _ :: es, pc + 1, h => by
    simp only [keptBefore, List.take_succ_cons, List.filterMap_cons_some (f := id) rfl,
      List.length_cons, List.getElem?_cons_succ];
    exact keptBefore_get (entries := es) h

private theorem keptBefore_succ {α : Type} {entries : List (Option α)} {pc : Nat} {e : Option α}
    (h : entries[pc]? = some e) :
    keptBefore entries (pc + 1) = keptBefore entries pc + (if e.isSome then 1 else 0) := by
  simp only [keptBefore, List.take_add_one, h, Option.toList_some, List.filterMap_append,
    List.length_append];
  cases e <;> rfl

@[simp]
public theorem keptBefore_zero {α : Type} (entries : List (Option α)) : keptBefore entries 0 = 0 :=
  rfl

/-- A label of the new code is at the old label's kept entry, when entries keep the old labels. -/
private theorem findLabel_filterMap {L M : Type} {code : List (Instr L)} {entries : List (Option (Instr M))}
    (labels : entries.map (·.bind labelOf) = code.map labelOf) (l : Nat) :
    findLabel (entries.filterMap id) l = (findLabel code l).map (keptBefore entries) :=
  match code, entries with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by cases labels
  | _ :: _, none :: _ => by
    simp only [List.map_cons, List.cons.injEq, Option.bind_none] at labels
    rw [List.filterMap_cons_none (rfl : id (none : Option (Instr M)) = none),
      findLabel_filterMap labels.2, findLabel_cons, ← labels.1]
    split <;> first | cases ‹_› | (simp only [Option.map_map]; rfl)
  | _ :: _, some _ :: _ => by
    simp only [List.map_cons, List.cons.injEq, Option.bind_some] at labels
    rw [List.filterMap_cons_some (f := id) rfl, findLabel_cons, findLabel_cons, labels.1,
      findLabel_filterMap labels.2]
    split <;> first | rfl | (rw [Option.map_map, Option.map_map]; rfl)

/-! ## The simulation -/

variable {width : Nat}

/-- Two settings agree for an allocation: the setting `dst` of the new function has the oracle,
system calls, calls and data block of the setting `src` of the old one, no call destroys a slot
of the old function, and a call destroys in the new function only locations that `clobbers`
marks. Junk words are free on both sides. This is proof-only evidence. -/
public structure SettingsAgree (clobbers : M → Bool) (src : Setting Nat width) (dst : Setting M width) :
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
  simp only [Operand.evalList, List.map_map];
  exact
    List.map_congr_left fun _ ho =>
      eval_rename fun _ hx => agree _ (List.mem_flatMap.mpr ⟨_, ho, hx⟩)

/-- The slots live before a successor are live after the instruction. -/
private theorem liveAt_succ_sub {code : List (Instr Nat)} {live : List (List Nat)} {pc q : Nat}
    {instr : Instr Nat} (hq : q ∈ successors code pc instr) :
    ∀ x ∈ liveAt live q, x ∈ liveAfter code live pc instr := fun _ hx =>
  List.mem_flatMap.mpr ⟨q, hq, hx⟩

omit [DecidableEq M] [Inhabited M] in
/-- After a definition of `d` that the allocation drops, the live slots keep their words. -/
private theorem vals_drop {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {inn out : List Nat} {d : Nat} {value : Word width} (agree : ∀ x ∈ inn, vals' (loc x) = vals x)
    (closed : ∀ x ∈ out, x ∈ [d] ∨ x ∈ inn) (dead : d ∉ out) :
    ∀ x ∈ out, vals' (loc x) = setVal vals d value x := fun x hx => by
  have hne : x ≠ d := fun e => dead (e ▸ hx); simp only [setVal, hne, ite_false]
  exact agree x ((closed x hx).resolve_left (mt List.mem_singleton.mp hne))

omit [Inhabited M] in
/-- After a definition of `d` that the allocation keeps, every live slot's location holds the slot's
word, when no other live slot shares `d`'s location or the one that does holds the defined word. -/
private theorem vals_def {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {inn out : List Nat} {d : Nat} {value : Word width} (agree : ∀ x ∈ inn, vals' (loc x) = vals x)
    (closed : ∀ x ∈ out, x ∈ [d] ∨ x ∈ inn)
    (keep : ∀ x ∈ out, x ≠ d → loc x ≠ loc d ∨ value = vals x) :
    ∀ x ∈ out, setVal vals' (loc d) value (loc x) = setVal vals d value x := fun x hx => by
  by_cases hxd : x = d; · subst hxd; simp only [setVal, ↓reduceIte]
  simp only [setVal, hxd, ite_false]; split
  · exact (keep x hx hxd).elim (absurd ‹_›) id
  · exact agree x ((closed x hx).resolve_left (mt List.mem_singleton.mp hxd))

/-- Running one step from a running configuration is `step`. -/
private theorem runSteps_one {L : Type} [DecidableEq L] (setting : Setting L width) (code : List (Instr L))
    (state : State L width) :
    runSteps setting code 1 (.running state) = step setting code state := by
  simp only [runSteps]; cases step setting code state <;> rfl

/-- `setVals` of one destination succeeds exactly on one value. -/
private theorem setVals_single {L : Type} [DecidableEq L] {vals vals' : L → Word width} {d : L}
    {values : List (Word width)} (h : setVals vals [d] values = some vals') :
    ∃ value, values = [value] ∧ vals' = setVal vals d value :=
  match values, h with
  | [value], h =>
    ⟨value, rfl, by
      simp only [setVals, Option.some.injEq] at h; exact h.symm⟩

/-- `setVals` succeeds only on lists of the same length. -/
private theorem setVals_length {L : Type} [DecidableEq L] {vals vals' : L → Word width} {dsts : List L}
    {values : List (Word width)} (h : setVals vals dsts values = some vals') :
    dsts.length = values.length :=
  match dsts, values with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by cases h
  | _ :: _, _ :: _ => by
    simp only [setVals] at h; exact congrArg Nat.succ (setVals_length h)

/-- The kept entries keep exactly the old code's labels, since a dropped entry is a definition. -/
public theorem AllocChecked.labels {clobbers : M → Bool} {fn : Fn Nat} {alloc : Allocation M}
    (checked : AllocChecked clobbers fn alloc) :
    alloc.code.map (·.bind labelOf) = fn.code.map labelOf :=
  List.ext_getElem? fun n => by
    simp only [List.getElem?_map]
    cases h : fn.code[n]? with
    | none => simp only [Option.map_none, List.getElem?_eq_none (checked.length ▸ List.getElem?_eq_none_iff.mp h)]
    | some instr =>
      obtain ⟨entry, he, chk⟩ := checked.at_ n instr h; rw [he]
      cases entry with
      | some _ => simp only [chk.entryOk.1, Option.map_some, Option.bind_some, labelOf_renameInstr]
      | none => cases instr <;> first | rfl | exact absurd chk.entryOk Bool.false_ne_true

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
    {tstate tstate' : State M width} {j : Instr M} (m : Matches alloc state tstate)
    (he : alloc.code[state.pc]? = some (some j))
    (next : StepsToNext alloc state state' tstate tstate') : Matches alloc state' tstate' :=
  ⟨by
    rw [next.newPc, next.oldPc, m.pc, keptBefore_succ he]; rfl, next.mem, next.world, next.cost,
    next.calls, next.oldPc ▸ next.vals⟩

omit [Inhabited M] in
/-- A kept instruction that defines one slot `d` leaves every other slot live after it at a
location other than `d`'s, unless the instruction is a move from that slot. -/
private theorem keptOk_def {loc : Nat → M} {clobbers : M → Bool} {instr : Instr Nat} {out : List Nat}
    {d y : Nat} (keep : keptOk loc clobbers instr out = true) (defs : defsOf instr = [d])
    (hy : y ∈ out) (hyd : y ≠ d) : loc y ≠ loc d ∨ instr = .mov d (.loc y) := by
  cases instr <;> cases defs
  · have h := List.all_eq_true.mp keep y hy;
    simp only [Bool.or_eq_true, beq_iff_eq, hyd, false_or, bne_iff_ne] at h;
    exact h.elim (fun e => .inr (e ▸ rfl)) .inl
  all_goals
    first
    |
      (have h := List.all_eq_true.mp keep y hy;
       simp only [Bool.or_eq_true, beq_iff_eq, hyd, false_or, bne_iff_ne] at h; exact .inl h)
    | ( simp only [keptOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          List.contains_iff_mem] at keep
        exact
          (keep.2 y hy).elim (fun h => absurd (List.mem_singleton.mp h) hyd) fun h =>
            .inl fun he => by
              rw [he,
                List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_singleton_self d))] at h;
              cases h.1)

omit [Inhabited M] in
private theorem droppable_succ {loc : Nat → M} {instr : Instr Nat} {out : List Nat}
    (h : droppable loc instr out = true) {code : List (Instr Nat)} {pc : Nat} :
    pc + 1 ∈ successors code pc instr := by
  cases instr <;>
    first
    | cases h
    | exact List.mem_singleton_self _

/-- A step of the old function over a dropped instruction is no step of the new function. -/
private theorem alloc_step_drop (sim : CheckedSim M width) {instr : Instr Nat} {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (hi : sim.fn.code[state.pc]? = some instr) (he : sim.alloc.code[state.pc]? = some none)
    (h : step sim.src sim.fn.code state = some config) :
    ConfigMatches sim.alloc config (.running tstate) := by
  obtain ⟨entry, he', chk⟩ := sim.checked.at_ state.pc instr hi; rw [he] at he'; cases he'
  have drop := chk.entryOk
  have dropCfg {vals'}
    (hv : ∀ x ∈ liveAfter sim.fn.code sim.alloc.live state.pc instr, tstate.vals (sim.alloc.loc x) = vals' x) :
    ConfigMatches sim.alloc (state.next vals') (.running tstate) :=
    ⟨by rw [m.pc, keptBefore_succ he]; rfl, m.mem, m.world, m.cost, m.calls,
      fun x hx => hv x (liveAt_succ_sub (droppable_succ drop) x hx)⟩
  have dead {d v} (defs : defsOf instr = [d])
    (nl : !((liveAfter sim.fn.code sim.alloc.live state.pc instr).contains d) = true) :=
    dropCfg (vals_drop m.vals (defs ▸ chk.closed) (value := v) fun hm => by
      rw [List.contains_iff_mem.mpr hm] at nl; cases nl)
  cases instr with
  | mov d source =>
    rw [step_mov sim.src hi] at h; cases h
    cases source with
    | imm => exact dead rfl drop
    | loc y =>
      simp only [droppable, Bool.or_eq_true, beq_iff_eq] at drop
      refine drop.elim (fun same => dropCfg fun x hx => ?_) (dead rfl)
      by_cases hxd : x = d
      · subst hxd; have used := chk.uses.resolve_right fun ⟨_, dd⟩ => dd x (List.mem_singleton_self _) hx
        rw [same, m.vals y (used y (List.mem_singleton_self _))]; simp only [setVal, Operand.eval, ↓reduceIte]
      · simp only [setVal, hxd, ite_false]; exact m.vals x ((chk.closed x hx).resolve_left (mt List.mem_singleton.mp hxd))
  | bin _ _ _ _ | frameAddr _ _ | load _ _ _ _ | loadIdx _ _ _ _ _ _ =>
    first
      | (rw [step_bin sim.src hi] at h; cases h)
      | (rw [step_frameAddr sim.src hi] at h; cases h)
      | (rw [step_load sim.src hi, Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h)
      | (rw [step_loadIdx sim.src hi, Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h)
    exact dead rfl drop
  | _ => cases drop

/-- A step of the old function over a kept `call` is one step of the new function. -/
private theorem alloc_step_call (sim : CheckedSim M width) {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} {sym : String}
    {args : List (Operand Nat)} {dsts : List Nat} {cCall : Bool}
    (m : Matches sim.alloc state tstate) (hi : sim.fn.code[state.pc]? = some (.call sym args dsts cCall))
    (he : sim.alloc.code[state.pc]? = some (some (renameInstr sim.alloc.loc (.call sym args dsts cCall))))
    (hat : (sim.alloc.code.filterMap id)[tstate.pc]? =
      some (renameInstr sim.alloc.loc (.call sym args dsts cCall)))
    (chk : CheckedAt (sim.alloc.checkCtx sim.clobbers sim.fn) state.pc (.call sym args dsts cCall)
      (some (renameInstr sim.alloc.loc (.call sym args dsts cCall))))
    (uses : Operand.evalList tstate.vals (args.map (renameOperand sim.alloc.loc)) =
      Operand.evalList state.vals args)
    (h : step sim.src sim.fn.code state = some config) :
    ∃ config',
      step sim.dst (sim.alloc.code.filterMap id) tstate = some config' ∧
        ConfigMatches sim.alloc config config' := by
  have keep := chk.entryOk.2
  simp only [step_call sim.src hi, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨out, hc, vals', hset, rfl⟩ := h
  simp only [sim.agree.srcKeeps, Bool.false_eq_true, ↓reduceIte] at hset
  simp only [keptOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true] at keep
  obtain ⟨tvals', htset⟩ :=
    setVals_isSome
      (fun l => if sim.dst.clobbered l = true then sim.dst.junk (tstate.calls + 1) l else tstate.vals l)
      (dsts.map sim.alloc.loc) out.results (by simp only [List.length_map, setVals_length hset])
  rw [step_call sim.dst hat, uses, sim.agree.calls, m.world, m.mem, hc]
  simp only [Option.bind_some, htset, Option.map_some]
  refine ⟨_, rfl, matches_next m he ⟨rfl, rfl, rfl, rfl, m.cost, congrArg (· + 1) m.calls, fun x hx => ?_⟩⟩
  have hout := liveAt_succ_sub (code := sim.fn.code) (live := sim.alloc.live) (pc := state.pc)
    (q := state.pc + 1) (instr := (.call sym args dsts cCall)) (List.mem_singleton_self _) x hx
  by_cases hd : x ∈ dsts
  · exact setVals_map sim.alloc.loc hset htset keep.1 hd
  obtain ⟨notImg, keptLoc⟩ := (keep.2 x hout).resolve_left hd
  have nc : sim.dst.clobbered (sim.alloc.loc x) = false :=
    Bool.eq_false_iff.mpr fun hc => Bool.false_ne_true (keptLoc.symm.trans (sim.agree.dstClobbers _ hc))
  dsimp only
  rw [setVals_other htset (mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp notImg)),
    setVals_other hset hd, nc]
  exact m.vals x ((chk.closed x hout).resolve_left hd)

/-- A step of the old function over a kept instruction is one step of the new function. -/
private theorem alloc_step_kept (sim : CheckedSim M width) {instr : Instr Nat} {state : State Nat width}
    {tstate : State M width} {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (hi : sim.fn.code[state.pc]? = some instr)
    (he : sim.alloc.code[state.pc]? = some (some (renameInstr sim.alloc.loc instr)))
    (h : step sim.src sim.fn.code state = some config) :
    ∃ config',
      step sim.dst (sim.alloc.code.filterMap id) tstate = some config' ∧
        ConfigMatches sim.alloc config config' := by
  obtain ⟨entry, he', chk⟩ := sim.checked.at_ state.pc instr hi; rw [he] at he'; cases he'
  have keep := chk.entryOk.2
  have hat : (sim.alloc.code.filterMap id)[tstate.pc]? = some (renameInstr sim.alloc.loc instr) :=
    m.pc ▸ keptBefore_get he
  have ul := chk.uses.resolve_right fun ⟨e, _⟩ => by cases e
  have usesOp {op} (h : operandLocs op ⊆ usesOf instr) :=
    eval_rename fun y hy => m.vals y (ul y (h hy))
  have usesOps {ops : List (Operand Nat)} (h : ops.flatMap operandLocs ⊆ usesOf instr) :=
    evalList_rename fun y hy => m.vals y (ul y (h hy))
  have next := liveAt_succ_sub (code := sim.fn.code) (live := sim.alloc.live) (pc := state.pc)
    (q := state.pc + 1) (instr := instr)
  have define d value (defs : defsOf instr = [d])
    (hs : (state.pc + 1) ∈ successors sim.fn.code state.pc instr)
    (movV : ∀ y, instr = .mov d (.loc y) → value = state.vals y) :
    ∃ c',
      some (tstate.next (setVal tstate.vals (sim.alloc.loc d) value)) = some c' ∧
        ConfigMatches sim.alloc (state.next (setVal state.vals d value)) c' :=
    ⟨_, rfl, matches_next m he ⟨rfl, rfl, m.mem, m.world, m.cost, m.calls, fun x hx =>
      vals_def m.vals (defs ▸ chk.closed)
        (fun y hy hyd => (keptOk_def keep defs hy hyd).imp_right (movV y)) x (next hs x hx)⟩⟩
  have jump l q (hq : findLabel sim.fn.code l = some q) (nd : defsOf instr = [])
    (hs : q ∈ successors sim.fn.code state.pc instr) :
    ∃ c',
      tstate.jump (sim.alloc.code.filterMap id) l = some c' ∧
        ConfigMatches sim.alloc (.running { state with pc := q }) c' :=
    ⟨.running { tstate with pc := keptBefore sim.alloc.code q },
      by simp only [State.jump, findLabel_filterMap sim.checked.labels, hq, Option.map_some],
      ⟨rfl, m.mem, m.world, m.cost, m.calls, fun x hx =>
        m.vals x ((nd ▸ chk.closed x (liveAt_succ_sub hs x hx)).resolve_left List.not_mem_nil)⟩⟩
  have keepStep {mem tmem cost tcost} (hm : tmem = mem) (hc : tcost = cost) (nd : defsOf instr = [])
    (hs : state.pc + 1 ∈ successors sim.fn.code state.pc instr) :
    ∃ c',
      some (Config.running { tstate with pc := tstate.pc + 1, mem := tmem, cost := tcost }) = some c' ∧
        ConfigMatches sim.alloc (.running { state with pc := state.pc + 1, mem, cost }) c' :=
    ⟨_, rfl, matches_next m he ⟨rfl, rfl, hm, m.world, hc, m.calls, fun x hx =>
      m.vals x ((nd ▸ chk.closed x (next hs x hx)).resolve_left List.not_mem_nil)⟩⟩
  cases instr with
  | mov d _ =>
    rw [step_mov sim.src hi] at h; cases h; rw [step_mov sim.dst hat, usesOp fun _ h => h]
    exact define d _ rfl (List.mem_singleton_self _) fun _ h => by cases h; rfl
  | bin d _ _ _ | frameAddr d _ | load d _ _ _ | loadIdx d _ _ _ _ _ =>
    first
    | (rw [step_bin sim.src hi] at h; cases h
       rw [step_bin sim.dst hat, usesOp fun _ => List.mem_append_left _, usesOp fun _ => List.mem_append_right _])
    | (rw [step_frameAddr sim.src hi] at h; cases h; rw [step_frameAddr sim.dst hat, sim.agree.dataAddr])
    | (rw [step_load sim.src hi, Option.map_eq_some_iff] at h; obtain ⟨_, hl, rfl⟩ := h
       rw [step_load sim.dst hat, usesOp fun _ h => h, m.mem, hl])
    | (rw [step_loadIdx sim.src hi, Option.map_eq_some_iff] at h; obtain ⟨_, hl, rfl⟩ := h
       rw [step_loadIdx sim.dst hat, usesOp fun _ => List.mem_append_left _,
         usesOp fun _ => List.mem_append_right _, m.mem, hl])
    exact define d _ rfl (List.mem_singleton_self _) fun _ h => by cases h
  | store _ _ _ _ | storeIdx _ _ _ _ _ _ =>
    first
    | (rw [step_store sim.src hi, Option.map_eq_some_iff] at h; obtain ⟨_, hs, rfl⟩ := h
       rw [step_store sim.dst hat, usesOp fun _ => List.mem_append_left _,
         usesOp fun _ => List.mem_append_right _, m.mem, hs])
    | (rw [step_storeIdx sim.src hi, Option.map_eq_some_iff] at h; obtain ⟨_, hs, rfl⟩ := h
       rw [step_storeIdx sim.dst hat,
         usesOp fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
         usesOp fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
         usesOp fun _ => List.mem_append_right _, m.mem, hs])
    exact keepStep rfl m.cost rfl (List.mem_singleton_self _)
  | call sym args dsts cCall =>
    exact alloc_step_call sim m hi he hat chk (usesOps fun _ h => h) h
  | syscall args d =>
    simp only [step_syscall sim.src hi, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨out, hp, vals', hset, rfl⟩ := h
    obtain ⟨value, hres, rfl⟩ := setVals_single hset
    rw [step_syscall sim.dst hat, usesOps fun _ h => h, sim.agree.syscalls, sim.agree.oracle, m.world, m.mem, hp]
    simp only [Option.bind_some, hres, setVals, Option.map_some]
    exact ⟨_, rfl, matches_next m he ⟨rfl, rfl, rfl, rfl, m.cost, congrArg (· + 1) m.calls, fun x hx =>
      vals_def m.vals chk.closed (fun y hy hyd => .inl ((keptOk_def keep rfl hy hyd).resolve_right (by cases ·))) x
        (next (List.mem_singleton_self _) x hx)⟩⟩
  | label l =>
    rw [step_label sim.src hi] at h; cases h; rw [step_label sim.dst hat]
    exact keepStep m.mem m.cost rfl (List.mem_singleton_self _)
  | tick n =>
    rw [step_tick sim.src hi] at h; cases h; rw [step_tick sim.dst hat]
    exact keepStep m.mem (congrArg (· + n) m.cost) rfl (List.mem_singleton_self _)
  | jmp l =>
    rw [step_jmp sim.src hi] at h; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [step_jmp sim.dst hat]; exact jump l q hq rfl (Option.mem_toList.mpr hq)
  | jnz _ _ | jcmp _ _ _ _ =>
    first
    | (rw [step_jnz sim.src hi] at h; rw [step_jnz sim.dst hat, usesOp fun _ h => h])
    | (rw [step_jcmp sim.src hi] at h
       rw [step_jcmp sim.dst hat, usesOp fun _ => List.mem_append_left _,
         usesOp fun _ => List.mem_append_right _])
    split at h
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      split <;> first | contradiction | exact jump _ q hq rfl (List.mem_cons_of_mem _ (Option.mem_toList.mpr hq))
    · cases h; split <;> first | contradiction | exact keepStep m.mem m.cost rfl List.mem_cons_self
  | ret vals =>
    rw [step_ret sim.src hi] at h; cases h; rw [step_ret sim.dst hat, usesOps fun _ h => h]
    exact ⟨_, rfl, by simp only [ConfigMatches, m.mem, m.world, m.cost]⟩

/-- Every run of the old function from a state corresponds to a run of the new function from a
matching state, which reaches a matching configuration. Each step of the old function is no step
or one step of the new one, by `alloc_step_drop` and `alloc_step_kept`. -/
public theorem runSteps_sim (sim : CheckedSim M width) {state : State Nat width} {tstate : State M width}
    {config : Config Nat width} (m : Matches sim.alloc state tstate)
    (ran : ∃ steps, runSteps sim.src sim.fn.code steps (.running state) = some config) :
    ∃ steps' config',
      runSteps sim.dst (sim.alloc.code.filterMap id) steps' (.running tstate) = some config' ∧
        ConfigMatches sim.alloc config config' := by
  obtain ⟨steps, h⟩ := ran
  induction steps generalizing state tstate with
  | zero => cases h; exact ⟨0, _, rfl, m⟩
  | succ steps ih =>
    simp only [runSteps] at h; cases hs : step sim.src sim.fn.code state; · rw [hs] at h; cases h
    rename_i config₁; rw [hs] at h
    have ⟨k, c', hrun, hm⟩ : ∃ k c',
        runSteps sim.dst (sim.alloc.code.filterMap id) k (.running tstate) = some c' ∧
          ConfigMatches sim.alloc config₁ c' := by
      cases hi : sim.fn.code[state.pc]?; · rw [step_none sim.src hi] at hs; cases hs
      rename_i instr; obtain ⟨entry, he, chk⟩ := sim.checked.at_ state.pc instr hi
      cases entry with
      | none => exact ⟨0, _, rfl, alloc_step_drop sim m hi he hs⟩
      | some _ =>
        obtain ⟨rfl, -⟩ := chk.entryOk; obtain ⟨c', hs', hm⟩ := alloc_step_kept sim m hi he hs
        exact ⟨1, c', by rw [runSteps_one]; exact hs', hm⟩
    cases config₁ with
    | returned _ => simp only [runSteps_returned, Option.some.injEq] at h; exact ⟨k, _, hrun, h ▸ hm⟩
    | running _ =>
      cases c' with
      | returned _ => cases hm
      | running _ => obtain ⟨k', c'', hrun', hm'⟩ := ih hm h; exact ⟨k + k', c'', by rw [runSteps_add, hrun]; exact hrun', hm'⟩

/-- The entries of the old and the new function match: the parameters' locations hold the
arguments, and every slot live at the entry is a parameter. -/
private theorem entry_matches (sim : CheckedSim M width) (call : CallInputs width) {state : State Nat width}
    (h : sim.fn.entry sim.src call.args call.mem call.world = some state) :
    ∃ tstate,
      (sim.alloc.apply sim.fn).entry sim.dst call.args call.mem call.world = some tstate ∧
        Matches sim.alloc state tstate := by
  simp only [Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨entryMem, entered, vals, hset, rfl⟩ := h
  obtain ⟨tvals, htset⟩ := setVals_isSome (sim.dst.junk 0) (sim.fn.params.map sim.alloc.loc) call.args
    (by rw [List.length_map]; exact setVals_length hset)
  exact ⟨{ pc := 0, vals := tvals, mem := entryMem, world := call.world, cost := 0, calls := 0 },
    by simp only [Fn.entry, Allocation.apply, sim.agree.dataAddr, entered, Option.bind_some, htset, Option.map_some],
    ⟨keptBefore_zero sim.alloc.code, rfl, rfl, rfl, rfl, fun x hx =>
      setVals_map sim.alloc.loc hset htset sim.checked.paramsDistinct (sim.checked.entryLive x hx)⟩⟩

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
  intro config ⟨steps, h⟩; obtain ⟨checked, hres⟩ := checkAlloc_ok accepted.ok;
  simp only [Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨state, hentry, inner, hrun, rfl⟩ := h;
  obtain ⟨tstate, htentry, m⟩ := entry_matches ⟨_, _, _, _, _, checked, settings.agree⟩ call hentry
  obtain ⟨steps', config', hrun', hm⟩ := runSteps_sim _ m ⟨steps, hrun⟩
  refine
    ⟨steps', config'.leave settings.src.dataAddr accepted.fn.dataBytes, by
      rw [hres]; simp only [Fn.run, htentry, Option.bind_some, settings.agree.dataAddr];
      exact congrArg (Option.map _) hrun', ?_⟩
  cases inner <;> cases config' <;> simp only [ConfigMatches, Config.leave] at hm ⊢ <;>
    first
    | exact hm
    | (cases hm; rfl)

/-- When `checkAlloc` accepts an allocation of `fn` and gives `fn'`, whatever `fn` returns under
`src`, `fn'` returns under `dst`, for settings that agree, by `AllocCheck.run_sim`. -/
public theorem AllocCheck.sound (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width) :
    ∀ out : Returned width,
      accepted.fn.Runs settings.src call.args call.mem call.world out →
        accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out ⟨⟨steps, hrun⟩, hlen⟩;
  obtain ⟨steps', config', hrun', hm⟩ := AllocCheck.run_sim accepted settings call _ ⟨steps, hrun⟩
  cases config' with
  | running _ => cases hm
  | returned out' =>
    rw [show out' = out from hm] at hrun';
    exact
      ⟨⟨steps', hrun'⟩, by simpa only [(checkAlloc_ok accepted.ok).2, Allocation.apply] using hlen⟩

end Millipede.Backend
