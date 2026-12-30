module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# The checker of register allocation

The allocator proposes an `Allocation` of a Lin function over frame slots, and `checkAlloc`
validates it one instruction at a time, so neither the allocator nor its liveness is trusted. It
asks that the slots an instruction reads are live before it, that liveness is closed under the
flow of the code, that a slot written shares its location with no other live slot but a move's
source, that a slot live across a call sits where calls keep it, and that the parameters have
distinct locations.

`AllocCheck.sound` says that when the checker accepts, the new function returns whatever the old
one returns. The proof is a forward simulation via `allocCfgDom` and `Opt.CfgFactDomain.toCfgSim`,
in which each location holds the word of every live slot assigned to it, and `AllocCheck.run_sim`
states it for whole functions.
-/

namespace Millipede.Backend

open Millipede.Lin
variable {M : Type} [DecidableEq M]

/-! ## Renaming -/

/-- An operand with its slot replaced by the slot's location. -/
public abbrev renameOperand (loc : Nat → M) : Operand Nat → Operand M :=
  Opt.renameOperand loc

/-- An instruction with every slot replaced by the slot's location. -/
public abbrev renameInstr (loc : Nat → M) : Instr Nat → Instr M :=
  Opt.renameInstr loc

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
public abbrev liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  Opt.liveAt live pc

/-- The slots live after the instruction `instr` at `pc`: those live before its successors. -/
public abbrev liveAfter (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat)
    (instr : Instr Nat) : List Nat :=
  Opt.liveAfter code live pc instr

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
  cases entry with
  | none =>
    simp only [checkAt, checkEntry, Option.isNone_none, Bool.true_and] at ok
    repeat (split at ok <;> try cases ok)
    exact ⟨by grind, by grind, ‹_›⟩
  | some
    instr' =>
    simp only [checkAt, checkEntry, Option.isNone_some, Bool.false_and, Bool.not_false,
      Bool.and_true] at ok
    repeat (split at ok <;> try cases ok)
    exact ⟨by grind, by grind, by grind, ‹_›⟩

omit [Inhabited M] in
/-- A passing `checkCode` gives one entry per instruction and `CheckedAt` at every index. -/
private theorem checkCode_ok {ctx : CheckCtx M} {pc : Nat} {instrs : List (Instr Nat)}
    {entries : List (Option (Instr M))} (ok : checkCode ctx pc instrs entries = .ok ()) :
    entries.length = instrs.length ∧
      ∀ i instr,
        instrs[i]? = some instr →
          ∃ entry, entries[i]? = some entry ∧ CheckedAt ctx (pc + i) instr entry :=
  match instrs, entries with
  | [], [] => ⟨rfl, fun _ _ h => nomatch h⟩
  | [], _ :: _ | _ :: _, [] => by cases ok
  | instr :: _, entry :: _ => by
    simp only [checkCode, bind, Except.bind] at ok
    cases h1 : checkAt ctx pc instr entry with
    | error _ => simp [h1] at ok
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
  repeat (split at ok <;> try cases ok)
  rename_i entryLive distinct _ _ hcode
  obtain ⟨len, at_⟩ := checkCode_ok hcode
  simp only [Bool.not_eq_true', Bool.eq_false_iff] at entryLive distinct
  exact ⟨⟨by grind, by grind, len, fun pc instr h => by simpa using at_ pc instr h⟩, rfl⟩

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
public abbrev ConfigMatches (alloc : Allocation M) : Config Nat width → Config M width → Prop :=
  Opt.ConfigRel (Matches alloc)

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
      | some _ =>
        simp only [chk.entryOk.1, Option.map_some, Option.bind_some, Opt.labelOf_renameInstr]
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
a mix: `sim`, `instr`, `state`, `tstate`, and `config` are data, while `matched`, `atOld`, and
`stepped` are proof-only evidence. -/
private structure StepCtx (M : Type) [DecidableEq M] [Inhabited M] (width : Nat) where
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
  /-- the source and target states match -/
  matched : Matches sim.alloc state tstate
  /-- `instr` sits at `state.pc` -/
  atOld : sim.fn.code[state.pc]? = some instr
  /-- the source function steps to `config` -/
  stepped : step sim.src sim.fn.code state = some config

/-- Dropping a single-def instruction whose new state matches `sc.state.next vals'` preserves
`ConfigMatches` once live slots agree. -/
private theorem alloc_drop_match (sc : StepCtx M width)
    (he : sc.sim.alloc.code[sc.state.pc]? = some none) {vals' : Nat → Word width}
    (hCfg : sc.config = sc.state.next vals')
    (hVals :
      ∀ x ∈ liveAt sc.sim.alloc.live (sc.state.pc + 1),
        sc.tstate.vals (sc.sim.alloc.loc x) = vals' x) :
    ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) := by
  rw [hCfg]
  exact
    ⟨by
      rw [sc.matched.pc, keptBefore_succ he]
      rfl, sc.matched.mem, sc.matched.world, sc.matched.cost, sc.matched.calls, hVals⟩

/-- Dropping a same-location `mov d (.loc y)` preserves `ConfigMatches` with no target step. -/
private theorem alloc_drop_sameMov (sc : StepCtx M width)
    (he : sc.sim.alloc.code[sc.state.pc]? = some none) {d y : Nat} (hI : sc.instr = .mov d (.loc y))
    (same : sc.sim.alloc.loc d = sc.sim.alloc.loc y) :
    ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr sc.atOld
  rw [he] at he'
  cases he'
  have hi := sc.atOld
  have h := sc.stepped
  rw [hI] at hi
  rw [step_mov sc.sim.src hi] at h
  exact
    alloc_drop_match sc he (Option.some.inj h).symm fun x hx => by
      have hxOut := Opt.liveAt_succ_sub (code := sc.sim.fn.code) (droppable_succ chk.entryOk) x hx
      by_cases hxd : x = d
      · subst hxd
        have hUses := chk.uses
        rw [hI] at hxOut hUses
        have used := hUses.resolve_right fun ⟨_, dd⟩ => dd x (List.mem_singleton_self _) hxOut
        simp [setVal, Operand.eval, same, sc.matched.vals y (used y (List.mem_singleton_self _))]
      · have hClosed := chk.closed x hxOut
        rw [hI] at hClosed
        simp [setVal, hxd, sc.matched.vals x (hClosed.resolve_left (by simp [defsOf, hxd]))]

/-- A step of the old function over a dropped instruction is no step of the new function. -/
private theorem alloc_step_drop (sc : StepCtx M width)
    (he : sc.sim.alloc.code[sc.state.pc]? = some none) :
    ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr sc.atOld
  rw [he] at he'
  cases he'
  have dropDead :
    ∀ (d : Nat) {v : Word width},
      defsOf sc.instr = [d] →
        sc.config = sc.state.next (setVal sc.state.vals d v) →
        !((liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr).contains d) = true →
        ConfigMatches sc.sim.alloc sc.config (.running sc.tstate) :=
    fun d {_} hDefs hCfg hDead =>
    alloc_drop_match sc he hCfg fun x hx => by
      have hxOut := Opt.liveAt_succ_sub (code := sc.sim.fn.code) (droppable_succ chk.entryOk) x hx
      have hClosed := chk.closed x hxOut
      simp only [hDefs, List.mem_singleton, Bool.not_eq_true',
        List.contains_iff_mem] at hClosed hDead
      have hne : x ≠ d := by grind
      simp [setVal, hne, sc.matched.vals x (hClosed.resolve_left hne)]
  have drop := chk.entryOk
  have hi := sc.atOld
  have h := sc.stepped
  cases hI : sc.instr with
  | mov d source =>
    rw [hI] at hi
    rw [step_mov sc.sim.src hi] at h
    cases source with
    | imm =>
      exact
        dropDead d (by simp [hI, defsOf]) (Option.some.inj h).symm
          (by simpa [hI, droppable] using drop)
    | loc
      y =>
      have drop' :
        sc.sim.alloc.loc d = sc.sim.alloc.loc y ∨
          !((liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc (.mov d (.loc y))).contains d) =
              true := by
        simpa [hI, droppable, Bool.or_eq_true, beq_iff_eq] using drop
      exact
        drop'.elim (alloc_drop_sameMov sc he hI) fun df =>
          dropDead d (by simp [hI, defsOf]) (Option.some.inj h).symm (by simpa [hI] using df)
  | bin d op lhs rhs
  | frameAddr d
    off =>
    rw [Opt.step_pureDef sc.sim.src hi
        (by simp [hI, Opt.pureDefOf] : Opt.pureDefOf sc.instr = some d)] at h
    exact
      dropDead d (by simp [hI, defsOf]) (Option.some.inj h).symm
        (by simpa [hI, droppable] using drop)
  | load d w addr off
  | loadIdx d w b idx sc0 off =>
    rw [hI] at hi
    first
    | rw [step_load sc.sim.src hi, Option.map_eq_some_iff] at h
    | rw [step_loadIdx sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, -, hCfg⟩ := h
    exact dropDead d (by simp [hI, defsOf]) hCfg.symm (by simpa [hI, droppable] using drop)
  | _ => simp [hI, droppable] at drop

/-- Call-result agreement helper discharging `Opt.LiveRelPre.callOk` for a kept `call`. -/
private theorem alloc_callOk (sc : StepCtx M width)
    (chk :
      CheckedAt (sc.sim.alloc.checkCtx sc.sim.clobbers sc.sim.fn) sc.state.pc sc.instr
        (some (renameInstr sc.sim.alloc.loc sc.instr))) :
    ∀ sym args dsts cCall,
      sc.instr = .call sym args dsts cCall →
        ∀ v1 v2 rs,
          setVals (Opt.callBase sc.sim.src sc.state) dsts rs = some v1 →
            setVals (Opt.callBase sc.sim.dst sc.tstate) (dsts.map sc.sim.alloc.loc) rs = some v2 →
            ∀ x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr,
              v2 (sc.sim.alloc.loc x) = v1 x := by
  intro sym args dsts cCall hI v1 v2 rs hv1 hv2 x hx
  have keep := chk.entryOk.2
  rw [hI] at keep
  simp only [keptOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true] at keep
  have hx' :
    x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc (.call sym args dsts cCall) := by
    rw [← hI]
    exact hx
  by_cases hd : x ∈ dsts
  · exact
      setVals_map
        ⟨sc.sim.alloc.loc, Opt.callBase sc.sim.src sc.state, v1, Opt.callBase sc.sim.dst sc.tstate,
          v2, dsts, rs⟩
        ⟨hv1, hv2, keep.1⟩ hd
  · obtain ⟨notImg, keptLoc⟩ := (keep.2 x hx').resolve_left hd
    have nc : sc.sim.dst.clobbered (sc.sim.alloc.loc x) = false :=
      Bool.eq_false_iff.mpr fun hclob =>
        Bool.false_ne_true (keptLoc.symm.trans (sc.sim.agree.dstClobbers _ hclob))
    rw [setVals_other hv2 (mt List.contains_iff_mem.mpr (Bool.eq_false_iff.mp notImg)),
      setVals_other hv1 hd]
    have hClosed := chk.closed x hx
    rw [hI] at hClosed
    simpa [Opt.callBase, sc.sim.agree.srcKeeps, nc] using
      sc.matched.vals x (hClosed.resolve_left hd)

/-- A step of the old function over a kept instruction is one step of the new function, via
`Opt.LiveRelCtx.step_kept` and `Opt.LiveKeptOut.toStepOne`. -/
private theorem alloc_step_kept (sc : StepCtx M width)
    (he : sc.sim.alloc.code[sc.state.pc]? = some (some (renameInstr sc.sim.alloc.loc sc.instr))) :
    ∃ steps' config',
      runSteps sc.sim.dst (sc.sim.alloc.code.filterMap id) steps' (.running sc.tstate) =
          some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr sc.atOld
  rw [he] at he'
  cases he'
  let m := sc.matched
  let ul := chk.uses.resolve_right fun ⟨e, _⟩ => by cases e
  let ctx : Opt.LiveRelCtx M width :=
    { loc := sc.sim.alloc.loc, flab := id, src := sc.sim.src, dst := sc.sim.dst
      code := sc.sim.fn.code, code' := sc.sim.alloc.code.filterMap id, old := sc.state
      new := sc.tstate, instr := sc.instr
      outVals := fun x => x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr }
  have hSingle :
    ∀ d,
      defsOf sc.instr = [d] →
        ∀ x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr,
          x ≠ d → sc.sim.alloc.loc x ≠ sc.sim.alloc.loc d ∨ sc.instr = .mov d (.loc x) :=
    fun d defs x hy hyd => by
    have keep := chk.entryOk.2
    cases hI : sc.instr <;> rw [hI] at defs keep hy <;> cases defs <;>
      simp only [keptOk, CheckCtx.liveAfter, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne, List.contains_iff_mem, Bool.not_eq_true', List.map_cons,
        List.map_nil, List.mem_singleton] at keep <;>
      grind
  have hOut :=
    ctx.step_kept
      { settings :=
          ⟨sc.sim.agree.oracle, sc.sim.agree.syscalls, sc.sim.agree.calls, sc.sim.agree.dataAddr⟩
        mem := m.mem, world := m.world, cost := m.cost, calls := m.calls, atOld := sc.atOld
        atNew := by
          dsimp only [ctx]
          rw [m.pc, mapInstrLabels_id]
          exact keptBefore_get he
        reads := fun x hx => m.vals x (ul x hx)
        labels := fun _ p _ hp =>
          ⟨keptBefore sc.sim.alloc.code p, by
            dsimp only [ctx] at hp ⊢
            simp only [id_eq, findLabel_filterMap sc.sim.checked.labels, hp, Option.map_some]⟩
        noDefOk := fun hnd x hx => m.vals x ((chk.closed x hx).resolve_left (by simp [ctx, hnd]))
        singleDefOk := fun d hd x hx hne =>
          ⟨m.vals x ((chk.closed x hx).resolve_left (by simp [ctx, hd, hne])),
            hSingle d hd x hx hne⟩
        callOk := alloc_callOk sc chk } sc.stepped
  refine hOut.toStepOne fun next next' _ out => ?_
  have hpc : next'.pc = keptBefore sc.sim.alloc.code next.pc := by
    cases out.pcMode with
    | fallthrough h1 h2 _ =>
      rw [h2, h1, m.pc, keptBefore_succ he]
      rfl
    | jumped l _ hq hq' =>
      dsimp only [ctx, id_eq] at hq hq'
      rw [findLabel_filterMap sc.sim.checked.labels, hq, Option.map_some] at hq'
      exact (Option.some.inj hq').symm
  exact ⟨hpc, out.mem, out.world, out.cost, out.calls, out.vals_liveAt rfl⟩

/-- Validated per-PC CFG simulation domain for a checked allocation `sim`. -/
private abbrev allocCfgDom (sim : CheckedSim M width) : Opt.CfgFactDomain M width (List Nat) where
  srcSetting := sim.src
  dstSetting := sim.dst
  srcCode := sim.fn.code
  dstCode := sim.alloc.code.filterMap id
  factAt := liveAt sim.alloc.live
  Rel := fun _ state tstate => Matches sim.alloc state tstate
  stepAt := fun state tstate instr config m hi hs => by
    obtain ⟨entry, he, chk⟩ := sim.checked.at_ state.pc instr hi
    let sc : StepCtx M width := ⟨sim, instr, state, tstate, config, m, hi, hs⟩
    cases entry with
    | none => exact ⟨0, _, rfl, alloc_step_drop sc he⟩
    | some _ =>
      obtain ⟨rfl, -⟩ := chk.entryOk
      exact alloc_step_kept sc he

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
      exact Opt.setVals_length hset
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
  intro config ⟨steps, h⟩
  obtain ⟨checked, hres⟩ := checkAlloc_ok accepted.ok
  simp only [Fn.run] at h
  cases hentry : accepted.fn.entry settings.src call.args call.mem call.world with
  | none => simp [hentry] at h
  | some state =>
    simp only [hentry, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨inner, hrun, rfl⟩ := h
    let sim : CheckedSim M width :=
      { clobbers := accepted.clobbers, fn := accepted.fn, alloc := accepted.alloc,
        src := settings.src, dst := settings.dst, checked, agree := settings.agree }
    obtain ⟨tstate, htentry, m⟩ := entry_matches sim call hentry
    obtain ⟨steps', config', hSim⟩ := (allocCfgDom sim).toCfgSim.runSteps_out m hrun
    have hResRun :
      accepted.result.run settings.dst call.args call.mem call.world steps' =
        some (config'.leave settings.src.dataAddr accepted.fn.dataBytes) := by
      rw [hres]
      change (sim.alloc.apply sim.fn).run sim.dst call.args call.mem call.world steps' = _
      simp only [Fn.run, htentry, Option.bind_some]
      simpa only [Allocation.apply, sim.agree.dataAddr, allocCfgDom, Opt.CfgFactDomain.toCfgSim,
        Option.map_some] using congrArg (Option.map _) hSim.ran
    refine ⟨steps', config'.leave settings.src.dataAddr accepted.fn.dataBytes, hResRun, ?_⟩
    cases inner <;> cases config' <;> try exact False.elim hSim.rel
    · exact hSim.rel
    · have hm := hSim.rel
      simp only [ConfigMatches, Config.leave] at hm ⊢
      cases hm
      rfl

/-- When `checkAlloc` accepts an allocation of `fn` and gives `fn'`, whatever `fn` returns under
`src`, `fn'` returns under `dst`, for settings that agree, by `AllocCheck.run_sim`. -/
public theorem AllocCheck.sound (accepted : AllocAccepted M)
    (settings : AgreeingSettings accepted.clobbers width) (call : CallInputs width) :
    ∀ out : Returned width,
      accepted.fn.Runs settings.src call.args call.mem call.world out →
        accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out ⟨⟨steps, hrun⟩, hlen⟩
  obtain ⟨steps', config', hSim⟩ :=
    AllocCheck.run_sim accepted settings call (.returned out) ⟨steps, hrun⟩
  cases config' with
  | running _ => cases hSim.2
  | returned out' =>
    have hRan := hSim.1
    rw [show out' = out from hSim.2] at hRan
    exact
      ⟨⟨steps', hRan⟩, by simpa only [(checkAlloc_ok accepted.ok).2, Allocation.apply] using hlen⟩

end Millipede.Backend
