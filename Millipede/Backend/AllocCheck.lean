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
one returns. The proof is a forward simulation, `runSteps_sim_out`, in which each location holds the
word of every live slot assigned to it, and `AllocCheck.run_sim` states it for whole functions.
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
public abbrev ConfigMatches (alloc : Allocation M) : Config Nat width → Config M width → Prop :=
  Opt.ConfigRel (Matches alloc)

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
  exact
    vals_drop ctx m.vals closed' notLive x (Opt.liveAt_succ_sub (droppable_succ chk.entryOk) x hx)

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
      have hxOut := Opt.liveAt_succ_sub (code := sc.sim.fn.code) (droppable_succ chk.entryOk) x hx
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
  | bin d op lhs rhs
  | frameAddr d
    off =>
    have hPure : Opt.pureDefOf sc.instr = some d := by simp [hI, Opt.pureDefOf]
    rw [Opt.step_pureDef sc.sim.src hi hPure] at h
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], (Option.some.inj h).symm, by simpa [hI, droppable] using drop⟩
  | load d w addr off
  | loadIdx d w base idx scale off =>
    rw [hI] at hi
    first
    | rw [step_load sc.sim.src hi, Option.map_eq_some_iff] at h
    | rw [step_loadIdx sc.sim.src hi, Option.map_eq_some_iff] at h
    obtain ⟨_, -, hCfg⟩ := h
    exact
      alloc_step_drop_dead sc ok he
        ⟨by simp [hI, defsOf], hCfg.symm, by simpa [hI, droppable] using drop⟩
  | _ =>
    simp only [hI] at drop
    cases drop

/-- Call-result agreement helper discharging `Opt.LiveRelPre.callOk` for a kept `call`. -/
private theorem alloc_callOk (sc : StepCase M width) (ok : StepCaseOk sc)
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
      ok.matched.vals x (hClosed.resolve_left hd)

/-- Relational step context for a kept instruction in `sc`. -/
private abbrev allocRelCtx (sc : StepCase M width) : Opt.LiveRelCtx M width :=
  { loc := sc.sim.alloc.loc, flab := id, src := sc.sim.src, dst := sc.sim.dst,
    code := sc.sim.fn.code, code' := sc.sim.alloc.code.filterMap id, old := sc.state,
    new := sc.tstate, instr := sc.instr,
    outVals := fun x => x ∈ liveAfter sc.sim.fn.code sc.sim.alloc.live sc.state.pc sc.instr }

/-- `Opt.LiveRelPre` witness for a kept instruction in `sc`. -/
private theorem alloc_liveRelPre (sc : StepCase M width) (ok : StepCaseOk sc)
    (he : sc.sim.alloc.code[sc.state.pc]? = some (some (renameInstr sc.sim.alloc.loc sc.instr)))
    (chk :
      CheckedAt (sc.sim.alloc.checkCtx sc.sim.clobbers sc.sim.fn) sc.state.pc sc.instr
        (some (renameInstr sc.sim.alloc.loc sc.instr))) :
    Opt.LiveRelPre (allocRelCtx sc) :=
  let m := ok.matched
  let ul := chk.uses.resolve_right fun ⟨e, _⟩ => by cases e
  { settings :=
      ⟨sc.sim.agree.oracle, sc.sim.agree.syscalls, sc.sim.agree.calls, sc.sim.agree.dataAddr⟩
    mem := m.mem
    world := m.world
    cost := m.cost
    calls := m.calls
    atOld := ok.atOld
    atNew := by
      rw [m.pc, mapInstrLabels_id]
      exact keptBefore_get he
    reads := fun x hx => m.vals x (ul x hx)
    labels := fun l p _ hp =>
      ⟨keptBefore sc.sim.alloc.code p, by
        simp only [id_eq, findLabel_filterMap sc.sim.checked.labels, hp, Option.map_some]⟩
    noDefOk := fun hnd x hx => m.vals x ((chk.closed x hx).resolve_left (by simp [hnd]))
    singleDefOk := fun d hd x hx hne =>
      ⟨m.vals x ((chk.closed x hx).resolve_left (by simp [hd, hne])),
        keptOk_def ⟨sc.sim.alloc.checkCtx sc.sim.clobbers sc.sim.fn, sc.instr, _, d, x⟩
          ⟨chk.entryOk.2, hd, hx, hne⟩⟩
    callOk := alloc_callOk sc ok chk }

/-- A step of the old function over a kept instruction is one step of the new function, via
`Opt.LiveRelCtx.step_kept`. -/
private theorem alloc_step_kept (sc : StepCase M width) (ok : StepCaseOk sc)
    (he : sc.sim.alloc.code[sc.state.pc]? = some (some (renameInstr sc.sim.alloc.loc sc.instr))) :
    ∃ config',
      step sc.sim.dst (sc.sim.alloc.code.filterMap id) sc.tstate = some config' ∧
        ConfigMatches sc.sim.alloc sc.config config' := by
  obtain ⟨entry, he', chk⟩ := sc.sim.checked.at_ sc.state.pc sc.instr ok.atOld
  rw [he] at he'
  cases he'
  have hOut := (allocRelCtx sc).step_kept (alloc_liveRelPre sc ok he chk) ok.stepped
  cases hC : sc.config with
  | returned out =>
    rw [hC] at hOut
    exact ⟨.returned out, hOut, rfl⟩
  | running next =>
    rw [hC] at hOut
    obtain ⟨next', out⟩ := hOut
    have hpc : next'.pc = keptBefore sc.sim.alloc.code next.pc := by
      cases out.pcMode with
      | fallthrough h1 h2 _ =>
        rw [h2, h1, ok.matched.pc, keptBefore_succ he]
        rfl
      | jumped l _ hq hq' =>
        dsimp only [id_eq] at hq hq'
        rw [findLabel_filterMap sc.sim.checked.labels, hq, Option.map_some] at hq'
        exact (Option.some.inj hq').symm
    exact
      ⟨.running next', out.stepped, hpc, out.mem, out.world, out.cost, out.calls,
        out.vals_liveAt rfl⟩

/-- CFG simulation bundle for a checked allocation `sim`. -/
private def allocCfgSim (sim : CheckedSim M width) : Opt.CfgSim Nat M width where
  srcSetting := sim.src
  dstSetting := sim.dst
  srcCode := sim.fn.code
  dstCode := sim.alloc.code.filterMap id
  Inv := Matches sim.alloc
  stepSim := fun state tstate config m hs => by
    cases hi : sim.fn.code[state.pc]? with
    | none =>
      rw [step_none sim.src hi] at hs
      cases hs
    | some instr =>
      obtain ⟨entry, he, chk⟩ := sim.checked.at_ state.pc instr hi
      let sc : StepCase M width := { sim, instr, state, tstate, config }
      have scOk : StepCaseOk sc := { matched := m, atOld := hi, stepped := hs }
      cases entry with
      | none => exact ⟨0, _, rfl, alloc_step_drop sc scOk he⟩
      | some _ =>
        obtain ⟨rfl, -⟩ := chk.entryOk
        exact Opt.CfgSim.stepOne (alloc_step_kept sc scOk he)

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
    obtain ⟨steps', config', hSim⟩ :=
      (allocCfgSim ⟨_, _, _, _, _, checked, settings.agree⟩).runSteps_out m hrun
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
      | running _ => exact hSim.rel
      | returned _ => exact False.elim hSim.rel
    | returned _ =>
      cases config' with
      | running _ => exact False.elim hSim.rel
      | returned _ =>
        have hm := hSim.rel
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
