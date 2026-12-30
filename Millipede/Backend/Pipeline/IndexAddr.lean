module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Addressing by base, index and scale

An element of an array at a variable index has its address computed into a location `t` by
`u := index * 2^scale; t := base + u`, or by `t := base + index` for one-byte elements, and is
then loaded or stored through `t`. `fuseIndex` replaces such a load or store by `loadIdx` or
`storeIdx` of `base`, `index` and `scale`, which a target with indexed addressing selects as one
instruction. It keeps the instructions that compute the address, so the code keeps its indices and
labels, and register allocation drops them when nothing else reads `t` and `u`.

The load or store follows the instructions that compute its address with no label between them,
so a run reaches it only through them, and `t` then holds `base + index * 2^scale`. `Inv` says so of
every state of a run: the word an instruction wrote is still there just after it, and so is the
product before an add. `fuseIndexFn_runs` says the function runs exactly as before, and
`fuseIndexPass` wraps it as an `Opt.Pass`.
-/

namespace Millipede.Backend

open Millipede.Lin
open Millipede.Flat (BinOp)
variable {L : Type}

section

variable [DecidableEq L]

/-- The base, index and scale of the address that `prev1`, after `prev2`, computes into `t`: from
`u := index * 2^scale; t := base + u` with a scale below 4, or from `t := base + u` with the
index `u` and a scale of 0. Neither may overwrite an operand it or the access reads later. -/
@[expose]
public def addrParts (prev2 prev1 : Option (Instr L)) (t : L) :
    Option (Operand L × Operand L × Nat) :=
  match prev1 with
  | some (.bin t' .add base (.loc u)) =>
    if t' = t ∧ base ≠ .loc t ∧ u ≠ t then
      match prev2 with
      | some (.bin u' .mul index (.imm m)) =>
        if u' = u ∧ m = 2 ^ m.log2 ∧ m.log2 < 4 ∧ index ≠ .loc u ∧ index ≠ .loc t then
          some (base, index, m.log2)
        else some (base, .loc u, 0)
      | _ => some (base, .loc u, 0)
    else none
  | _ => none

/-- A load or store through a location whose address `prev2` and `prev1` compute, as an indexed
access. -/
@[expose]
public def fuseInstr (prev2 prev1 : Option (Instr L)) (instr : Instr L) : Instr L :=
  match instr with
  | .load dst w (.loc t) offset =>
    match addrParts prev2 prev1 t with
    | some (base, index, scale) => .loadIdx dst w base index scale offset
    | none => instr
  | .store w (.loc t) offset src =>
    match addrParts prev2 prev1 t with
    | some (base, index, scale) => .storeIdx w base index scale offset src
    | none => instr
  | _ => instr

/-- `fuseInstr` over a code list, after the instructions `prev2` and `prev1`. -/
@[expose]
public def fuseFrom (prev2 prev1 : Option (Instr L)) : List (Instr L) → List (Instr L)
  | [] => []
  | instr :: rest => fuseInstr prev2 prev1 instr :: fuseFrom prev1 (some instr) rest

/-- The code with every load and store through a computed element address indexed. -/
@[expose]
public def fuseIndex (code : List (Instr L)) : List (Instr L) :=
  fuseFrom none none code

/-- The function with its element accesses indexed. -/
public def fuseIndexFn (fn : Fn L) : Fn L :=
  { fn with code := fuseIndex fn.code }

/-- The instruction `k` places before index `p` of the code, if there is one. -/
private def instrBefore (code : List (Instr L)) (p k : Nat) : Option (Instr L) :=
  if k ≤ p then code[p - k]? else none

/-- The instruction at an index of the fused code is the old one, fused after the two before it. -/
private theorem fuseIndex_get (code : List (Instr L)) (p : Nat) :
    (fuseIndex code)[p]? =
      code[p]?.map (fuseInstr (instrBefore code p 2) (instrBefore code p 1)) := by
  suffices
    ∀ (code : List (Instr L)) (a b : Option (Instr L)) (p : Nat),
      (fuseFrom a b code)[p]? =
        code[p]?.map
          (fuseInstr (if 2 ≤ p then code[p - 2]? else if p = 1 then b else a)
            (if 1 ≤ p then code[p - 1]? else b))
    by
    rw [fuseIndex, this]
    rcases p with _ | _ | p
    · rfl
    · rfl
    · simp only [instrBefore, Nat.le_add_left, ↓reduceIte]
  intro code
  induction code with
  | nil =>
    intro _ _ _
    rfl
  | cons instr rest ih =>
    intro a b p
    rcases p with _ | _ | p
    · rfl
    · exact ih b (some instr) 0
    · simp only [fuseFrom, List.getElem?_cons_succ, ih]
      rcases p with _ | p
      · rfl
      · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rfl

/-- Fusing keeps every label where it was. -/
private theorem fuseIndex_labels (code : List (Instr L)) :
    code.map labelOf = (fuseIndex code).map labelOf := by
  apply List.ext_getElem?
  intro p
  simp only [List.getElem?_map, fuseIndex_get, Option.map_map]
  cases code[p]? with
  | none => rfl
  | some instr =>
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    cases instr <;> simp only [fuseInstr] <;>
      repeat
        (first
          | rfl
          | split)

end

/-! ## The simulation -/

section Simulation

variable {width : Nat}

/-- The word a `bin` wrote is still at its destination, when it read neither from there. -/
@[expose]
public def Holds (vals : L → Word width) (instr : Instr L) : Prop :=
  ∀ d op lhs rhs,
    instr = .bin d op lhs rhs →
      lhs ≠ .loc d → rhs ≠ .loc d → vals d = op.eval (lhs.eval vals) (rhs.eval vals)

/-- The product `u := index * m` is still at `u` after an add writes `t`, when neither reads or
writes the other's destination. -/
@[expose]
public def Holds2 (vals : L → Word width) (prev2 prev1 : Option (Instr L)) : Prop :=
  ∀ u index m t lhs rhs,
    prev2 = some (.bin u .mul index (.imm m)) →
      prev1 = some (.bin t .add lhs rhs) →
      t ≠ u → index ≠ .loc u → index ≠ .loc t → vals u = index.eval vals * BitVec.ofNat width m

/-- Whether no label is at index `p` of the code. -/
@[expose]
public def NoLabelAt (code : List (Instr L)) (p : Nat) : Prop :=
  ∀ l, code[p]? ≠ some (.label l)

/-- What holds at every state of a run of `code` that comes in through no label: what the
instruction before wrote, and the product two instructions before. -/
public structure Inv (code : List (Instr L)) (state : State L width) : Prop where
  /-- what the instruction before wrote is still there -/
  one :
    ∀ q instr,
      state.pc = q + 1 → NoLabelAt code (q + 1) → code[q]? = some instr → Holds state.vals instr
  /-- the product two instructions before is still there -/
  two : ∀ q, state.pc = q + 2 → NoLabelAt code (q + 2) → Holds2 state.vals code[q]? code[q + 1]?

/-- A state at the entry has nothing before it. -/
private theorem inv_entry (code : List (Instr L)) (state : State L width) (pc : state.pc = 0) :
    Inv code state :=
  ⟨fun _ _ h => by omega, fun _ h => by omega⟩

variable [DecidableEq L]

/-- A step to an index with no label there comes from the index before. -/
private theorem step_from {setting : Setting L width} {code : List (Instr L)}
    {state state' : State L width} (step : Lin.step setting code state = some (.running state'))
    (noLabel : NoLabelAt code state'.pc) : state'.pc = state.pc + 1 := by
  rcases step_pc setting step with h | ⟨l, found⟩
  · exact h
  · exact absurd (findLabel_get found) (noLabel l)

/-- At an index with no label, the location whose address `addrParts` takes apart holds
`base + index * 2^scale`. -/
private theorem addrParts_holds {code : List (Instr L)} {state : State L width}
    (inv : Inv code state) (noLabel : NoLabelAt code state.pc) :
    ∀ {t : L} {base index : Operand L} {scale : Nat},
      addrParts (instrBefore code state.pc 2) (instrBefore code state.pc 1) t =
          some (base, index, scale) →
        state.vals t =
          base.eval state.vals + index.eval state.vals * BitVec.ofNat width (2 ^ scale) := by
  intro t base index scale parts
  unfold addrParts at parts
  split at parts <;> try cases parts
  rename_i t' base' u prev1
  split at parts <;> try cases parts
  rename_i conds
  obtain ⟨rfl, baseNe, uNe⟩ := conds
  have hPrev :
    ∀ k {i : Instr L},
      instrBefore code state.pc k = some i → ∃ q, state.pc = q + k ∧ code[q]? = some i :=
    fun k _ h => by
    unfold instrBefore at h
    split at h <;> try cases h
    exact ⟨state.pc - k, by omega, h⟩
  obtain ⟨q, pc, prev1'⟩ := hPrev 1 prev1
  have added :=
    inv.one q _ pc (by rwa [← pc]) prev1' t' .add base' (.loc u) rfl baseNe (by simpa using uNe)
  change state.vals t' = base'.eval state.vals + state.vals u at added
  have plain :
    (some (base', Operand.loc u, 0) : Option (Operand L × Operand L × Nat)) =
        some (base, index, scale) →
      state.vals t' =
        base.eval state.vals + index.eval state.vals * BitVec.ofNat width (2 ^ scale) := by
    rintro ⟨⟩
    simp [added, Operand.eval]
  split at parts <;> try exact plain parts
  rename_i u' index' m prev2
  split at parts <;> try exact plain parts
  rename_i conds'
  have hu : u' = u := by grind
  have hpow : m = 2 ^ m.log2 := by grind
  have indexU : index' ≠ .loc u := by grind
  have indexT : index' ≠ .loc t' := by grind
  subst u'
  cases parts
  obtain ⟨r, hr, prev2'⟩ := hPrev 2 prev2
  have product := inv.two r hr (by rwa [← hr])
  rw [prev2', show r + 1 = q by omega, prev1'] at product
  rw [added, product u index m t' base (.loc u) rfl rfl (Ne.symm uNe) indexU indexT, ← hpow]

/-- A step of the fused code from a state where `Inv` holds is the old code's step. -/
private theorem step_fuse (setting : Setting L width) {code : List (Instr L)}
    {state : State L width} (inv : Inv code state) :
    Lin.step setting (fuseIndex code) state = Lin.step setting code state := by
  have labels : ∀ l, findLabel (fuseIndex code) l = findLabel code l := fun l =>
    (findLabel_congr (fuseIndex_labels code) l).symm
  have get := fuseIndex_get code state.pc
  cases hi : code[state.pc]? with
  | none => exact step_congr setting (by simp [get, hi]) labels
  | some instr =>
    rw [hi, Option.map_some] at get
    unfold fuseInstr at get
    split at get
    · split at get
      · rw [step_loadIdx setting get, step_load setting hi,
          show Operand.eval state.vals (.loc _) = state.vals _ from rfl,
          addrParts_holds inv (by simp [NoLabelAt, hi]) ‹_›]
        rfl
      · exact step_congr setting (by rw [get, hi]) labels
    · split at get
      · rw [step_storeIdx setting get, step_store setting hi,
          show Operand.eval state.vals (.loc _) = state.vals _ from rfl,
          addrParts_holds inv (by simp [NoLabelAt, hi]) ‹_›]
        rfl
      · exact step_congr setting (by rw [get, hi]) labels
    · exact step_congr setting (by rw [get, hi]) labels

/-- A step preserves `Inv`. -/
private theorem inv_step (setting : Setting L width) {code : List (Instr L)}
    {state state' : State L width} (inv : Inv code state)
    (step : Lin.step setting code state = some (.running state')) : Inv code state' := by
  constructor
  · intro q instr pc noLabel hq d op lhs rhs e lhsNe rhsNe
    subst e
    have from_ := step_from step (by rwa [pc])
    have at_ : code[state.pc]? = some (.bin d op lhs rhs) := by rwa [show state.pc = q by omega]
    rw [step_bin setting at_] at step
    cases step
    simp only [setVal, ↓reduceIte, Opt.FactMap.eval_setVal_ne _ _ lhsNe,
      Opt.FactMap.eval_setVal_ne _ _ rhsNe]
  · intro q pc noLabel u index m t lhs rhs h2 h1 tu indexU indexT
    have from_ := step_from step (by rwa [pc])
    have at_ : code[state.pc]? = some (.bin t .add lhs rhs) := by
      rwa [show state.pc = q + 1 by omega]
    have product :=
      inv.one q _ (by omega)
        (fun l h => by
          rw [h1] at h
          cases h)
        h2 u .mul index (.imm m) rfl indexU (fun h => by cases h)
    dsimp only [BinOp.eval] at product
    rw [step_bin setting at_] at step
    cases step
    simp only [Opt.FactMap.eval_setVal_ne _ _ indexT, setVal, Ne.symm tu, ↓reduceIte]
    exact product

/-- Indexing the element accesses keeps every run, so the function returns exactly what the
original function returns. -/
public theorem fuseIndexFn_runs (setting : Setting L width) (fn : Fn L) (call : CallInputs width)
    (out : Returned width) :
    (fuseIndexFn fn).Runs setting call.args call.mem call.world out ↔
      fn.Runs setting call.args call.mem call.world out := by
  let sim : Opt.DataflowSim L width :=
    { setting, code := fn.code, code' := fuseIndex fn.code, Inv := Inv fn.code,
      stepEq := fun _ inv => step_fuse setting inv,
      stepNext := fun _ _ inv hs => inv_step setting inv hs }
  have run :
    ∀ steps,
      (fuseIndexFn fn).run setting call.args call.mem call.world steps =
        fn.run setting call.args call.mem call.world steps :=
    fun steps => by
    unfold Fn.run
    rw [show
        (fuseIndexFn fn).entry setting call.args call.mem call.world =
          fn.entry setting call.args call.mem call.world
        from rfl]
    cases h : fn.entry setting call.args call.mem call.world with
    | none => rfl
    | some state =>
      obtain ⟨_, -, hm⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm
      simp only [Option.bind_some, fuseIndexFn]
      rw [sim.runSteps_eq steps _ (inv_entry _ _ rfl)]
  rw [Fn.Runs, Fn.Runs, show (fuseIndexFn fn).results = fn.results from rfl]
  simp only [run]

/-- Indexing element accesses as a pass of the optimiser, on words of `width` bits. -/
public def fuseIndexPass (width : Nat) : Opt.Pass width where
  name := "indexed"
  run fn := fuseIndex fn.code
  trust := .proved fun fn setting call out runs => (fuseIndexFn_runs setting fn call out).mpr runs

end Simulation

end Millipede.Backend
