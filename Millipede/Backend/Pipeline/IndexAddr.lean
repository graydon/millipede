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
    cases instr with
    | load _ _ addr _ =>
      cases addr with
      | imm => rfl
      | loc _ =>
        simp only [fuseInstr]
        split <;> rfl
    | store _ addr _ _ =>
      cases addr with
      | imm => rfl
      | loc _ =>
        simp only [fuseInstr]
        split <;> rfl
    | _ => rfl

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

/-- A state and code satisfying `Inv` at a non-label program counter. This is a mix: `code` and
`state` are data, while `inv` and `noLabel` are proofs. -/
private structure InvAt (L : Type) (width : Nat) where
  /-- instruction sequence -/
  code : List (Instr L)
  /-- current machine state -/
  state : State L width
  /-- the two-instruction invariant holds at `state` -/
  inv : Inv code state
  /-- no label sits at `state.pc` -/
  noLabel : NoLabelAt code state.pc

/-- At an index with no label, the location whose address `addrParts` takes apart holds
`base + index * 2^scale`. -/
private theorem addrParts_holds (ctx : InvAt L width) {t : L} {base index : Operand L} {scale : Nat}
    (parts :
      addrParts (instrBefore ctx.code ctx.state.pc 2) (instrBefore ctx.code ctx.state.pc 1) t =
        some (base, index, scale)) :
    ctx.state.vals t =
      base.eval ctx.state.vals + index.eval ctx.state.vals * BitVec.ofNat width (2 ^ scale) := by
  cases ctx with
  | mk code state inv noLabel =>
    dsimp only at parts ⊢
    unfold addrParts at parts
    split at parts
    · rename_i t' base' u prev1
      split at parts
      · rename_i conds
        obtain ⟨rfl, baseNe, uNe⟩ := conds
        obtain ⟨q, pc⟩ : ∃ q, state.pc = q + 1 := by
          unfold instrBefore at prev1
          split at prev1
          · exact ⟨state.pc - 1, by omega⟩
          · cases prev1
        have prev1' : code[q]? = some (.bin t' .add base' (.loc u)) := by
          simpa [instrBefore, pc] using prev1
        have noLabelQ : NoLabelAt code (q + 1) := by
          rw [← pc]
          exact noLabel
        have added :=
          inv.one q _ pc noLabelQ prev1' t' .add base' (.loc u) rfl baseNe (by simpa using uNe)
        change state.vals t' = base'.eval state.vals + state.vals u at added
        have plain :
          (some (base', Operand.loc u, 0) : Option (Operand L × Operand L × Nat)) =
              some (base, index, scale) →
            state.vals t' =
              base.eval state.vals + index.eval state.vals * BitVec.ofNat width (2 ^ scale) := by
          intro h
          cases h
          rw [added]
          congr 1
          simp only [Operand.eval, Nat.pow_zero, BitVec.mul_one]
        split at parts
        · rename_i u' index' m prev2
          split at parts
          · rename_i conds'
            have hu : u' = u := conds'.1
            have hpow : m = 2 ^ m.log2 := conds'.2.1
            have ⟨_, indexU, indexT⟩ := conds'.2.2
            subst u'
            cases parts
            obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := by
              unfold instrBefore at prev2
              split at prev2
              · exact ⟨q - 1, by omega⟩
              · cases prev2
            have prev2' : code[r]? = some (.bin u .mul index (.imm m)) := by
              simpa [instrBefore, pc] using prev2
            have product :=
              inv.two r (by omega)
                (by
                  rw [← pc]
                  exact noLabel)
            rw [prev2', prev1'] at product
            rw [added, product u index m t' base (.loc u) rfl rfl (Ne.symm uNe) indexU indexT, ←
              hpow]
          · exact plain parts
        · exact plain parts
      · cases parts
    · cases parts

/-- A step of the fused code from a state where `Inv` holds is the old code's step. -/
private theorem step_fuse (setting : Setting L width) {code : List (Instr L)}
    {state : State L width} (inv : Inv code state) :
    Lin.step setting (fuseIndex code) state = Lin.step setting code state := by
  have labels : ∀ l, findLabel (fuseIndex code) l = findLabel code l := fun l =>
    (findLabel_congr (fuseIndex_labels code) l).symm
  have get := fuseIndex_get code state.pc
  cases hi : code[state.pc]? with
  | none =>
    exact
      step_congr setting
        (by
          rw [get, hi]
          rfl)
        labels
  | some instr =>
    rw [hi, Option.map_some] at get
    have noLabel :
      ∀ {d w a o},
        instr = .load d w a o ∨ (∃ s, instr = .store w a o s) → NoLabelAt code state.pc := by
      rintro d w a o (rfl | ⟨s, rfl⟩) l h <;> rw [hi] at h <;> cases h
    unfold fuseInstr at get
    split at get
    · rename_i d w t offset
      split at get
      · rename_i base index scale parts
        rw [step_loadIdx setting get, step_load setting hi,
          show Operand.eval state.vals (Operand.loc t) = state.vals t from rfl,
          addrParts_holds ⟨code, state, inv, noLabel (.inl rfl)⟩ parts]
        rfl
      · exact step_congr setting (by rw [get, hi]) labels
    · rename_i w t offset src
      split at get
      · rename_i base index scale parts
        rw [step_storeIdx setting get, step_store setting hi,
          show Operand.eval state.vals (Operand.loc t) = state.vals t from rfl,
          addrParts_holds ⟨code, state, inv, noLabel (d := t) (o := offset) (.inr ⟨src, rfl⟩)⟩
            parts]
        rfl
      · exact step_congr setting (by rw [get, hi]) labels
    · exact step_congr setting (by rw [get, hi]) labels

/-- An operand that does not read `d` has the same word after a write of `d`. -/
private theorem eval_setVal {vals : L → Word width} {d : L} {value : Word width} {x : Operand L}
    (ne : x ≠ .loc d) : x.eval (setVal vals d value) = x.eval vals := by
  rcases x with y | v
  · simp only [Operand.eval, setVal]
    exact ite_eq_right_iff.mpr fun e => absurd (congrArg Operand.loc e) ne
  · rfl

/-- A step preserves `Inv`. -/
private theorem inv_step (setting : Setting L width) {code : List (Instr L)}
    {state state' : State L width} (inv : Inv code state)
    (step : Lin.step setting code state = some (.running state')) : Inv code state' := by
  constructor
  · intro q instr pc noLabel hq d op lhs rhs e lhsNe rhsNe
    subst e
    have noLabel' : NoLabelAt code state'.pc := by
      rw [pc]
      exact noLabel
    have from_ := step_from step noLabel'
    have at_ : code[state.pc]? = some (.bin d op lhs rhs) := by
      rw [show state.pc = q by omega]
      exact hq
    rw [step_bin setting at_] at step
    cases step
    simp only [setVal, ↓reduceIte, eval_setVal lhsNe, eval_setVal rhsNe]
  · intro q pc noLabel u index m t lhs rhs h2 h1 tu indexU indexT
    have noLabel' : NoLabelAt code state'.pc := by
      rw [pc]
      exact noLabel
    have from_ := step_from step noLabel'
    have at_ : code[state.pc]? = some (.bin t .add lhs rhs) := by
      rw [show state.pc = q + 1 by omega]
      exact h1
    have product :=
      inv.one q _ (by omega)
        (fun l h => by
          rw [h1] at h
          cases h)
        h2 u .mul index (.imm m) rfl indexU (fun h => by cases h)
    dsimp only [BinOp.eval] at product
    rw [step_bin setting at_] at step
    cases step
    simp only [eval_setVal indexT, setVal, Ne.symm tu, ↓reduceIte]
    exact product

/-- From a state where `Inv` holds, the fused code runs every number of steps as the old code. -/
private theorem runSteps_fuse (setting : Setting L width) (code : List (Instr L)) :
    ∀ (steps : Nat) (state : State L width),
      Inv code state →
        runSteps setting (fuseIndex code) steps (.running state) =
          runSteps setting code steps (.running state)
  | 0, _, _ => rfl
  | steps + 1, state, inv => by
    simp only [runSteps, step_fuse setting inv]
    cases h : Lin.step setting code state with
    | none => rfl
    | some config =>
      cases config with
      | returned outcome => simp
      | running state' => exact runSteps_fuse setting code steps state' (inv_step setting inv h)

/-- Indexing the element accesses keeps every run, so the function returns exactly what the
original function returns. -/
public theorem fuseIndexFn_runs (setting : Setting L width) (fn : Fn L) (call : CallInputs width)
    (out : Returned width) :
    (fuseIndexFn fn).Runs setting call.args call.mem call.world out ↔
      fn.Runs setting call.args call.mem call.world out := by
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
    | some
      state =>
      have pc : state.pc = 0 := by
        unfold Fn.entry at h
        obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      simp only [Option.bind_some, fuseIndexFn]
      rw [runSteps_fuse setting fn.code steps state (inv_entry _ _ pc)]
  rw [Fn.Runs, Fn.Runs, show (fuseIndexFn fn).results = fn.results from rfl]
  simp only [run]

/-- Indexing element accesses as a pass of the optimiser, on words of `width` bits. -/
public def fuseIndexPass (width : Nat) : Opt.Pass width where
  name := "indexed"
  run fn := fuseIndex fn.code
  trust := .proved fun fn setting call out runs => (fuseIndexFn_runs setting fn call out).mpr runs

end Simulation

end Millipede.Backend
