module

public import Millipede.Backend.LinStep
import Millipede.Compile.LinTicks

/-!
# Copy propagation

After `mov d s`, slot `d` holds the word slot `s` holds until either is written again, so an
instruction in that stretch may read `s` in place of `d`. Once every read of `d` reads `s`, the
move is dead, and register allocation drops it.

`propagateCopies` finds, for each instruction, the copies that hold before it, `Copies`: a pair
`(d, s)` says that `d` holds the word `s` holds. It finds them with one forward pass,
`analyseCopies`, which meets the copies of a label's predecessors when all of them come before it
and assumes nothing at a label a later jump reaches. Then `checkCopies` checks that the copies
before each instruction hold after each of its predecessors, and only then does the pass replace
each slot an instruction reads by its source. The analysis is unproved and the check is proved.

`propagateCopies_keeps` says that what a function returns, the function with its copies
propagated returns too: the two codes run in step from the same states, `runSteps_copies`. The
pass keeps every instruction's kind, its destinations, labels and ticks, so the code keeps its
length and its costs.
-/

namespace Millipede.Backend

open Millipede.Lin

/-- The copies known before an instruction: a pair `(d, s)` says that slot `d` holds the word that
slot `s` holds. -/
public abbrev Copies :=
  List (Nat × Nat)

/-- The slot to read in place of `x`: the source of the first copy into `x`, or `x` itself. -/
@[expose] public def Copies.source : Copies → Nat → Nat
  | [], x => x
  | (d, s) :: rest, x => if d = x then s else Copies.source rest x

/-- An operand with its slot replaced by the slot's source. -/
@[expose] public def Copies.operand (copies : Copies) : Operand Nat → Operand Nat
  | .loc x => .loc (copies.source x)
  | .imm value => .imm value

/-- An instruction with every slot it reads replaced by the slot's source. -/
@[expose] public def Copies.instr (copies : Copies) : Instr Nat → Instr Nat
  | .mov dst src => .mov dst (copies.operand src)
  | .bin dst op lhs rhs => .bin dst op (copies.operand lhs) (copies.operand rhs)
  | .load dst w addr offset => .load dst w (copies.operand addr) offset
  | .loadIdx dst w base index scale offset =>
    .loadIdx dst w (copies.operand base) (copies.operand index) scale offset
  | .store w addr offset src => .store w (copies.operand addr) offset (copies.operand src)
  | .storeIdx w base index scale offset src =>
    .storeIdx w (copies.operand base) (copies.operand index) scale offset (copies.operand src)
  | .call sym args dsts cCall => .call sym (args.map copies.operand) dsts cCall
  | .syscall args dst => .syscall (args.map copies.operand) dst
  | .jnz cond l => .jnz (copies.operand cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (copies.operand lhs) (copies.operand rhs) l
  | .ret vals => .ret (vals.map copies.operand)
  | instr@(.frameAddr ..) | instr@(.label _) | instr@(.jmp _) | instr@(.tick _) => instr

/-- The copies that neither name a slot of `dsts`. -/
@[expose] public def Copies.kill (copies : Copies) (dsts : List Nat) : Copies :=
  copies.filter fun (d, s) => !dsts.contains d && !dsts.contains s

/-- The most copies the pass keeps before an instruction, which bounds its time per
instruction. -/
@[expose] public def maxCopies : Nat :=
  32

/-- The copies that hold after `instr` runs, given those that hold before it. A call may destroy
any slot, and a move adds a copy. -/
@[expose] public def Copies.after (copies : Copies) : Instr Nat → Copies
  | .call _ _ _ _ => []
  | .mov dst (.loc src) =>
    if dst = src then copies.kill [dst] else ((dst, src) :: copies.kill [dst]).take maxCopies
  | instr => copies.kill (defsOf instr)

/-- The copies before the instruction at `pc`, none past the end of the list. -/
@[expose] public def copiesAt (facts : List Copies) (pc : Nat) : Copies :=
  facts.getD pc []

/-- Check that no copy is assumed at the entry and that the copies before each instruction hold
after each instruction that may run before it. -/
@[expose] public def checkCopies (code : List (Instr Nat)) (facts : List Copies) : Bool :=
  (copiesAt facts 0).isEmpty &&
    code.zipIdx.all fun (instr, pc) =>
      let out : Copies := (copiesAt facts pc).after ((copiesAt facts pc).instr instr)
      (successors code pc instr).all fun q => (copiesAt facts q).all out.contains

/-- The code with the slots each instruction reads replaced by their sources before it. -/
@[expose] public def rewriteCopies (facts : List Copies) (code : List (Instr Nat)) : List (Instr Nat) :=
  code.mapIdx fun pc instr => (copiesAt facts pc).instr instr

/-! ## The analysis -/

/-- The copies of both lists. -/
@[expose] public def Copies.meet (a b : Copies) : Copies :=
  a.filter b.contains

/-- The copies before each instruction, by one forward pass: a label that a later jump reaches
starts with none, and any other instruction with the copies all its earlier predecessors
leave. This is unproved, and `checkCopies` checks its result. -/
@[expose] public def analyseCopies (code : List (Instr Nat)) : List Copies :=
  let n : Nat := code.length
  let indexed : List (Instr Nat × Nat) := code.zipIdx
  -- the indices a jump reaches from itself or an instruction after it
  let back : Array Bool :=
    indexed.foldl
      (fun back (instr, pc) =>
        (successors code pc instr).foldl (fun back q => if q ≤ pc then back.set! q true else back)
          back)
      (Array.replicate n false)
  -- the copies each index's earlier predecessors leave, met so far
  let start : Array (Option Copies) := (Array.replicate n none).set! 0 (some [])
  let (_, facts) :=
    indexed.foldl
      (fun (incoming, facts) (instr, pc) =>
        let here : Copies := if back.getD pc false then [] else (incoming.getD pc none).getD []
        let out : Copies := here.after (here.instr instr)
        let incoming :=
          (successors code pc instr).foldl
            (fun incoming q =>
              if pc < q then
                incoming.modify q fun
                  | none => some out
                  | some old => some (old.meet out)
              else incoming)
            incoming
        (incoming, facts.push here))
      (start, (#[] : Array Copies))
  facts.toList

/-- The code with its copies propagated, when the check accepts the analysis. -/
@[expose] public def propagateCopies (code : List (Instr Nat)) : List (Instr Nat) :=
  let facts : List Copies := analyseCopies code
  if checkCopies code facts then rewriteCopies facts code else code

/-! ## Soundness -/

section Soundness

variable {width : Nat}

/-- Every copy holds under the valuation `vals`. -/
public def Copies.Hold (vals : Nat → Word width) (copies : Copies) : Prop :=
  ∀ d s, (d, s) ∈ copies → vals d = vals s

/-- The source of a slot holds the slot's word. -/
private theorem Copies.source_eq {vals : Nat → Word width} {copies : Copies} (hold : copies.Hold vals)
    (x : Nat) : vals (copies.source x) = vals x := by
  induction copies with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨d, s⟩ := p
    simp only [Copies.source]
    split
    · subst_vars; exact (hold _ _ (.head _)).symm
    · exact ih fun d s mem => hold d s (.tail _ mem)

/-- An operand with its slot replaced by its source denotes the same word. -/
public theorem Copies.eval_operand {vals : Nat → Word width} {copies : Copies} (hold : copies.Hold vals)
    (op : Operand Nat) : Operand.eval vals (copies.operand op) = Operand.eval vals op := by
  cases op <;> simp [Copies.operand, Operand.eval, copies.source_eq hold]

/-- Operands with their slots replaced by their sources denote the same words. -/
public theorem Copies.evalList_operand {vals : Nat → Word width} {copies : Copies}
    (hold : copies.Hold vals) (ops : List (Operand Nat)) :
    Operand.evalList vals (ops.map copies.operand) = Operand.evalList vals ops := by
  simp [Operand.evalList, Function.comp_def, copies.eval_operand hold]

/-- Replacing slots by their sources keeps the labels. -/
private theorem Copies.labelOf_instr (copies : Copies) (instr : Instr Nat) :
    labelOf (copies.instr instr) = labelOf instr := by cases instr <;> rfl

/-- The rewritten code keeps every instruction's index, with its slots replaced. -/
private theorem rewriteCopies_get (facts : List Copies) (code : List (Instr Nat)) (pc : Nat) :
    (rewriteCopies facts code)[pc]? = code[pc]?.map ((copiesAt facts pc).instr) := by
  simp [rewriteCopies, List.getElem?_mapIdx]

/-- The rewritten code keeps every label where it was. -/
private theorem rewriteCopies_labels (facts : List Copies) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteCopies facts code) l = findLabel code l := by
  refine (findLabel_congr ?_ l).symm
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, rewriteCopies_get, Option.map_map, Function.comp_def,
    Copies.labelOf_instr]

-- the setting a run is judged against
variable (setting : Setting Nat width)

/-- **A step of the rewritten code is the step of the old code** from a state where the copies
before the instruction hold. -/
private theorem step_copies {facts : List Copies} {code : List (Instr Nat)} {state : State Nat width}
    (hold : (copiesAt facts state.pc).Hold state.vals) :
    step setting (rewriteCopies facts code) state = step setting code state := by
  have labels := rewriteCopies_labels facts code
  unfold step
  rw [rewriteCopies_get]
  cases code[state.pc]? with
  | none => rfl
  | some instr =>
    rw [Option.map_some]
    cases instr with
    | frameAddr
    | label
    | tick => rfl
    | _ =>
      simp only [Copies.instr, Copies.eval_operand hold, Copies.evalList_operand hold, State.jump,
        labels]

/-- A step that keeps running goes to a successor of its instruction. -/
public theorem step_successor {code : List (Instr Nat)} {state state' : State Nat width}
    (h : step setting code state = some (.running state')) :
    ∃ instr, code[state.pc]? = some instr ∧ state'.pc ∈ successors code state.pc instr := by
  obtain ⟨instr, hi, mem, -⟩ := step_running h
  refine ⟨instr, hi, ?_⟩
  cases instr <;> exact mem

/-- The copies that name no slot whose word changes keep holding. -/
private theorem Copies.hold_kill {vals vals' : Nat → Word width} {copies : Copies} (hold : copies.Hold vals)
    {dsts : List Nat} (same : ∀ l, l ∉ dsts → vals' l = vals l) :
    (copies.kill dsts).Hold vals' := by
  intro d s mem
  simp only [Copies.kill, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at mem
  obtain ⟨mem, nd, ns⟩ := mem
  rw [same d (by simpa using nd), same s (by simpa using ns)]
  exact hold d s mem

/-- **The copies after an instruction hold after it runs**, when those before it held. -/
private theorem Copies.hold_after {code : List (Instr Nat)} {state state' : State Nat width}
    {copies : Copies} {instr : Instr Nat} (hold : copies.Hold state.vals)
    (hi : code[state.pc]? = some instr) (h : step setting code state = some (.running state')) :
    (copies.after instr).Hold state'.vals := by
  -- an instruction that sets the location `dst` to `value`
  have set :
    ∀ dst (value : Word width),
      state'.vals = setVal state.vals dst value → (copies.kill [dst]).Hold state'.vals :=
    fun dst value eq =>
    copies.hold_kill hold fun l nl => by
      have ne : l ≠ dst := fun e => nl (e ▸ List.mem_singleton.mpr rfl)
      rw [eq]; simp only [setVal, ne, ↓reduceIte]
  -- an instruction that sets no location
  have keep : state'.vals = state.vals → ∀ dsts, (copies.kill dsts).Hold state'.vals := fun eq _ =>
    copies.hold_kill hold fun l _ => by rw [eq]
  -- a conditional jump leaves all slots unchanged
  have jumpOrFall :
    ∀ {cond : Prop} [Decidable cond] {l : Nat},
      (if cond then state.jump code l else some (state.next state.vals)) = some (.running state') →
        ∀ dsts, (copies.kill dsts).Hold state'.vals := by
    intro cond _ l hb dsts
    split at hb
    · obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp hb
      cases eq; exact keep rfl dsts
    · cases hb; exact keep rfl dsts
  cases instr with
  | mov dst src =>
    rw [step_mov setting hi] at h; cases h
    cases src with
    | imm _ => exact set dst _ rfl
    | loc src =>
      simp only [Copies.after]
      split
      · exact set dst _ rfl
      · rename_i ne
        intro d s mem
        rcases List.mem_cons.mp (List.mem_of_mem_take mem) with eq | mem
        · cases eq; simp only [setVal, ↓reduceIte, Operand.eval, Ne.symm ne]
        · exact set dst _ rfl d s mem
  | bin dst _ _ _ =>
    rw [step_bin setting hi] at h; cases h; exact set dst _ rfl
  | frameAddr dst _ =>
    rw [step_frameAddr setting hi] at h; cases h; exact set dst _ rfl
  | load dst _ _ _ =>
    rw [step_load setting hi] at h; obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
    exact set dst _ rfl
  | loadIdx dst _ _ _ _ _ =>
    rw [step_loadIdx setting hi] at h; obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
    exact set dst _ rfl
  | store _ _ _ _ =>
    rw [step_store setting hi] at h; obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
    exact keep rfl _
  | storeIdx _ _ _ _ _ _ =>
    rw [step_storeIdx setting hi] at h; obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
    exact keep rfl _
  | call _ _ _ _ =>
    intro _ _ mem; cases mem
  | syscall _ dst =>
    rw [step_syscall setting hi] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, set', eq⟩ := Option.map_eq_some_iff.mp h; cases eq
    exact copies.hold_kill hold fun l nl => setVals_other set' (by simpa [defsOf] using nl)
  | label _ =>
    rw [step_label setting hi] at h; cases h; exact keep rfl _
  | tick _ =>
    rw [step_tick setting hi] at h; cases h; exact keep rfl _
  | jmp _ =>
    rw [step_jmp setting hi] at h; obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
    exact keep rfl _
  | jnz _ _ =>
    rw [step_jnz setting hi] at h; exact jumpOrFall h _
  | jcmp _ _ _ _ =>
    rw [step_jcmp setting hi] at h; exact jumpOrFall h _
  | ret _ =>
    rw [step_ret setting hi] at h; cases h

/-- When the check accepts, the copies before each instruction a step reaches hold after it. -/
private theorem hold_next {code : List (Instr Nat)} {facts : List Copies}
    (ok : checkCopies code facts = true) {state state' : State Nat width}
    (hold : (copiesAt facts state.pc).Hold state.vals)
    (h : step setting code state = some (.running state')) :
    (copiesAt facts state'.pc).Hold state'.vals := by
  obtain ⟨instr, hi, succ⟩ := step_successor setting h
  have h' : step setting (rewriteCopies facts code) state = some (.running state') := by
    rw [step_copies setting hold, h]
  have hi' :
    (rewriteCopies facts code)[state.pc]? = some ((copiesAt facts state.pc).instr instr) := by
    rw [rewriteCopies_get, hi]; rfl
  have after := (copiesAt facts state.pc).hold_after setting hold hi' h'
  simp only [checkCopies, Bool.and_eq_true, List.all_eq_true] at ok
  intro d s mem
  have :=
    ok.2 (instr, state.pc)
      (by
        simp only [List.mem_iff_getElem?, List.getElem?_zipIdx, Option.map_eq_some_iff,
          Prod.mk.injEq]
        exact ⟨state.pc, instr, hi, rfl, by simp⟩)
      state'.pc succ (d, s) mem
  simp only [List.contains_iff_mem] at this
  exact after d s this

/-- **The rewritten code runs as the old code** from a state where the copies before the
instruction hold, when the check accepts. -/
private theorem runSteps_copies {code : List (Instr Nat)} {facts : List Copies}
    (ok : checkCopies code facts = true) (steps : Nat) :
    ∀ state : State Nat width,
      (copiesAt facts state.pc).Hold state.vals →
        runSteps setting (rewriteCopies facts code) steps (.running state) =
          runSteps setting code steps (.running state) := by
  induction steps with
  | zero =>
    intro _ _; rfl
  | succ steps ih =>
    intro state hold
    simp only [runSteps, step_copies setting hold]
    split
    · rfl
    · rename_i config stepped
      cases config with
      | running state' => exact ih state' (hold_next setting ok hold stepped)
      | returned out => simp

end Soundness

/-- **What a function returns, it returns with its copies propagated.** -/
public theorem propagateCopies_keeps {width : Nat} (fn : Fn Nat) (setting : Setting Nat width)
    (call : CallInputs width) (out : Returned width)
    (runs : fn.Runs setting call.args call.mem call.world out) :
    ({ fn with code := propagateCopies fn.code } : Fn Nat).Runs setting call.args call.mem
      call.world out := by
  simp only [propagateCopies]
  split
  · rename_i ok
    obtain ⟨⟨steps, ran⟩, results⟩ := runs
    refine ⟨⟨steps, ?_⟩, results⟩
    simp only [Fn.run, Fn.entry] at ran ⊢
    cases hentry : enterFrame call.mem setting.dataAddr fn.dataBytes <;>
      simp only [hentry, Option.bind_none, Option.bind_some, reduceCtorEq] at ran ⊢
    cases hvals : setVals (setting.junk 0) fn.params call.args <;>
      simp only [hvals, Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
        reduceCtorEq] at ran ⊢
    rw [runSteps_copies setting ok steps _
        (fun d s mem => by
          simp only [checkCopies, Bool.and_eq_true, List.isEmpty_iff] at ok
          simp [ok.1] at mem)]
    exact ran
  · exact runs

end Millipede.Backend
