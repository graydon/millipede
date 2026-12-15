module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Constant folding

`foldCode` folds constants in a Lin function. Walking the code in order, it keeps the slots known
to hold a constant, `Facts`, and forgets them all at a call. The pass gives the same code at every
width of a word, so it folds only what has one value at every width. A `bin` whose operands are
known becomes a `mov` of its value when `foldBin` finds one: an addition, a product, a bitwise
operation, or a subtraction that does not wrap. A conditional jump on a known zero, or a comparison
of two equal constants, becomes `jmp` or `tick 0`. A known slot that an operand reads is replaced by
its constant when the constant is below `substLimit`. Every instruction keeps its index, so the labels stay where they were and every
`tick` stays, and allocation then drops a `mov` whose slot is no longer read.

At a label the walk starts from the facts that `guess` finds on every jump to the label and on the
instruction falling into it, when every such jump comes before the label, and from none otherwise.
`hintsOk` checks those facts against the code, and when it refuses, the pass keeps no facts across
any label, so the guess is not trusted.

`foldFn_keeps` says that the folded function returns what the function returns. Its proof keeps
the invariant that the facts at the current index hold of the slots, which `factsAt` computes and
`holds_step` maintains from what `hintsOk` checks, and under it one step of the folded code is one
step of the old (`step_fold`).
-/

@[expose] public section

namespace Millipede.Backend.ConstFold

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Slots known to hold a constant, each with the number whose word it holds. This is data. -/
abbrev Facts := List (Nat × Nat)

/-- The number a slot is known to hold, from the first fact about it. -/
def Facts.find : Facts → Nat → Option Nat
  | [], _ => none
  | (key, value) :: rest, slot => if key = slot then some value else Facts.find rest slot

/-- The facts without the slot `slot`. -/
def Facts.erase : Facts → Nat → Facts
  | [], _ => []
  | (key, value) :: rest, slot =>
    if key = slot then Facts.erase rest slot else (key, value) :: Facts.erase rest slot

/-- Whether every fact of `facts` is a fact of `facts'`. -/
def Facts.within (facts facts' : Facts) : Bool :=
  facts.all fun (slot, value) => facts'.find slot == some value

/-- The facts of both. -/
def Facts.meet (facts facts' : Facts) : Facts :=
  facts.filter fun (slot, value) => facts'.find slot == some value

/-- The most facts kept, so that the pass stays linear in the size of a function. -/
def factLimit : Nat := 32

/-- The label an instruction may jump to. -/
def jumpTarget : Instr Nat → Option Nat
  | .jmp l | .jnz _ l | .jcmp _ _ _ l => some l
  | _ => none

/-- Whether an instruction may go on to the next one. -/
def fallsThrough : Instr Nat → Bool
  | .jmp _ | .ret _ => false
  | _ => true

/-- The number whose word an operand is known to hold. -/
def known (facts : Facts) : Operand Nat → Option Nat
  | .imm value => some value
  | .loc slot => facts.find slot

/-- The largest constant, plus one, that replaces a slot in an operand. Every target encodes a
constant below it in the instruction that reads it, and a larger one may cost an instruction at
each use where the slot cost a register. -/
def substLimit : Nat := 2 ^ 11

/-- An operand with a known slot replaced by its constant, when the constant is small. -/
def subst (facts : Facts) : Operand Nat → Operand Nat
  | .imm value => .imm value
  | .loc slot =>
    match facts.find slot with
    | some value => if value < substLimit then .imm value else .loc slot
    | none => .loc slot

section Pass

/-- The largest number, plus one, that folding gives, so that a folded constant fits a word of
every target. -/
def foldLimit : Nat := 2 ^ 64

/-- The number whose word `op` gives on the words of two numbers at every width, for the
operations whose result does not depend on the width: addition, multiplication, the bitwise
operations, and subtraction that does not wrap. Wrapping, shifts, division and comparisons give
different words at different widths, so they are not folded. -/
def foldBin (op : BinOp) (lhs rhs : Nat) : Option Nat :=
  (match op with
   | .add => some (lhs + rhs)
   | .mul => some (lhs * rhs)
   | .band => some (lhs &&& rhs)
   | .bor => some (lhs ||| rhs)
   | .bxor => some (lhs ^^^ rhs)
   | .sub => if rhs ≤ lhs then some (lhs - rhs) else none
   | _ => none).filter (· < foldLimit)

/-- Whether a comparison holds of two equal words, which it does at every width. -/
def onEqual : Cmp → Bool
  | .eq | .ule | .uge => true
  | .ne | .ult | .ugt => false

/-- The facts before an instruction, given the facts at each label, `hints`, and those flowing
from the instruction before it. -/
def entry (hints : Nat → Facts) (facts : Facts) : Instr Nat → Facts
  | .label l => hints l
  | _ => facts

/-- The facts after an instruction that falls through, given the facts before it. -/
def transfer (facts : Facts) : Instr Nat → Facts
  | .mov dst src =>
    match known facts src with
    | some value => ((dst, value) :: facts.erase dst).take factLimit
    | none => facts.erase dst
  | .bin dst op lhs rhs =>
    match (known facts lhs).bind fun a => (known facts rhs).bind (foldBin op a) with
    | some value => ((dst, value) :: facts.erase dst).take factLimit
    | none => facts.erase dst
  | .frameAddr dst _ => facts.erase dst
  | .load dst _ _ _ => facts.erase dst
  | .call _ _ _ => []
  | .syscall _ _ => []
  | _ => facts

/-- An instruction rewritten under the facts before it. -/
def rewrite (facts : Facts) : Instr Nat → Instr Nat
  | .mov dst src => .mov dst (subst facts src)
  | .bin dst op lhs rhs =>
    match (known facts lhs).bind fun a => (known facts rhs).bind (foldBin op a) with
    | some value => .mov dst (.imm value)
    | none => .bin dst op (subst facts lhs) (subst facts rhs)
  | .load dst w addr offset => .load dst w (subst facts addr) offset
  | .store w addr offset src => .store w (subst facts addr) offset (subst facts src)
  | .call sym args dsts => .call sym (args.map (subst facts)) dsts
  | .syscall args dst => .syscall (args.map (subst facts)) dst
  | .jnz cond l =>
    if known facts cond = some 0 then .tick 0 else .jnz (subst facts cond) l
  | .jcmp cmp lhs rhs l =>
    match known facts lhs, known facts rhs with
    | some a, some b =>
      if a = b then (if onEqual cmp then .jmp l else .tick 0) else .jcmp cmp lhs rhs l
    | _, _ => .jcmp cmp (subst facts lhs) (subst facts rhs) l
  | .ret vals => .ret (vals.map (subst facts))
  | instr => instr

-- the facts at each label
variable (hints : Nat → Facts)

/-- The code from one instruction on folded, given the facts that flow into it. -/
def foldFrom (facts : Facts) : List (Instr Nat) → List (Instr Nat)
  | [] => []
  | instr :: rest =>
    rewrite (entry hints facts instr) instr ::
      foldFrom (transfer (entry hints facts instr) instr) rest

/-- The facts before the instruction at an index, given those that flow into the code. -/
def factsAt (facts : Facts) : List (Instr Nat) → Nat → Facts
  | [], _ => facts
  | instr :: _, 0 => entry hints facts instr
  | instr :: rest, pc + 1 => factsAt (transfer (entry hints facts instr) instr) rest pc

/-- Check the facts at each label from one instruction on, given the facts that flow into it:
those at a label hold on each jump to it and on the instruction that falls into it. -/
def hintsOkFrom (facts : Facts) : List (Instr Nat) → Bool
  | [] => true
  | instr :: rest =>
    let here : Facts := entry hints facts instr
    let after : Facts := transfer here instr
    (match jumpTarget instr with
     | some l => (hints l).within here
     | none => true) &&
    (match rest with
     | .label l :: _ => !fallsThrough instr || (hints l).within after
     | _ => true) &&
    hintsOkFrom after rest

/-- Check the facts at each label of a function's code, where no facts hold at the entry. -/
def hintsOk (code : List (Instr Nat)) : Bool :=
  (match code with
   | .label l :: _ => (hints l).isEmpty
   | _ => true) && hintsOkFrom hints [] code

end Pass

/-! ## Guessing the facts at labels -/

/-- The labels some jump at or after the label reaches, collected from one instruction on, given
the labels before it. -/
def backTargets (seen : List Nat) : List (Instr Nat) → List Nat
  | [] => []
  | instr :: rest =>
    match instr, jumpTarget instr with
    | .label l, _ => backTargets (l :: seen) rest
    | _, some l => if seen.contains l then l :: backTargets seen rest else backTargets seen rest
    | _, none => backTargets seen rest

/-- What the guess keeps while it walks the code. This is data. -/
structure Guess where
  /-- the facts at each label passed -/
  labels : List (Nat × Facts)
  /-- the meet of the facts at the jumps passed, for each label they reach -/
  jumps : List (Nat × Facts)

/-- The entry of an association list for a key. -/
def findEntry {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (key, value) :: rest, k => if key = k then some value else findEntry rest k

/-- The facts at each label: the meet of those on the jumps to it and on the instruction falling
into it, or none when a jump to it comes after it. -/
def guessFrom (back : List Nat) (guess : Guess) (facts : Facts) (falls : Bool) :
    List (Instr Nat) → List (Nat × Facts)
  | [] => guess.labels
  | instr :: rest =>
    let here : Facts :=
      match instr with
      | .label l =>
        if back.contains l then []
        else match findEntry guess.jumps l, falls with
          | some jumped, true => jumped.meet facts
          | some jumped, false => jumped
          | none, true => facts
          | none, false => []
      | _ => facts
    let labels := match instr with
      | .label l => (l, here) :: guess.labels
      | _ => guess.labels
    let jumps := match jumpTarget instr with
      | some l => (l, match findEntry guess.jumps l with
                      | some jumped => jumped.meet here
                      | none => here) :: guess.jumps
      | none => guess.jumps
    guessFrom back { labels, jumps } (transfer here instr) (fallsThrough instr) rest

/-- The facts the pass assumes at each label, before `hintsOk` checks them. -/
def guess (code : List (Instr Nat)) : Nat → Facts :=
  let labels := guessFrom (backTargets [] code) { labels := [], jumps := [] } [] true code
  fun l => (findEntry labels l).getD []

/-- A function's code with its constants folded, at the guessed facts when `hintsOk` accepts them
and at no facts at labels otherwise. -/
def foldCode (code : List (Instr Nat)) : List (Instr Nat) :=
  let hints := guess code
  foldFrom (if hintsOk hints code then hints else fun _ => []) [] code

/-- The pass, proved by `foldFn_keeps`. -/
def foldFn (fn : Fn Nat) : List (Instr Nat) := foldCode fn.code

/-! ## Facts about the code -/

section Code

variable {width : Nat} {hints : Nat → Facts}

/-- The folded instruction at an index is the old one rewritten under the facts there. -/
theorem foldFrom_get (facts : Facts) (code : List (Instr Nat)) (pc : Nat) :
    (foldFrom hints facts code)[pc]? =
      code[pc]?.map (rewrite (factsAt hints facts code pc)) := by
  induction code generalizing facts pc with
  | nil => simp [foldFrom]
  | cons instr rest ih => cases pc <;> simp [foldFrom, factsAt, ih]

/-- A label is rewritten to itself, and nothing else is rewritten to a label. -/
theorem labelOf_rewrite (facts : Facts) (instr : Instr Nat) :
    labelOf (rewrite facts instr) = labelOf instr := by
  cases instr <;> simp only [rewrite] <;> (try split) <;> (try split) <;> (try split) <;> rfl

/-- Folding keeps every label where it was. -/
theorem foldFrom_labels (facts : Facts) (code : List (Instr Nat)) :
    code.map labelOf = (foldFrom hints facts code).map labelOf := by
  induction code generalizing facts with
  | nil => rfl
  | cons instr rest ih => simp [foldFrom, labelOf_rewrite, ← ih]

/-- The facts at a label are those the hints give it. -/
theorem factsAt_label {facts : Facts} {code : List (Instr Nat)} {pc l : Nat}
    (h : code[pc]? = some (.label l)) : factsAt hints facts code pc = hints l := by
  induction code generalizing facts pc with
  | nil => simp at h
  | cons instr rest ih => cases pc <;> simp_all [factsAt, entry]

/-- What `hintsOkFrom` checks at one index: the facts at a label it jumps to hold where it jumps,
and those at a label it falls into hold after it. -/
structure CheckedAt (hints : Nat → Facts) (facts : Facts) (code : List (Instr Nat))
    (pc : Nat) (instr : Instr Nat) : Prop where
  /-- the facts at the label it jumps to are among the facts before it -/
  jumps : ∀ l, jumpTarget instr = some l →
    (hints l).within (factsAt hints facts code pc) = true
  /-- the facts at the label it falls into are among the facts after it -/
  falls : ∀ l, fallsThrough instr = true → code[pc + 1]? = some (.label l) →
    (hints l).within (transfer (factsAt hints facts code pc) instr) = true

/-- What `hintsOkFrom` checks holds at every index. -/
theorem hintsOkFrom_at {facts : Facts} {code : List (Instr Nat)}
    (ok : hintsOkFrom hints facts code = true) {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) : CheckedAt hints facts code pc instr := by
  induction code generalizing facts pc with
  | nil => simp at h
  | cons first rest ih =>
    simp only [hintsOkFrom, Bool.and_eq_true] at ok
    obtain ⟨⟨jumped, fell⟩, later⟩ := ok
    cases pc with
    | zero =>
      cases h
      refine ⟨fun l target => ?_, fun l falls next => ?_⟩
      · simpa [factsAt, target] using jumped
      · cases rest with
        | nil => simp at next
        | cons next' _ =>
          cases next
          simpa [factsAt, falls] using fell
    | succ pc =>
      have := ih later h
      exact ⟨this.jumps, this.falls⟩

end Code

/-! ## The facts hold -/

section Holds

variable {width : Nat} {hints : Nat → Facts}

/-- Every fact holds of the valuation `vals`. This is a `Prop`. -/
def Holds (facts : Facts) (vals : Nat → Word width) : Prop :=
  ∀ slot value, facts.find slot = some value → vals slot = BitVec.ofNat width value

theorem holds_nil (vals : Nat → Word width) : Holds [] vals := by
  simp [Holds, Facts.find]

theorem find_mem {facts : Facts} {slot value : Nat} (h : facts.find slot = some value) :
    (slot, value) ∈ facts := by
  induction facts with
  | nil => simp [Facts.find] at h
  | cons fact rest ih =>
    obtain ⟨key, value'⟩ := fact
    simp only [Facts.find] at h
    split at h
    · cases h; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-- Facts among facts that hold hold. -/
theorem holds_within {facts facts' : Facts} (within : facts.within facts' = true)
    {vals : Nat → Word width} (holds : Holds facts' vals) : Holds facts vals := by
  intro slot value h
  have := List.all_eq_true.mp within _ (find_mem h)
  exact holds slot value (by simpa using this)

theorem find_take {facts : Facts} {slot value n : Nat}
    (h : Facts.find (facts.take n) slot = some value) :
    facts.find slot = some value := by
  induction facts generalizing n with
  | nil => simp [Facts.find] at h
  | cons fact rest ih =>
    obtain ⟨key, value'⟩ := fact
    cases n with
    | zero => simp [Facts.find] at h
    | succ n =>
      simp only [List.take_succ_cons, Facts.find] at h ⊢
      split at h
      · simp_all
      · simp_all [ih h]

theorem find_erase (facts : Facts) (dst slot : Nat) :
    (facts.erase dst).find slot = if slot = dst then none else facts.find slot := by
  induction facts with
  | nil => simp [Facts.erase, Facts.find]
  | cons fact rest ih =>
    obtain ⟨key, value⟩ := fact
    by_cases hk : key = dst <;> by_cases hs : key = slot <;> simp_all [Facts.erase, Facts.find]

/-- Facts without `dst` hold after `dst` is set. -/
theorem holds_erase {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    (dst : Nat) (word : Word width) : Holds (facts.erase dst) (setVal vals dst word) := by
  intro slot value h
  rw [find_erase] at h
  split at h
  · cases h
  · simp only [setVal, ‹¬slot = dst›, ite_false]; exact holds slot value h

/-- Facts without `dst`, and `dst` holding a constant, hold after `dst` is set to it. -/
theorem holds_set {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    (dst value : Nat) : Holds (((dst, value) :: facts.erase dst).take factLimit)
      (setVal vals dst (BitVec.ofNat width value)) := by
  intro slot value' h
  replace h := find_take h
  by_cases hs : slot = dst
  · subst hs; simp_all [Facts.find, setVal]
  · simp only [Facts.find, Ne.symm hs, ite_false] at h
    exact holds_erase holds dst _ slot value' h

/-- A known operand denotes the word of its number. -/
theorem known_eval {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    {op : Operand Nat} {value : Nat} (h : known facts op = some value) :
    Operand.eval vals op = BitVec.ofNat width value := by
  cases op with
  | loc slot => exact holds slot value h
  | imm _ => cases h; rfl

/-- A folded operation gives, at every width, the word of the number `foldBin` gives. -/
theorem foldBin_eval {op : BinOp} {lhs rhs value : Nat} (h : foldBin op lhs rhs = some value) :
    op.eval (BitVec.ofNat width lhs) (BitVec.ofNat width rhs) = BitVec.ofNat width value := by
  unfold foldBin at h
  cases op <;> simp only [Option.filter_eq_some_iff, Option.some.injEq, reduceCtorEq,
    false_and] at h <;> obtain ⟨h, -⟩ := h
  all_goals try (subst h; simp [BinOp.eval, BitVec.ofNat_add, BitVec.ofNat_mul])
  -- subtraction that does not wrap
  split at h
  · rename_i le
    cases h
    have sum : BitVec.ofNat width lhs = BitVec.ofNat width (lhs - rhs) + BitVec.ofNat width rhs := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel le]
    simp [BinOp.eval, sum, BitVec.add_sub_cancel]
  · cases h

/-- A `bin` whose operands are known and fold gives the word of the folded number. -/
theorem bin_eval {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    {op : BinOp} {lhs rhs : Operand Nat} {value : Nat}
    (h : ((known facts lhs).bind fun a => (known facts rhs).bind (foldBin op a)) = some value) :
    op.eval (Operand.eval vals lhs) (Operand.eval vals rhs) = BitVec.ofNat width value := by
  obtain ⟨a, knownA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, knownB, h⟩ := Option.bind_eq_some_iff.mp h
  rw [known_eval holds knownA, known_eval holds knownB, foldBin_eval h]

/-- A comparison of a word with itself holds as `onEqual` says. -/
theorem cmp_eval_self (cmp : Cmp) (word : Word width) : cmp.eval word word = onEqual cmp := by
  cases cmp <;> simp [Cmp.eval, onEqual]

/-- Replacing known slots by their constants keeps the word of an operand. -/
theorem subst_eval {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    (op : Operand Nat) : Operand.eval vals (subst facts op) = Operand.eval vals op := by
  cases op with
  | imm _ => rfl
  | loc slot =>
    simp only [subst]
    split
    · rename_i value h
      split
      · exact (holds slot value h).symm
      · rfl
    · rfl

theorem subst_evalList {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    (ops : List (Operand Nat)) :
    Operand.evalList vals (ops.map (subst facts)) = Operand.evalList vals ops := by
  simp [Operand.evalList, Function.comp_def, subst_eval holds]

/-- Where the next instruction is not a label, the facts after an instruction are those that flow
from it. -/
theorem factsAt_next {facts : Facts} {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) (notLabel : ∀ l, code[pc + 1]? ≠ some (.label l)) :
    factsAt hints facts code (pc + 1) =
      transfer (factsAt hints facts code pc) instr := by
  induction code generalizing facts pc with
  | nil => simp at h
  | cons first rest ih =>
    cases pc with
    | zero =>
      cases h
      cases rest with
      | nil => rfl
      | cons next _ => cases next <;> simp_all [factsAt, entry]
    | succ pc => exact ih h notLabel

/-- **The facts after an instruction that falls through hold at the next index**, where they are
those that flow from it or, at a label, those `hintsOk` checked are among them. -/
theorem factsAt_succ {facts : Facts} {code : List (Instr Nat)}
    (ok : hintsOkFrom hints facts code = true) {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) (falls : fallsThrough instr = true) {vals : Nat → Word width}
    (holds : Holds (transfer (factsAt hints facts code pc) instr) vals) :
    Holds (factsAt hints facts code (pc + 1)) vals := by
  by_cases label : ∃ l, code[pc + 1]? = some (.label l)
  · obtain ⟨l, hl⟩ := label
    rw [factsAt_label hl]
    exact holds_within ((hintsOkFrom_at ok h).falls l falls hl) holds
  · rw [factsAt_next h fun l hl => label ⟨l, hl⟩]
    exact holds

/-- **The facts at the label a jump reaches hold**, because `hintsOk` checked they are among the
facts at the jump. -/
theorem holds_jump {code : List (Instr Nat)} (ok : hintsOkFrom hints [] code = true)
    {pc l target : Nat} {instr : Instr Nat} (h : code[pc]? = some instr)
    (jumps : jumpTarget instr = some l) (found : findLabel code l = some target)
    {vals : Nat → Word width} (holds : Holds (factsAt hints [] code pc) vals) :
    Holds (factsAt hints [] code target) vals := by
  rw [factsAt_label (findLabel_get found)]
  exact holds_within ((hintsOkFrom_at ok h).jumps l jumps) holds

/-- A step from a state where the facts hold reaches a state where they hold. -/
theorem holds_step (setting : Setting Nat width) (code : List (Instr Nat))
    (ok : hintsOkFrom hints [] code = true) {state state' : State Nat width}
    (holds : Holds (factsAt hints [] code state.pc) state.vals)
    (h : step setting code state = some (.running state')) :
    Holds (factsAt hints [] code state'.pc) state'.vals := by
  cases hi : code[state.pc]? with
  | none => rw [step_none setting hi] at h; cases h
  | some instr =>
  -- what the instruction sets, against what the facts after it or at its label say
  cases instr
  case mov dst src =>
    rw [step_mov setting hi] at h
    cases h
    refine factsAt_succ ok hi rfl ?_
    simp only [transfer]
    split
    · rename_i value known
      rw [known_eval holds known]
      exact holds_set holds dst value
    · exact holds_erase holds dst _
  case bin dst op lhs rhs =>
    rw [step_bin setting hi] at h
    cases h
    refine factsAt_succ ok hi rfl ?_
    simp only [transfer]
    split
    · rename_i value folded
      rw [bin_eval holds folded]
      exact holds_set holds dst value
    · exact holds_erase holds dst _
  case frameAddr dst offset =>
    rw [step_frameAddr setting hi] at h
    cases h
    exact factsAt_succ ok hi rfl (holds_erase holds dst _)
  case load dst w addr offset =>
    rw [step_load setting hi] at h
    obtain ⟨value, -, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact factsAt_succ ok hi rfl (holds_erase holds dst _)
  case store w addr offset src =>
    rw [step_store setting hi] at h
    obtain ⟨mem, -, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact factsAt_succ ok hi rfl holds
  case call =>
    rw [step_call setting hi] at h
    obtain ⟨outcome, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vals, -, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact factsAt_succ ok hi rfl (holds_nil _)
  case syscall =>
    rw [step_syscall setting hi] at h
    obtain ⟨outcome, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vals, -, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact factsAt_succ ok hi rfl (holds_nil _)
  case label =>
    rw [step_label setting hi] at h
    cases h
    exact factsAt_succ ok hi rfl holds
  case tick =>
    rw [step_tick setting hi] at h
    cases h
    exact factsAt_succ ok hi rfl holds
  case jmp l =>
    rw [step_jmp setting hi] at h
    obtain ⟨target, found, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact holds_jump ok hi rfl found holds
  case jnz cond l =>
    rw [step_jnz setting hi] at h
    split at h
    · obtain ⟨target, found, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact holds_jump ok hi rfl found holds
    · cases h
      exact factsAt_succ ok hi rfl holds
  case jcmp cmp lhs rhs l =>
    rw [step_jcmp setting hi] at h
    split at h
    · obtain ⟨target, found, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact holds_jump ok hi rfl found holds
    · cases h
      exact factsAt_succ ok hi rfl holds
  case ret => rw [step_ret setting hi] at h; cases h

end Holds

/-! ## The simulation -/

section Simulation

variable {width : Nat} {hints : Nat → Facts}

/-- **Where the facts hold, one step of the folded code is one step of the old code**, because
each rewritten instruction computes, under facts that hold, what the old one computes. -/
theorem step_fold (setting : Setting Nat width) (code : List (Instr Nat)) {state : State Nat width}
    (holds : Holds (factsAt hints [] code state.pc) state.vals) :
    step setting (foldFrom hints [] code) state = step setting code state := by
  have labels : ∀ l, findLabel (foldFrom hints [] code) l = findLabel code l :=
    fun l => (findLabel_congr (foldFrom_labels [] code) l).symm
  have get := foldFrom_get (hints := hints) [] code state.pc
  cases hi : code[state.pc]? with
  | none =>
    rw [hi] at get
    rw [step_none setting get, step_none setting hi]
  | some instr =>
  rw [hi, Option.map_some] at get
  generalize factsAt hints [] code state.pc = facts at holds get
  -- an instruction the pass keeps steps alike
  have same : rewrite facts instr = instr →
      step setting (foldFrom hints [] code) state = step setting code state :=
    fun keep => step_congr setting (by rw [get, hi, keep]) labels
  cases instr
  case mov dst src =>
    simp only [rewrite] at get
    rw [step_mov setting get, step_mov setting hi, subst_eval holds]
  case bin dst op lhs rhs =>
    simp only [rewrite] at get
    split at get
    · rename_i value folded
      rw [step_mov setting get, step_bin setting hi, bin_eval holds folded]
      rfl
    · rw [step_bin setting get, step_bin setting hi, subst_eval holds, subst_eval holds]
  case load dst w addr offset =>
    simp only [rewrite] at get
    rw [step_load setting get, step_load setting hi, subst_eval holds]
  case store w addr offset src =>
    simp only [rewrite] at get
    rw [step_store setting get, step_store setting hi, subst_eval holds, subst_eval holds]
  case call sym args dsts =>
    simp only [rewrite] at get
    rw [step_call setting get, step_call setting hi, subst_evalList holds]
  case syscall args dst =>
    simp only [rewrite] at get
    rw [step_syscall setting get, step_syscall setting hi, subst_evalList holds]
  case jnz cond l =>
    simp only [rewrite] at get
    rw [step_jnz setting hi]
    split at get
    · rename_i zero
      rw [step_tick setting get, known_eval holds zero]
      simp [State.next]
    · rw [step_jnz setting get, subst_eval holds]
      simp [State.jump, labels]
  case jcmp cmp lhs rhs l =>
    simp only [rewrite] at get
    split at get
    · rename_i a b knownA knownB
      split at get
      · rename_i same
        subst same
        rw [step_jcmp setting hi, known_eval holds knownA, known_eval holds knownB,
          cmp_eval_self]
        split at get
        · rename_i onEqual
          rw [step_jmp setting get]
          simp [onEqual, State.jump, labels]
        · rename_i onEqual
          rw [step_tick setting get]
          simp [onEqual, State.next]
      · rw [step_jcmp setting get, step_jcmp setting hi]
        simp [State.jump, labels]
    · rw [step_jcmp setting get, step_jcmp setting hi, subst_eval holds, subst_eval holds]
      simp [State.jump, labels]
  case ret vals =>
    simp only [rewrite] at get
    rw [step_ret setting get, step_ret setting hi, subst_evalList holds]
  all_goals exact same rfl

/-- No facts hold at the entry, which `hintsOk` checks for a label there. -/
theorem holds_zero {code : List (Instr Nat)} (ok : hintsOk hints code = true)
    (vals : Nat → Word width) : Holds (factsAt hints [] code 0) vals := by
  cases code with
  | nil => exact holds_nil vals
  | cons instr _ =>
    cases instr
    case label l =>
      simp only [hintsOk, Bool.and_eq_true, List.isEmpty_iff] at ok
      simpa [factsAt, entry, ok.1] using holds_nil vals
    all_goals exact holds_nil vals

/-- Where the facts hold, every run of the folded code is the run of the old code. -/
theorem runSteps_fold (setting : Setting Nat width) (code : List (Instr Nat))
    (ok : hintsOkFrom hints [] code = true) (steps : Nat) :
    ∀ state : State Nat width, Holds (factsAt hints [] code state.pc) state.vals →
      runSteps setting (foldFrom hints [] code) steps (.running state) =
        runSteps setting code steps (.running state) := by
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro state holds
    simp only [runSteps, step_fold setting code holds]
    cases h : step setting code state with
    | none => rfl
    | some config =>
      cases config with
      | running state' => exact ih state' (holds_step setting code ok holds h)
      | returned _ => simp

/-- Folding at checked hints keeps every run from a function's entry. -/
theorem run_fold (fn : Fn Nat) (ok : hintsOk hints fn.code = true)
    (setting : Setting Nat width) (call : CallInputs width) (steps : Nat) :
    (Opt.withCode fn (foldFrom hints [] fn.code)).run setting call.args call.mem call.world
      steps = fn.run setting call.args call.mem call.world steps := by
  simp only [Fn.run, Fn.entry]
  cases enterFrame call.mem setting.dataAddr fn.dataBytes with
  | none => rfl
  | some entryMem =>
    cases setVals (setting.junk 0) fn.params call.args with
    | none => rfl
    | some vals =>
      simp only [Option.map_some, Option.bind_some]
      have okFrom : hintsOkFrom hints [] fn.code = true := by
        simp only [hintsOk, Bool.and_eq_true] at ok; exact ok.2
      rw [runSteps_fold setting fn.code okFrom steps _ (holds_zero ok _)]

/-- No hints at labels always pass the check. -/
theorem hintsOk_none (code : List (Instr Nat)) : hintsOk (fun _ => []) code = true := by
  have from_ : ∀ facts, hintsOkFrom (fun _ => []) facts code = true := by
    induction code with
    | nil => intro; rfl
    | cons instr rest ih =>
      intro facts
      simp only [hintsOkFrom, ih, Bool.and_true, Facts.within, List.all_nil]
      split <;> split <;> simp
  simp only [hintsOk, from_, Bool.and_true]
  split <;> simp

/-- **The folded function returns what the function returns**: at hints `hintsOk` accepts, or at
none, every run of the folded code from the entry is the run of the old code. -/
theorem foldFn_keeps (fn : Fn Nat) : Opt.Keeps width fn (Opt.withCode fn (foldFn fn)) := by
  intro setting call out runs
  obtain ⟨⟨steps, ran⟩, results⟩ := runs
  refine ⟨⟨steps, ?_⟩, results⟩
  rw [← ran]
  simp only [foldFn, foldCode]
  split
  · exact run_fold fn ‹_› setting call steps
  · exact run_fold fn (hintsOk_none fn.code) setting call steps

/-- Constant folding as a pass of the optimiser, on words of `width` bits. -/
def pass (width : Nat) : Opt.Pass width where
  name := "constants"
  run := foldFn
  trust := .proved foldFn_keeps

end Simulation

end Millipede.Backend.ConstFold
