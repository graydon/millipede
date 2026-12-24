module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Constant folding

`foldCode` folds constants in a Lin function. Walking the code in order, it keeps the slots known
to hold a constant, `Facts`, and forgets them all at a call. A `bin` whose operands are both known
becomes a `mov` of the word it computes, by `BinOp.eval` at the word width, so wrapping and the
signed operations are those of the semantics. A known slot that an operand reads is replaced by its
constant when the constant is below `substLimit`, and a conditional jump on known operands becomes
`jmp` or `tick 0`. Every instruction keeps its index, so the labels stay where they were and every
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

namespace Millipede.Backend.ConstFold

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Slots known to hold a constant, each with the number whose word it holds. This is data. -/
public abbrev Facts :=
  List (Nat × Nat)

/-- The number a slot is known to hold, from the first fact about it. -/
@[expose] public def Facts.find : Facts → Nat → Option Nat
  | [], _ => none
  | (key, value) :: rest, slot => if key = slot then some value else Facts.find rest slot

/-- The facts without the slot `slot`. -/
@[expose] public def Facts.erase : Facts → Nat → Facts
  | [], _ => []
  | (key, value) :: rest, slot =>
    if key = slot then Facts.erase rest slot else (key, value) :: Facts.erase rest slot

/-- Whether every fact of `facts` is a fact of `facts'`. -/
@[expose] public def Facts.within (facts facts' : Facts) : Bool :=
  facts.all fun (slot, value) => facts'.find slot == some value

/-- The facts of both. -/
@[expose] public def Facts.meet (facts facts' : Facts) : Facts :=
  facts.filter fun (slot, value) => facts'.find slot == some value

/-- The most facts kept, so that the pass stays linear in the size of a function. -/
@[expose] public def factLimit : Nat :=
  32

/-- The label an instruction may jump to. -/
@[expose] public def jumpTarget : Instr Nat → Option Nat
  | .jmp l | .jnz _ l | .jcmp _ _ _ l => some l
  | _ => none

/-- Whether an instruction may go on to the next one. -/
@[expose] public def fallsThrough : Instr Nat → Bool
  | .jmp _ | .ret _ => false
  | _ => true

/-- The number whose word an operand is known to hold. -/
@[expose] public def known (facts : Facts) : Operand Nat → Option Nat
  | .imm value => some value
  | .loc slot => facts.find slot

/-- The largest constant, plus one, that replaces a slot in an operand. Every target encodes a
constant below it in the instruction that reads it, and a larger one may cost an instruction at
each use where the slot cost a register. -/
@[expose] public def substLimit : Nat :=
  2 ^ 11

/-- An operand with a known slot replaced by its constant, when the constant is small. -/
@[expose] public def subst (facts : Facts) : Operand Nat → Operand Nat
  | .imm value => .imm value
  | .loc slot =>
    match facts.find slot with
    | some value => if value < substLimit then .imm value else .loc slot
    | none => .loc slot

section Pass

-- the width of a word in bits
variable (width : Nat)

/-- The number of the word that `op` gives on the words of two numbers. -/
@[expose] public def foldBin (op : BinOp) (lhs rhs : Nat) : Nat :=
  (op.eval (BitVec.ofNat width lhs) (BitVec.ofNat width rhs)).toNat

/-- The facts before an instruction, given the facts at each label, `hints`, and those flowing
from the instruction before it. -/
@[expose] public def entry (hints : Nat → Facts) (facts : Facts) : Instr Nat → Facts
  | .label l => hints l
  | _ => facts

/-- The facts after an instruction that falls through, given the facts before it. -/
@[expose] public def transfer (facts : Facts) : Instr Nat → Facts
  | .mov dst src =>
    match known facts src with
    | some value => ((dst, value) :: facts.erase dst).take factLimit
    | none => facts.erase dst
  | .bin dst op lhs rhs =>
    match known facts lhs, known facts rhs with
    | some a, some b => ((dst, foldBin width op a b) :: facts.erase dst).take factLimit
    | _, _ => facts.erase dst
  | .frameAddr dst _ => facts.erase dst
  | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ => facts.erase dst
  | .call _ _ _ _ => []
  | .syscall _ _ => []
  | _ => facts

/-- An instruction rewritten under the facts before it. -/
@[expose] public def rewrite (facts : Facts) : Instr Nat → Instr Nat
  | .mov dst src => .mov dst (subst facts src)
  | .bin dst op lhs rhs =>
    match known facts lhs, known facts rhs with
    | some a, some b => .mov dst (.imm (foldBin width op a b))
    | _, _ => .bin dst op (subst facts lhs) (subst facts rhs)
  | .load dst w addr offset => .load dst w (subst facts addr) offset
  | .store w addr offset src => .store w (subst facts addr) offset (subst facts src)
  | .loadIdx dst w base index scale offset =>
    .loadIdx dst w (subst facts base) (subst facts index) scale offset
  | .storeIdx w base index scale offset src =>
    .storeIdx w (subst facts base) (subst facts index) scale offset (subst facts src)
  | .call sym args dsts cCall => .call sym (args.map (subst facts)) dsts cCall
  | .syscall args dst => .syscall (args.map (subst facts)) dst
  | .jnz cond l =>
    match known facts cond with
    | some value => if BitVec.ofNat width value ≠ 0 then .jmp l else .tick 0
    | none => .jnz (subst facts cond) l
  | .jcmp cmp lhs rhs l =>
    match known facts lhs, known facts rhs with
    | some a, some b =>
      if cmp.eval (BitVec.ofNat width a) (BitVec.ofNat width b) then .jmp l else .tick 0
    | _, _ => .jcmp cmp (subst facts lhs) (subst facts rhs) l
  | .ret vals => .ret (vals.map (subst facts))
  | instr@(.frameAddr ..) | instr@(.label _) | instr@(.jmp _) | instr@(.tick _) => instr

-- the facts at each label
variable (hints : Nat → Facts)

/-- The code from one instruction on folded, given the facts that flow into it. -/
@[expose] public def foldFrom (facts : Facts) : List (Instr Nat) → List (Instr Nat)
  | [] => []
  | instr :: rest =>
    rewrite width (entry hints facts instr) instr ::
      foldFrom (transfer width (entry hints facts instr) instr) rest

/-- The facts before the instruction at an index, given those that flow into the code. -/
@[expose] public def factsAt (facts : Facts) : List (Instr Nat) → Nat → Facts
  | [], _ => facts
  | instr :: _, 0 => entry hints facts instr
  | instr :: rest, pc + 1 => factsAt (transfer width (entry hints facts instr) instr) rest pc

/-- Check the facts at each label from one instruction on, given the facts that flow into it:
those at a label hold on each jump to it and on the instruction that falls into it. -/
@[expose] public def hintsOkFrom (facts : Facts) : List (Instr Nat) → Bool
  | [] => true
  | instr :: rest =>
    let here : Facts := entry hints facts instr
    let after : Facts := transfer width here instr
    (match jumpTarget instr with
      | some l => (hints l).within here
      | none => true) &&
      (match rest with
      | .label l :: _ => !fallsThrough instr || (hints l).within after
      | _ => true) &&
      hintsOkFrom after rest

/-- Check the facts at each label of a function's code, where no facts hold at the entry. -/
@[expose] public def hintsOk (code : List (Instr Nat)) : Bool :=
  (match code with
    | .label l :: _ => (hints l).isEmpty
    | _ => true) &&
    hintsOkFrom width hints [] code

end Pass

/-! ## Guessing the facts at labels -/

/-- The labels some jump at or after the label reaches, collected from one instruction on, given
the labels before it. -/
@[expose] public def backTargets (seen : List Nat) : List (Instr Nat) → List Nat
  | [] => []
  | instr :: rest =>
    match instr, jumpTarget instr with
    | .label l, _ => backTargets (l :: seen) rest
    | _, some l => if seen.contains l then l :: backTargets seen rest else backTargets seen rest
    | _, none => backTargets seen rest

/-- What the guess keeps while it walks the code. This is data. -/
public structure Guess where
  /-- the facts at each label passed -/
  labels : List (Nat × Facts)
  /-- the meet of the facts at the jumps passed, for each label they reach -/
  jumps : List (Nat × Facts)

/-- The entry of an association list for a key. -/
@[expose] public def findEntry {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (key, value) :: rest, k => if key = k then some value else findEntry rest k

/-- The facts at each label: the meet of those on the jumps to it and on the instruction falling
into it, or none when a jump to it comes after it. -/
@[expose] public def guessFrom (width : Nat) (back : List Nat) (guess : Guess) (facts : Facts) (falls : Bool) :
    List (Instr Nat) → List (Nat × Facts)
  | [] => guess.labels
  | instr :: rest =>
    let here : Facts :=
      match instr with
      | .label l =>
        if back.contains l then []
        else
          match findEntry guess.jumps l, falls with
          | some jumped, true => jumped.meet facts
          | some jumped, false => jumped
          | none, true => facts
          | none, false => []
      | _ => facts
    let labels :=
      match instr with
      | .label l => (l, here) :: guess.labels
      | _ => guess.labels
    let jumps :=
      match jumpTarget instr with
      | some l =>
        (l,
            match findEntry guess.jumps l with
            | some jumped => jumped.meet here
            | none => here) ::
          guess.jumps
      | none => guess.jumps
    guessFrom width back { labels, jumps } (transfer width here instr) (fallsThrough instr) rest

/-- The facts the pass assumes at each label, before `hintsOk` checks them. -/
@[expose] public def guess (width : Nat) (code : List (Instr Nat)) : Nat → Facts :=
  let labels := guessFrom width (backTargets [] code) { labels := [], jumps := [] } [] true code
  fun l => (findEntry labels l).getD []

/-- A function's code with its constants folded, at the guessed facts when `hintsOk` accepts them
and at no facts at labels otherwise. -/
@[expose] public def foldCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  let hints := guess width code
  foldFrom width (if hintsOk width hints code then hints else fun _ => []) [] code

/-- The pass, proved by `foldFn_keeps`. -/
@[expose] public def foldFn (width : Nat) (fn : Fn Nat) : List (Instr Nat) :=
  foldCode width fn.code

/-! ## Facts about the code -/

section Code

variable {width : Nat} {hints : Nat → Facts}

/-- The folded instruction at an index is the old one rewritten under the facts there. -/
private theorem foldFrom_get (facts : Facts) (code : List (Instr Nat)) (pc : Nat) :
    (foldFrom width hints facts code)[pc]? =
      code[pc]?.map (rewrite width (factsAt width hints facts code pc)) := by
  induction code generalizing facts pc with
  | nil => rfl
  | cons instr rest ih =>
    cases pc with
    | zero => rfl
    | succ pc => exact ih _ pc

/-- A label is rewritten to itself, and nothing else is rewritten to a label. -/
private theorem labelOf_rewrite (facts : Facts) (instr : Instr Nat) :
    labelOf (rewrite width facts instr) = labelOf instr := by
  cases instr with
  | bin =>
    simp only [rewrite]; split <;> rfl
  | jnz =>
    simp only [rewrite]; split <;> (try split) <;> rfl
  | jcmp =>
    simp only [rewrite]; split <;> (try split) <;> rfl
  | _ => rfl

/-- Folding keeps every label where it was. -/
private theorem foldFrom_labels (facts : Facts) (code : List (Instr Nat)) :
    code.map labelOf = (foldFrom width hints facts code).map labelOf := by
  induction code generalizing facts with
  | nil => rfl
  | cons instr rest ih => simp only [foldFrom, List.map_cons, labelOf_rewrite, ← ih]

/-- The facts at a label are those the hints give it. -/
private theorem factsAt_label {facts : Facts} {code : List (Instr Nat)} {pc l : Nat}
    (h : code[pc]? = some (.label l)) : factsAt width hints facts code pc = hints l := by
  induction code generalizing facts pc with
  | nil => cases h
  | cons instr rest ih =>
    cases pc with
    | zero =>
      cases h; rfl
    | succ pc => exact ih h

/-- What `hintsOkFrom` checks at one index: the facts at a label it jumps to hold where it jumps,
and those at a label it falls into hold after it. -/
public structure CheckedAt (width : Nat) (hints : Nat → Facts) (facts : Facts) (code : List (Instr Nat))
    (pc : Nat) (instr : Instr Nat) : Prop where
  /-- the facts at the label it jumps to are among the facts before it -/
  jumps :
    ∀ l, jumpTarget instr = some l → (hints l).within (factsAt width hints facts code pc) = true
  /-- the facts at the label it falls into are among the facts after it -/
  falls :
    ∀ l,
      fallsThrough instr = true →
        code[pc + 1]? = some (.label l) →
        (hints l).within (transfer width (factsAt width hints facts code pc) instr) = true

/-- What `hintsOkFrom` checks holds at every index. -/
private theorem hintsOkFrom_at {facts : Facts} {code : List (Instr Nat)}
    (ok : hintsOkFrom width hints facts code = true) {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) : CheckedAt width hints facts code pc instr := by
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
@[expose] public def Holds (facts : Facts) (vals : Nat → Word width) : Prop :=
  ∀ slot value, facts.find slot = some value → vals slot = BitVec.ofNat width value

private theorem holds_nil (vals : Nat → Word width) : Holds [] vals := fun _ _ h => nomatch h

private theorem find_mem {facts : Facts} {slot value : Nat} (h : facts.find slot = some value) :
    (slot, value) ∈ facts := by
  induction facts with
  | nil => cases h
  | cons fact rest ih =>
    obtain ⟨key, value'⟩ := fact
    simp only [Facts.find] at h
    split at h
    · rename_i hk; cases h; rw [hk]; exact .head _
    · exact .tail _ (ih h)

/-- Facts among facts that hold hold. -/
private theorem holds_within {facts facts' : Facts} (within : facts.within facts' = true)
    {vals : Nat → Word width} (holds : Holds facts' vals) : Holds facts vals := by
  intro slot value h
  have := List.all_eq_true.mp within _ (find_mem h)
  exact holds slot value (by simpa using this)

private theorem find_take {facts : Facts} {slot value n : Nat}
    (h : Facts.find (facts.take n) slot = some value) : facts.find slot = some value := by
  induction facts generalizing n with
  | nil =>
    simp only [List.take_nil, Facts.find] at h; cases h
  | cons fact rest ih =>
    cases n with
    | zero =>
      simp only [List.take_zero, Facts.find] at h; cases h
    | succ n =>
      simp only [List.take_succ_cons, Facts.find] at h ⊢
      by_cases hk : fact.1 = slot <;> simp only [hk, ↓reduceIte] at h ⊢
      · exact h
      · exact ih h

private theorem find_erase (facts : Facts) (dst slot : Nat) :
    (facts.erase dst).find slot = if slot = dst then none else facts.find slot := by
  induction facts with
  | nil => simp only [Facts.erase, Facts.find, ite_self]
  | cons fact rest ih =>
    obtain ⟨key, value⟩ := fact
    by_cases hk : key = dst <;> by_cases hs : key = slot
    · subst hk hs; simp only [Facts.erase, ↓reduceIte, ih]
    · subst hk; simp only [Facts.erase, ↓reduceIte, Facts.find, hs, ih, Ne.symm hs]
    · subst hs; simp only [Facts.erase, hk, ↓reduceIte, Facts.find]
    · simp only [Facts.erase, hk, ↓reduceIte, Facts.find, hs, ih]

/-- Facts without `dst` hold after `dst` is set. -/
private theorem holds_erase {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals) (dst : Nat)
    (word : Word width) : Holds (facts.erase dst) (setVal vals dst word) := by
  intro slot value h
  rw [find_erase] at h
  split at h
  · cases h
  · simp only [setVal, ‹¬slot = dst›, ite_false]; exact holds slot value h

/-- Facts without `dst`, and `dst` holding a constant, hold after `dst` is set to it. -/
private theorem holds_set {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    (dst value : Nat) :
    Holds (((dst, value) :: facts.erase dst).take factLimit)
      (setVal vals dst (BitVec.ofNat width value)) := by
  intro slot value' h
  replace h := find_take h
  by_cases hs : slot = dst
  · subst hs
    simp only [Facts.find, ↓reduceIte] at h
    cases h
    simp only [setVal, ↓reduceIte]
  · simp only [Facts.find, Ne.symm hs, ite_false] at h
    exact holds_erase holds dst _ slot value' h

/-- A known operand denotes the word of its number. -/
private theorem known_eval {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    {op : Operand Nat} {value : Nat} (h : known facts op = some value) :
    Operand.eval vals op = BitVec.ofNat width value := by
  cases op with
  | loc slot => exact holds slot value h
  | imm _ =>
    cases h; rfl

/-- Replacing known slots by their constants keeps the word of an operand. -/
private theorem subst_eval {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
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

private theorem subst_evalList {facts : Facts} {vals : Nat → Word width} (holds : Holds facts vals)
    (ops : List (Operand Nat)) :
    Operand.evalList vals (ops.map (subst facts)) = Operand.evalList vals ops := by
  simp [Operand.evalList, Function.comp_def, subst_eval holds]

/-- Where the next instruction is not a label, the facts after an instruction are those that flow
from it. -/
private theorem factsAt_next {facts : Facts} {code : List (Instr Nat)} {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) (notLabel : ∀ l, code[pc + 1]? ≠ some (.label l)) :
    factsAt width hints facts code (pc + 1) =
      transfer width (factsAt width hints facts code pc) instr := by
  induction code generalizing facts pc with
  | nil => cases h
  | cons first rest ih =>
    cases pc with
    | zero =>
      cases h
      cases rest with
      | nil => rfl
      | cons next _ =>
        cases next with
        | label l => exact absurd rfl (notLabel l)
        | _ => rfl
    | succ pc => exact ih h notLabel

/-- **The facts after an instruction that falls through hold at the next index**, where they are
those that flow from it or, at a label, those `hintsOk` checked are among them. -/
private theorem factsAt_succ {facts : Facts} {code : List (Instr Nat)}
    (ok : hintsOkFrom width hints facts code = true) {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) (falls : fallsThrough instr = true) {vals : Nat → Word width}
    (holds : Holds (transfer width (factsAt width hints facts code pc) instr) vals) :
    Holds (factsAt width hints facts code (pc + 1)) vals := by
  by_cases label : ∃ l, code[pc + 1]? = some (.label l)
  · obtain ⟨l, hl⟩ := label
    rw [factsAt_label hl]
    exact holds_within ((hintsOkFrom_at ok h).falls l falls hl) holds
  · rw [factsAt_next h fun l hl => label ⟨l, hl⟩]
    exact holds

/-- **The facts at the label a jump reaches hold**, because `hintsOk` checked they are among the
facts at the jump. -/
private theorem holds_jump {code : List (Instr Nat)} (ok : hintsOkFrom width hints [] code = true)
    {pc l target : Nat} {instr : Instr Nat} (h : code[pc]? = some instr)
    (jumps : jumpTarget instr = some l) (found : findLabel code l = some target)
    {vals : Nat → Word width} (holds : Holds (factsAt width hints [] code pc) vals) :
    Holds (factsAt width hints [] code target) vals := by
  rw [factsAt_label (findLabel_get found)]
  exact holds_within ((hintsOkFrom_at ok h).jumps l jumps) holds

/-- A step from a state where the facts hold reaches a state where they hold. -/
private theorem holds_step (setting : Setting Nat width) (code : List (Instr Nat))
    (ok : hintsOkFrom width hints [] code = true) {state state' : State Nat width}
    (holds : Holds (factsAt width hints [] code state.pc) state.vals)
    (h : step setting code state = some (.running state')) :
    Holds (factsAt width hints [] code state'.pc) state'.vals := by
  cases hi : code[state.pc]? with
  | none =>
    rw [step_none setting hi] at h; cases h
  | some
    instr =>
    have branch :
      ∀ {cond : Prop} [Decidable cond] {l : Nat},
        (if cond then state.jump code l else some (state.next state.vals)) =
            some (.running state') →
          jumpTarget instr = some l →
          fallsThrough instr = true →
          transfer width (factsAt width hints [] code state.pc) instr =
            factsAt width hints [] code state.pc →
          Holds (factsAt width hints [] code state'.pc) state'.vals := by
      intro cond _ l hb jt ft tr
      split at hb
      · obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp hb
        cases eq; exact holds_jump ok hi jt found holds
      · cases hb; exact factsAt_succ ok hi ft (tr.symm ▸ holds)
    -- what the instruction sets, against what the facts after it or at its label say
    cases instr
    case mov dst src =>
      rw [step_mov setting hi] at h; cases h
      refine factsAt_succ ok hi rfl ?_
      simp only [transfer]
      split
      · rename_i value known
        rw [known_eval holds known]
        exact holds_set holds dst value
      · exact holds_erase holds dst _
    case bin dst op lhs rhs =>
      rw [step_bin setting hi] at h; cases h
      refine factsAt_succ ok hi rfl ?_
      simp only [transfer]
      split
      · rename_i a b knownA knownB
        rw [known_eval holds knownA, known_eval holds knownB]
        have hset := holds_set holds dst (foldBin width op a b)
        simpa only [foldBin, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hset
      · exact holds_erase holds dst _
    case frameAddr dst offset =>
      rw [step_frameAddr setting hi] at h; cases h
      exact factsAt_succ ok hi rfl (holds_erase holds dst _)
    case load dst _ _ _ =>
      rw [step_load setting hi] at h
      obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
      exact factsAt_succ ok hi rfl (holds_erase holds dst _)
    case store _ _ _ _ =>
      rw [step_store setting hi] at h
      obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq; exact factsAt_succ ok hi rfl holds
    case loadIdx dst _ _ _ _ _ =>
      rw [step_loadIdx setting hi] at h
      obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
      exact factsAt_succ ok hi rfl (holds_erase holds dst _)
    case storeIdx _ _ _ _ _ _ =>
      rw [step_storeIdx setting hi] at h
      obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq; exact factsAt_succ ok hi rfl holds
    case call _ _ _ _ =>
      rw [step_call setting hi] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
      exact factsAt_succ ok hi rfl (holds_nil _)
    case syscall _ _ =>
      rw [step_syscall setting hi] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, -, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
      exact factsAt_succ ok hi rfl (holds_nil _)
    case label _ =>
      rw [step_label setting hi] at h; cases h; exact factsAt_succ ok hi rfl holds
    case tick _ =>
      rw [step_tick setting hi] at h; cases h; exact factsAt_succ ok hi rfl holds
    case jmp _ =>
      rw [step_jmp setting hi] at h
      obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp h; cases eq;
      exact holds_jump ok hi rfl found holds
    case jnz _ _ =>
      rw [step_jnz setting hi] at h; exact branch h rfl rfl rfl
    case jcmp _ _ _ _ =>
      rw [step_jcmp setting hi] at h; exact branch h rfl rfl rfl
    case ret _ =>
      rw [step_ret setting hi] at h; cases h

end Holds

/-! ## The simulation -/

section Simulation

variable {width : Nat} {hints : Nat → Facts}

/-- **Where the facts hold, one step of the folded code is one step of the old code**, because
each rewritten instruction computes, under facts that hold, what the old one computes. -/
private theorem step_fold (setting : Setting Nat width) (code : List (Instr Nat)) {state : State Nat width}
    (holds : Holds (factsAt width hints [] code state.pc) state.vals) :
    step setting (foldFrom width hints [] code) state = step setting code state := by
  have labels : ∀ l, findLabel (foldFrom width hints [] code) l = findLabel code l := fun l =>
    (findLabel_congr (foldFrom_labels [] code) l).symm
  have get := foldFrom_get (width := width) (hints := hints) [] code state.pc
  cases hi : code[state.pc]? with
  | none =>
    rw [hi] at get
    rw [step_none setting get, step_none setting hi]
  | some instr =>
    rw [hi, Option.map_some] at get
    generalize factsAt width hints [] code state.pc = facts at holds get
    -- an instruction the pass keeps steps alike
    have same :
      rewrite width facts instr = instr →
        step setting (foldFrom width hints [] code) state = step setting code state :=
      fun keep => step_congr setting (by rw [get, hi, keep]) labels
    -- a known conditional branch becomes either `jmp` or `tick 0`
    have foldCond :
      ∀ {c : Prop} [Decidable c] {l : Nat},
        (foldFrom width hints [] code)[state.pc]? = some (if c then .jmp l else .tick 0) →
          step setting (foldFrom width hints [] code) state =
            if c then state.jump code l else some (state.next state.vals) := by
      intro c _ l hget
      by_cases hc : c
      · simp only [hc, ↓reduceIte] at hget ⊢
        rw [step_jmp setting hget]; simp only [State.jump, labels]
      · simp only [hc, ↓reduceIte] at hget ⊢
        rw [step_tick setting hget]; simp only [State.next, Nat.add_zero]
    cases instr
    case mov dst src =>
      simp only [rewrite] at get
      rw [step_mov setting get, step_mov setting hi, subst_eval holds]
    case bin dst op lhs rhs =>
      simp only [rewrite] at get
      split at get
      · rename_i a b knownA knownB
        rw [step_mov setting get, step_bin setting hi, known_eval holds knownA,
          known_eval holds knownB]
        simp only [Operand.eval, foldBin, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [step_bin setting get, step_bin setting hi, subst_eval holds, subst_eval holds]
    case load dst w addr offset =>
      simp only [rewrite] at get
      rw [step_load setting get, step_load setting hi, subst_eval holds]
    case store w addr offset src =>
      simp only [rewrite] at get
      rw [step_store setting get, step_store setting hi, subst_eval holds, subst_eval holds]
    case loadIdx dst w base index scale
      offset =>
      simp only [rewrite] at get
      rw [step_loadIdx setting get, step_loadIdx setting hi, subst_eval holds, subst_eval holds]
    case storeIdx w base index scale offset
      src =>
      simp only [rewrite] at get
      rw [step_storeIdx setting get, step_storeIdx setting hi, subst_eval holds, subst_eval holds,
        subst_eval holds]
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
      · rename_i value known
        rw [known_eval holds known]
        exact foldCond get
      · rw [step_jnz setting get, subst_eval holds]
        simp only [State.jump, labels]
    case jcmp cmp lhs rhs l =>
      simp only [rewrite] at get
      rw [step_jcmp setting hi]
      split at get
      · rename_i a b knownA knownB
        rw [known_eval holds knownA, known_eval holds knownB]
        exact foldCond get
      · rw [step_jcmp setting get, subst_eval holds, subst_eval holds]
        simp only [State.jump, labels]
    case ret vals =>
      simp only [rewrite] at get
      rw [step_ret setting get, step_ret setting hi, subst_evalList holds]
    all_goals exact same rfl

/-- No facts hold at the entry, which `hintsOk` checks for a label there. -/
private theorem holds_zero {code : List (Instr Nat)} (ok : hintsOk width hints code = true)
    (vals : Nat → Word width) : Holds (factsAt width hints [] code 0) vals := by
  cases code with
  | nil => exact holds_nil vals
  | cons instr _ =>
    cases instr
    case label l =>
      simp only [hintsOk, Bool.and_eq_true, List.isEmpty_iff] at ok
      simpa [factsAt, entry, ok.1] using holds_nil vals
    all_goals exact holds_nil vals

/-- Where the facts hold, every run of the folded code is the run of the old code. -/
private theorem runSteps_fold (setting : Setting Nat width) (code : List (Instr Nat))
    (ok : hintsOkFrom width hints [] code = true) (steps : Nat) :
    ∀ state : State Nat width,
      Holds (factsAt width hints [] code state.pc) state.vals →
        runSteps setting (foldFrom width hints [] code) steps (.running state) =
          runSteps setting code steps (.running state) := by
  induction steps with
  | zero =>
    intro _ _; rfl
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
private theorem run_fold (fn : Fn Nat) (ok : hintsOk width hints fn.code = true)
    (setting : Setting Nat width) (call : CallInputs width) (steps : Nat) :
    (Opt.withCode fn (foldFrom width hints [] fn.code)).run setting call.args call.mem call.world
        steps =
      fn.run setting call.args call.mem call.world steps := by
  simp only [Fn.run, Fn.entry]
  cases enterFrame call.mem setting.dataAddr fn.dataBytes with
  | none => rfl
  | some entryMem =>
    cases setVals (setting.junk 0) fn.params call.args with
    | none => rfl
    | some vals =>
      simp only [Option.map_some, Option.bind_some]
      have okFrom : hintsOkFrom width hints [] fn.code = true := by
        simp only [hintsOk, Bool.and_eq_true] at ok; exact ok.2
      rw [runSteps_fold setting fn.code okFrom steps _ (holds_zero ok _)]

/-- No hints at labels always pass the check. -/
private theorem hintsOk_none (code : List (Instr Nat)) : hintsOk width (fun _ => []) code = true := by
  have from_ : ∀ facts, hintsOkFrom width (fun _ => []) facts code = true := by
    induction code with
    | nil =>
      intro; rfl
    | cons instr rest ih =>
      intro facts
      simp only [hintsOkFrom, ih, Bool.and_true, Facts.within, List.all_nil]
      split <;> split <;> simp only [Bool.or_true, Bool.and_self]
  simp only [hintsOk, from_, Bool.and_true]
  split <;> simp only [List.isEmpty_nil]

/-- **The folded function returns what the function returns**: at hints `hintsOk` accepts, or at
none, every run of the folded code from the entry is the run of the old code. -/
public theorem foldFn_keeps (fn : Fn Nat) : Opt.Keeps width fn (Opt.withCode fn (foldFn width fn)) := by
  intro setting call out runs
  obtain ⟨⟨steps, ran⟩, results⟩ := runs
  refine ⟨⟨steps, ?_⟩, results⟩
  rw [← ran]
  simp only [foldFn, foldCode]
  split
  · exact run_fold fn ‹_› setting call steps
  · exact run_fold fn (hintsOk_none fn.code) setting call steps

/-- Constant folding as a pass of the optimiser, on words of `width` bits. -/
@[expose] public def pass (width : Nat) : Opt.Pass width where
  name := "constants"
  run := foldFn width
  trust := .proved foldFn_keeps

end Simulation

end Millipede.Backend.ConstFold
