module

public import Millipede.RegAlloc.Sound

@[expose] public section

/-!
# Branches on comparisons and constant operands

The lowering computes a condition into a slot as a word that is 1 or 0 and then branches on the
slot with `jz`. `branches` rewrites such a `jz` into a `jcmp` on the comparisons the slot was
computed from, and it replaces an operand slot of a binary operation, a store or a comparison by
the constant the slot is known to hold. The definitions that fed only the rewritten instructions
are then dead, and the allocator drops them, so a condition used only by a branch selects to a
compare and a conditional jump.

What the pass knows about a slot before an instruction is a list of facts. A fact says that slot
`x` holds 1 when every comparison of a list holds and 0 otherwise (`Fact.cond`), that it holds
a word (`Fact.const`), or that it holds the value of another slot (`Fact.copy`). A comparison `op a b` of `eq`, `ne`, `ult` or `ule` makes a `cond` fact
about its destination, a conjunction `band` of two such slots makes one about the conjunction, a
negation `bxor y 1` of a single comparison makes one about the opposite comparison, a move of an
immediate makes a `const` fact, and a move of a slot copies the slot's facts and makes a `copy`
fact. A comparison names an operand by the slot it is a copy of, so that its fact outlives the
moves between them. An instruction that writes a slot forgets every fact that mentions it.

A jump whose target is a jump sure to be taken goes to that jump's target instead. A jump is sure
to be taken when it is a `jmp`, or when the edge it is reached by tells that its condition fails:
the taken edge of `jcmp cs` tells that not every comparison of `cs` holds, and so that a slot with
the condition `cs` is 0.

The facts are those that hold on every path to a position, computed by iteration from the
function's entry, where nothing is known, and they are validated by a checker, as the allocation
is. The checker requires the facts of every successor to follow from those of the instruction
(`transfer`), the facts at entry and after a call to be empty, and each rewritten instruction to be
the original with its operands replaced by known constants, a `jz` replaced by a `jcmp` on a known
condition, or a jump's target replaced by a position the source reaches from it by jumps sure to
be taken (`reaches`). When it accepts, the rewritten program steps as the original from every
state in which the facts hold, except that after a threaded jump the source takes the jumps it
skipped while the rewritten program waits (`step_sync`). The pass is therefore a refinement whose
index counts those jumps (`lockOfCheck`).
-/

namespace Millipede.RegAlloc

open Flat (Operand BinOp Frame)
open Lin (Instr Prog Cmp)

namespace Branch

/-- What is known about a slot before an instruction. -/
inductive Fact where
  /-- Slot `x` holds 1 when every comparison of `cs` holds and 0 otherwise. -/
  | cond (x : Nat) (cs : List Cmp)
  /-- Slot `x` holds `w`. -/
  | const (x : Nat) (w : UInt64)
  /-- Slot `x` holds the value of slot `y`. -/
  | copy (x y : Nat)
deriving DecidableEq, Repr

/-- Whether a fact holds in frame `f`. -/
def Fact.holds (f : Frame) : Fact → Bool
  | .cond x cs => f x == if cs.all (Cmp.holds f) then 1 else 0
  | .const x w => f x == w
  | .copy x y => f x == f y

/-- Whether a fact mentions slot `y`, as its subject or in an operand. -/
def Fact.mentions (y : Nat) : Fact → Bool
  | .cond x cs => x == y || (Cmp.ops cs).contains (.slot y)
  | .const x _ => x == y
  | .copy x z => x == y || z == y

/-- The four comparisons, whose value is always 1 or 0. -/
def isCmp : BinOp → Bool
  | .eq | .ne | .ult | .ule => true
  | _ => false

/-- The comparison that holds exactly when `c` does not, for the four comparisons. -/
def Cmp.neg (c : Cmp) : Option Cmp :=
  match c.op with
  | .eq => some ⟨.ne, c.a, c.b⟩
  | .ne => some ⟨.eq, c.a, c.b⟩
  | .ult => some ⟨.ule, c.b, c.a⟩
  | .ule => some ⟨.ult, c.b, c.a⟩
  | _ => none

/-- The condition of slot `y` in the facts `F`, if one is known. -/
def condOf (F : List Fact) (y : Nat) : Option (List Cmp) :=
  F.findSome? fun fa => match fa with
    | .cond z cs => if z = y then some cs else none
    | _ => none

/-- The constant of slot `y` in the facts `F`, if one is known. -/
def constOf (F : List Fact) (y : Nat) : Option UInt64 :=
  F.findSome? fun fa => match fa with
    | .const z w => if z = y then some w else none
    | _ => none

/-- The slots that slot `y` is known to be a copy of. -/
def copiesOf (F : List Fact) (y : Nat) : List Nat :=
  F.filterMap fun fa => match fa with
    | .copy z w => if z = y then some w else none
    | _ => none

/-- An operand with its slot replaced by the slot it is a copy of, choosing one that is itself a
copy of nothing, so that the fact made from it outlives the moves between them. -/
def canon (F : List Fact) : Operand → Operand
  | .slot y =>
    match (copiesOf F y).find? fun z => (copiesOf F z).isEmpty with
    | some z => .slot z
    | none => .slot y
  | o => o

/-- The condition fact about `x` for the comparisons `cs`, unless they mention `x`. -/
def condFact (x : Nat) (cs : List Cmp) : List Fact :=
  if (Cmp.ops cs).contains (.slot x) then [] else [.cond x cs]

/-- The facts that instruction `ins` makes true of its destination, from the facts `F` before it. -/
def gen (F : List Fact) : Instr → List Fact
  | .mov x (.imm w) => [.const x w]
  | .mov x (.slot y) =>
    if x = y then [] else
      ((condOf F y).map (condFact x)).getD [] ++ ((constOf F y).map fun w => [.const x w]).getD [] ++
        ((y :: copiesOf F y).filter (· != x)).map (.copy x)
  | .bin op x a b =>
    if isCmp op then condFact x [⟨op, canon F a, canon F b⟩] else
    match op, a, b with
    | .band, .slot y, .slot z =>
      match condOf F y, condOf F z with
      | some c₁, some c₂ => condFact x (c₁ ++ c₂)
      | _, _ => []
    | .bxor, .slot y, .imm 1 =>
      match condOf F y with
      | some [c] => ((Cmp.neg c).map fun c' => condFact x [c']).getD []
      | _ => []
    | _, _, _ => []
  | _ => []

/-- The slot that instruction `ins` writes, if it writes one slot. -/
def dest : Instr → Option Nat
  | .mov x _ | .bin _ x _ _ | .load _ x _ _ | .ext _ _ x _ => some x
  | _ => none

/-- The facts after instruction `ins` on its fall-through edge, given the facts `F` before it:
the facts that do not mention its destination and the facts it makes. A call keeps none. -/
def transfer (F : List Fact) (ins : Instr) : List Fact :=
  match ins with
  | .call .. => []
  | _ =>
    match dest ins with
    | some x => F.filter (!·.mentions x) ++ gen F ins
    | none => F

/-- An operand rewritten with the facts `F`: the same operand, or a constant a slot is known to
hold. -/
def opRw (F : List Fact) (o o' : Operand) : Bool :=
  o == o' || match o, o' with
    | .slot y, .imm w => F.contains (.const y w)
    | _, _ => false

/-- `opRw` on the operands of two lists of comparisons with the same operations. -/
def cmpsRw (F : List Fact) : List Cmp → List Cmp → Bool
  | [], [] => true
  | c :: cs, c' :: cs' => c.op == c'.op && opRw F c.a c'.a && opRw F c.b c'.b && cmpsRw F cs cs'
  | _, _ => false

/-- What a jump's taken edge tells: slot `x` is 0, or not every comparison of `cs` holds. -/
inductive Taken where
  | none
  | zero (x : Nat)
  | fails (cs : List Cmp)

/-- What the taken edge of instruction `ins` tells. -/
def Taken.of : Instr → Taken
  | .jz (.slot x) _ => .zero x
  | .jcmp cs _ => .fails cs
  | _ => .none

/-- Slot `y` is 0 on a taken edge with the facts `F`. -/
def Taken.zeroes (F : List Fact) (y : Nat) : Taken → Bool
  | .zero x => x == y
  | .fails cs => F.contains (.cond y cs)
  | .none => false

/-- Not every comparison of `cs` holds on a taken edge with the facts `F`. -/
def Taken.fails' (F : List Fact) (cs : List Cmp) : Taken → Bool
  | .fails cs' => cs' == cs
  | .zero x => F.contains (.cond x cs)
  | .none => false

/-- Whether a jump to `l` may go to `l'` instead, on a taken edge `k` with the facts `F`: `l'` is
`l`, or the instruction `code l` at `l` is a jump sure to be taken, to a position from which `l'`
is so reached, at most `fuel` jumps deep. -/
def reaches (code : Nat → Option Instr) (F : List Fact) (k : Taken) : Nat → Nat → Nat → Bool
  | 0, l, l' => l == l'
  | fuel + 1, l, l' => l == l' || match code l with
    | some (.jmp l₂) => reaches code F k fuel l₂ l'
    | some (.jz (.slot y) l₂) => k.zeroes F y && reaches code F k fuel l₂ l'
    | some (.jcmp cs l₂) => k.fails' F cs && reaches code F k fuel l₂ l'
    | _ => false

/-- How many jumps deep a jump may be threaded. -/
abbrev fuel : Nat := 8

/-- Whether `ins'` is `ins` of the code `code`, by position, rewritten with the facts `F`: the same
instruction, a binary operation or store with operands replaced by known constants, a `jcmp` with
comparisons so rewritten, or a `jz` on a slot with a known condition as a `jcmp` on that
condition, where a jump may go to a position its target reaches by jumps sure to be taken. -/
def instrRw (code : Nat → Option Instr) (F : List Fact) (ins ins' : Instr) : Bool :=
  ins == ins' || match ins, ins' with
    | .bin op x a b, .bin op' x' a' b' => op == op' && x == x' && opRw F a a' && opRw F b b'
    | .store w a off b, .store w' a' off' b' => w == w' && a == a' && off == off' && opRw F b b'
    | .jmp l, .jmp l' => reaches code F .none fuel l l'
    | .jz c l, .jz c' l' => c == c' && reaches code F (Taken.of ins') fuel l l'
    | .jcmp cs l, .jcmp cs' l' => cmpsRw F cs cs' && reaches code F (.fails cs') fuel l l'
    | .jz (.slot x) l, .jcmp cs l' =>
      !cs.isEmpty && F.contains (.cond x cs) && reaches code F (.fails cs) fuel l l'
    | _, _ => false

/-- The facts of function `i` at position `pc`, which are `[]` when absent. -/
def factsOf (FS : Array (Array (List Fact))) (i pc : Nat) : List Fact := (FS.getD i #[]).getD pc []

/-- The facts at the successors of `ins'` at position `pc` of function `i` follow from those at
`pc`. -/
def succOk (FS : Array (Array (List Fact))) (i pc : Nat) (ins' : Instr) : Bool :=
  let F := factsOf FS i pc
  let sub (l : Nat) (G : List Fact) := (factsOf FS i l).all (G.contains ·)
  match ins' with
  | .jmp l => sub l F
  | .jz _ l | .jcmp _ l => sub l F && sub (pc + 1) F
  | .ret => true
  | ins' => sub (pc + 1) (transfer F ins')

/-- The check of one function: the same name, frame, returned operands and length, no facts at
entry, and every instruction rewritten with the facts at its position, whose successors' facts
follow. -/
def fnOk (FS : Array (Array (List Fact))) (i : Nat) (fn fn' : Lin.Fn) : Bool :=
  fn'.name == fn.name && fn'.frame == fn.frame && fn'.ret == fn.ret &&
    (factsOf FS i 0).isEmpty &&
    all2 (fun pc ins ins' => instrRw (fn.code[·]?) (factsOf FS i pc) ins ins' && succOk FS i pc ins') 0
      fn.code fn'.code

/-- `fnOk` with the source code in an array, which is what the compiled code runs, since a jump is
checked by looking up the instructions it may skip. -/
def fnOkFast (FS : Array (Array (List Fact))) (i : Nat) (fn fn' : Lin.Fn) : Bool :=
  let code := fn.code.toArray
  fn'.name == fn.name && fn'.frame == fn.frame && fn'.ret == fn.ret &&
    (factsOf FS i 0).isEmpty &&
    all2 (fun pc ins ins' => instrRw (code[·]?) (factsOf FS i pc) ins ins' && succOk FS i pc ins') 0
      fn.code fn'.code

@[csimp] theorem fnOk_eq_fast : @fnOk = @fnOkFast := by
  funext FS i fn fn'; simp only [fnOk, fnOkFast, List.getElem?_toArray]

/-- The checker, which requires the same entry function and data region, every function checked
against its rewrite, and the rewrite well formed. -/
def check (P P' : Prog) (FS : Array (Array (List Fact))) : Bool :=
  P'.main == P.main && P'.mem == P.mem && all2 (fnOk FS) 0 P.funs P'.funs && wfCheck P'

/-! ## The pass -/

/-- An operand with a known constant in place of its slot. -/
def rwOp (F : List Fact) : Operand → Operand
  | .slot y => match constOf F y with | some w => .imm w | none => .slot y
  | o => o

/-- An instruction rewritten with the facts `F` before it. -/
def rwInstr (F : List Fact) : Instr → Instr
  | .bin op x a b => .bin op x (rwOp F a) (rwOp F b)
  | .store w a off b => .store w a off (rwOp F b)
  | .jcmp cs l => .jcmp (cs.map fun c => ⟨c.op, rwOp F c.a, rwOp F c.b⟩) l
  | .jz (.slot x) l =>
    match condOf F x with
    | some cs@(_ :: _) => .jcmp cs l
    | _ => .jz (.slot x) l
  | i => i

/-- The edges out of instruction `ins` at position `pc` with the facts `F` before it, each with
the facts on arrival. -/
def edges (F : List Fact) (pc : Nat) (ins : Instr) : List (Nat × List Fact) :=
  match ins with
  | .jmp l => [(l, F)]
  | .jz _ l | .jcmp _ l => [(l, F), (pc + 1, F)]
  | .ret => []
  | ins => [(pc + 1, transfer F ins)]

/-- The positions that the edges out of instruction `ins` at position `pc` reach, which the
rewrite of an instruction does not change. -/
def targets (pc : Nat) : Instr → List Nat
  | .jmp l => [l]
  | .jz _ l | .jcmp _ l => [l, pc + 1]
  | .ret => []
  | _ => [pc + 1]

/-- The facts on arrival at position `q`, met over the edges into it from the positions `ps` in
order, each with the facts `fin` before it, starting from `acc`. -/
def arrive (code : Array Instr) (fin : Array (Option (List Fact))) (q : Nat) :
    List Nat → Option (List Fact) → Option (List Fact)
  | [], acc => acc
  | p :: ps, acc =>
    let acc := match fin[p]! with
      | none => acc
      | some F => (edges F p (rwInstr F code[p]!)).foldl (fun acc (t, G) =>
          if t == q then some (match acc with
            | none => G
            | some H => H.filter (G.contains ·)) else acc) acc
    arrive code fin q ps acc

/-- The facts that hold on every path to each position of `code`, by iteration from the entry,
where nothing is known: each round meets, at every position, the facts on arrival along each edge
from a position reached in the round before. `none` stands for a position not reached. Each
instruction is rewritten with the facts before it.

A round recomputes only the positions with an edge from a position that the round before changed,
because the facts at every other position are those of the round before. -/
def flow (code : Array Instr) : Array (List Fact) := Id.run do
  let n := code.size
  let start : Array (Option (List Fact)) := (Array.replicate (n + 1) none).set! 0 (some [])
  -- The positions with an edge into each position, in increasing order.
  let mut preds : Array (List Nat) := Array.replicate (n + 1) []
  for idx in [0:n] do
    let pc := n - 1 - idx
    for q in (targets pc code[pc]!).eraseDups do
      if q ≤ n then preds := preds.modify q (pc :: ·)
  let mut fin := start
  let mut dirty : List Nat := List.range (n + 1)
  -- The last round in which a position was put among the dirty ones.
  let mut seen : Array Nat := Array.replicate (n + 1) 0
  for round in [0:2 * n + 8] do
    let upd := dirty.filterMap fun q =>
      let v := arrive code fin q (preds[q]!) (start[q]!)
      if v == fin[q]! then none else some (q, v)
    if upd.isEmpty then break
    fin := upd.foldl (fun a (q, v) => a.set! q v) fin
    dirty := []
    for (p, _) in upd do
      for q in targets p (code[p]?.getD .ret) do
        if q ≤ n && seen[q]! != round + 1 then
          seen := seen.set! q (round + 1)
          dirty := q :: dirty
  return (fin.extract 0 n).map (·.getD [])

/-- The position a jump to `l` reaches on a taken edge `k`, with the facts `F`, by following the
jumps at `l` that are sure to be taken, at most `fuel` of them. -/
def thread (code : Array Instr) (F : List Fact) (k : Taken) : Nat → Nat → Nat
  | 0, l => l
  | fuel + 1, l =>
    match code[l]? with
    | some (.jmp l₂) => if l₂ == l then l else thread code F k fuel l₂
    | some (.jz (.slot y) l₂) => if k.zeroes F y && l₂ != l then thread code F k fuel l₂ else l
    | some (.jcmp cs l₂) => if k.fails' F cs && l₂ != l then thread code F k fuel l₂ else l
    | _ => l

/-- An instruction with its jump target `l'`. -/
def retarget (l' : Nat) : Instr → Instr
  | .jmp _ => .jmp l'
  | .jz c _ => .jz c l'
  | .jcmp cs _ => .jcmp cs l'
  | i => i

/-- One function rewritten, with the facts at each position. A jump whose target is a jump sure to
be taken goes to that jump's target instead, the facts are computed for the code so threaded, and
each instruction is rewritten with them. A threading the final facts do not support is undone. -/
def rwFn (fn : Lin.Fn) : Lin.Fn × Array (List Fact) := Id.run do
  let code := fn.code.toArray
  let F₀ := flow code
  let mut cur := code
  for h : pc in [0:code.size] do
    let i := rwInstr (F₀[pc]?.getD []) code[pc]
    match i with
    | .jmp l | .jz _ l | .jcmp _ l =>
      let l' := thread code (F₀[pc]?.getD []) (Taken.of i) fuel l
      if l' != l then cur := cur.set! pc (retarget l' code[pc])
    | _ => pure ()
  let mut FS := flow cur
  for _ in [0:3] do
    let mut undo := false
    for h : pc in [0:code.size] do
      match code[pc], cur[pc]! with
      | .jmp l, .jmp l' | .jz _ l, .jz _ l' | .jcmp _ l, .jcmp _ l' =>
        let i := rwInstr (FS[pc]?.getD []) cur[pc]!
        if l' != l && thread code (FS[pc]?.getD []) (Taken.of i) fuel l != l' then
          cur := cur.set! pc code[pc]
          undo := true
      | _, _ => pure ()
    if !undo then break
    FS := flow cur
  let out := (Array.range code.size).map fun pc => rwInstr (FS[pc]?.getD []) cur[pc]!
  return ({ fn with code := out.toList }, FS)

/-- The pass: every function rewritten, kept only when the checker accepts. -/
def branches (P : Prog) : Prog :=
  let rs := P.funs.map rwFn
  let P' : Prog := { P with funs := rs.map (·.1) }
  if check P P' (rs.map (·.2)).toArray then P' else P

end Branch

end Millipede.RegAlloc

namespace Millipede.RegAlloc.Branch

open Flat (Operand BinOp Frame)
open Lin (Instr Prog Cmp)

/-! ## Facts -/

/-- Every fact of `F` holds in frame `f`. -/
def Holds (F : List Fact) (f : Frame) : Prop := ∀ fa ∈ F, fa.holds f = true

theorem Holds.sub {F G : List Fact} {f : Frame} (h : Holds F f) (hs : ∀ fa ∈ G, fa ∈ F) :
    Holds G f := fun fa hm => h fa (hs fa hm)

theorem eval_set {f : Frame} {x : Nat} {v : UInt64} {o : Operand} (h : o ≠ .slot x) :
    o.eval (f.set x v) = o.eval f := by
  cases o with
  | imm => rfl
  | slot y => exact Frame.set_ne _ _ fun e => h (e ▸ rfl)

theorem all_set {f : Frame} {x : Nat} {v : UInt64} :
    ∀ {cs : List Cmp}, (Cmp.ops cs).contains (.slot x) = false →
      cs.all (Cmp.holds (f.set x v)) = cs.all (Cmp.holds f)
  | [], _ => rfl
  | c :: cs, h => by
    simp only [Cmp.ops, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    simp only [List.all_cons, Cmp.holds, eval_set (Ne.symm h.1), eval_set (Ne.symm h.2.1),
      all_set h.2.2]

theorem holds_set {f : Frame} {x : Nat} {v : UInt64} {fa : Fact} (h : fa.mentions x = false) :
    fa.holds (f.set x v) = fa.holds f := by
  cases fa with
  | cond y cs =>
    simp only [Fact.mentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    simp only [Fact.holds, Frame.set_ne _ _ h.1, all_set h.2]
  | const y w =>
    simp only [Fact.mentions, beq_eq_false_iff_ne, ne_eq] at h
    simp only [Fact.holds, Frame.set_ne _ _ h]
  | copy y z =>
    simp only [Fact.mentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    simp only [Fact.holds, Frame.set_ne _ _ h.1, Frame.set_ne _ _ h.2]

theorem cond_val {F : List Fact} {f : Frame} (hF : Holds F f) {y : Nat} {cs : List Cmp}
    (h : Fact.cond y cs ∈ F) : f y = if cs.all (Cmp.holds f) then 1 else 0 := by
  simpa [Fact.holds] using hF _ h

theorem condOf_mem {F : List Fact} {y : Nat} {cs : List Cmp} (h : condOf F y = some cs) :
    Fact.cond y cs ∈ F := by
  obtain ⟨fa, hm, he⟩ := List.exists_of_findSome?_eq_some h
  cases fa <;> simp at he; obtain ⟨rfl, rfl⟩ := he; exact hm

theorem constOf_mem {F : List Fact} {y : Nat} {w : UInt64} (h : constOf F y = some w) :
    Fact.const y w ∈ F := by
  obtain ⟨fa, hm, he⟩ := List.exists_of_findSome?_eq_some h
  cases fa <;> simp at he; obtain ⟨rfl, rfl⟩ := he; exact hm

theorem copiesOf_mem {F : List Fact} {y z : Nat} (h : z ∈ copiesOf F y) : Fact.copy y z ∈ F := by
  simp only [copiesOf, List.mem_filterMap] at h
  obtain ⟨fa, hm, he⟩ := h
  cases fa <;> simp at he; obtain ⟨rfl, rfl⟩ := he; exact hm

theorem canon_eval {F : List Fact} {f : Frame} (hF : Holds F f) (o : Operand) :
    (canon F o).eval f = o.eval f := by
  cases o with
  | imm => rfl
  | slot y =>
    simp only [canon]
    split
    · rename_i z hz
      have hm := copiesOf_mem (List.mem_of_find?_eq_some hz)
      have := hF _ hm; simp only [Fact.holds, beq_iff_eq] at this; exact this.symm
    · rfl

theorem opRw_eval {F : List Fact} {f : Frame} (hF : Holds F f) {o o' : Operand}
    (h : opRw F o o' = true) : o'.eval f = o.eval f := by
  simp only [opRw, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · cases o <;> cases o' <;> simp at h
    have := hF _ h; simp only [Fact.holds, beq_iff_eq] at this; exact this.symm

theorem cmpsRw_all {F : List Fact} {f : Frame} (hF : Holds F f) :
    ∀ {cs cs' : List Cmp}, cmpsRw F cs cs' = true → cs'.all (Cmp.holds f) = cs.all (Cmp.holds f)
  | [], [], _ => rfl
  | c :: cs, c' :: cs', h => by
    simp only [cmpsRw, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨ho, ha⟩, hb⟩, hr⟩ := h
    simp [Cmp.holds, opRw_eval hF ha, opRw_eval hF hb, ho, cmpsRw_all hF hr]
  | [], _ :: _, h => by simp [cmpsRw] at h
  | _ :: _, [], h => by simp [cmpsRw] at h

theorem mem_condFact {x : Nat} {cs : List Cmp} {fa : Fact} (h : fa ∈ condFact x cs) :
    fa = .cond x cs ∧ (Cmp.ops cs).contains (.slot x) = false := by
  unfold condFact at h; split at h
  · simp at h
  · rename_i hc; simp only [List.mem_singleton] at h; exact ⟨h, by simpa using hc⟩

/-- A `cond` fact about `x` made true by writing `v` to `x`. -/
theorem holds_condFact {f : Frame} {x : Nat} {cs : List Cmp} {fa : Fact} {v : UInt64}
    (h : fa ∈ condFact x cs) (hv : v = if cs.all (Cmp.holds f) then 1 else 0) :
    fa.holds (f.set x v) = true := by
  obtain ⟨rfl, hx⟩ := mem_condFact h
  simp [Fact.holds, all_set hx, hv]

theorem isCmp_val {op : BinOp} (h : isCmp op = true) (a b : UInt64) :
    op.eval a b = if (op.eval a b != 0) then 1 else 0 := by
  cases op <;> simp [isCmp] at h <;> simp only [BinOp.eval] <;> split <;> simp

theorem neg_holds {c c' : Cmp} (h : Cmp.neg c = some c') (f : Frame) :
    c'.holds f = !c.holds f := by
  obtain ⟨op, a, b⟩ := c
  have h1 : ∀ (p : Prop) [Decidable p], ((if p then (1 : UInt64) else 0) != 0) = decide p :=
    fun p _ => by split <;> simp_all
  have h0 : ∀ (p : Prop) [Decidable p], ((if p then (0 : UInt64) else 1) != 0) = !decide p :=
    fun p _ => by split <;> simp_all
  cases op <;> simp [Cmp.neg] at h <;> subst h <;> simp only [Cmp.holds, BinOp.eval, h0, h1]
  all_goals first
    | simp
    | (rw [← decide_not]; exact decide_eq_decide.mpr UInt64.not_lt.symm)
    | (rw [← decide_not]; exact decide_eq_decide.mpr UInt64.not_le.symm)

theorem band_val (A B : Bool) :
    ((if A then 1 else 0) &&& (if B then 1 else 0) : UInt64) = if (A && B) then 1 else 0 := by
  cases A <;> cases B <;> decide

theorem bxor_val (A : Bool) :
    ((if A then 1 else 0) ^^^ 1 : UInt64) = if !A then 1 else 0 := by
  cases A <;> decide

theorem gen_mov {F : List Fact} {f : Frame} (hF : Holds F f) {x : Nat} {a : Operand} :
    ∀ fa ∈ gen F (.mov x a), fa.holds (f.set x (a.eval f)) = true := by
  intro fa hm
  cases a with
  | imm w => simp only [gen, List.mem_singleton] at hm; subst hm; simp [Fact.holds]
  | slot y =>
    simp only [gen] at hm
    split at hm
    · simp at hm
    rename_i hxy
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · cases hc : condOf F y with
      | none => simp [hc] at hm
      | some cs =>
        simp only [hc, Option.map_some, Option.getD_some] at hm
        exact holds_condFact hm (by simpa using cond_val hF (condOf_mem hc))
    · cases hc : constOf F y with
      | none => simp [hc] at hm
      | some w =>
        simp only [hc, Option.map_some, Option.getD_some, List.mem_singleton] at hm
        subst hm
        have := hF _ (constOf_mem hc); simp only [Fact.holds, beq_iff_eq] at this
        simp [Fact.holds, this]
    · simp only [List.mem_map, List.mem_filter, List.mem_cons, bne_iff_ne, ne_eq] at hm
      obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hm
      simp only [Fact.holds, Frame.set_same, Frame.set_ne _ _ hzx, Flat.eval_slot, beq_iff_eq]
      rcases hz with rfl | hz
      · rfl
      · have := hF _ (copiesOf_mem hz); simpa [Fact.holds] using this

theorem gen_bin {F : List Fact} {f : Frame} (hF : Holds F f) {op : BinOp} {x : Nat}
    {a b : Operand} :
    ∀ fa ∈ gen F (.bin op x a b), fa.holds (f.set x (op.eval (a.eval f) (b.eval f))) = true := by
  intro fa hm
  simp only [gen] at hm
  split at hm
  · rename_i hc
    refine holds_condFact hm ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Cmp.holds, canon_eval hF]
    exact isCmp_val hc _ _
  · split at hm
    · rename_i y z _
      cases h₁ : condOf F y <;> cases h₂ : condOf F z <;> simp only [h₁, h₂] at hm <;>
        try simp at hm
      rename_i c₁ c₂
      refine holds_condFact hm ?_
      simp only [Operand.eval, cond_val hF (condOf_mem h₁), cond_val hF (condOf_mem h₂),
        BinOp.eval, band_val, List.all_append]
    · rename_i y _
      cases h₁ : condOf F y with
      | none => simp [h₁] at hm
      | some cs =>
        simp only [h₁] at hm
        split at hm
        · rename_i c hcs
          cases hcs
          cases hn : Cmp.neg c with
          | none => simp [hn] at hm
          | some c' =>
            simp only [hn, Option.map_some, Option.getD_some] at hm
            refine holds_condFact hm ?_
            simp only [Operand.eval, cond_val hF (condOf_mem h₁), BinOp.eval, List.all_cons,
              List.all_nil, Bool.and_true, neg_holds hn]
            exact bxor_val _
        · simp at hm
    · simp at hm

/-- The facts after an instruction that writes `v` to its destination `x` hold, when those before
it hold and those it makes hold after the write. -/
theorem transfer_holds {F : List Fact} {f : Frame} (hF : Holds F f) {ins : Instr} {x : Nat}
    {v : UInt64} (hd : dest ins = some x) (hg : ∀ fa ∈ gen F ins, fa.holds (f.set x v) = true) :
    Holds (transfer F ins) (f.set x v) := by
  have e : transfer F ins = F.filter (!·.mentions x) ++ gen F ins := by
    cases ins <;> simp_all [transfer, dest]
  rw [e]
  intro fa hm
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_filter, Bool.not_eq_true'] at hm
    rw [holds_set hm.2]; exact hF _ hm.1
  · exact hg _ hm

/-! ## Jumps ahead -/

/-- The position instruction `i` jumps to in frame `f`, when it is a jump that is taken. -/
def jumpTo : Instr → Frame → Option Nat
  | .jmp l, _ => some l
  | .jz c l, f => if c.eval f = 0 then some l else none
  | .jcmp cs l, f => if cs.all (Cmp.holds f) then none else some l
  | _, _ => none

/-- `t` is `s` after `n` steps of `P`, each a jump that is taken, which change only the
position. -/
inductive Hops (P : Prog) : Nat → Lin.State → Lin.State → Prop
  | refl (s : Lin.State) : Hops P 0 s s
  | jump {n : Nat} {s t : Lin.State} {fn : Lin.Fn} {i : Instr} {l : Nat} :
      s.world.halted = false → P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
      jumpTo i s.frame = some l → Hops P n { s with pc := l } t → Hops P (n + 1) s t

theorem exec_jumpTo {κ : CostModel} {ω : Oracle} {fn : Lin.Fn} {i : Instr} {s : Lin.State}
    {l : Nat} (h : jumpTo i s.frame = some l) : Lin.exec κ ω fn i s = some { s with pc := l } := by
  cases i <;> simp only [jumpTo, Option.some.injEq, reduceCtorEq] at h
  · subst h; rfl
  · split at h <;> cases h; simp [Lin.exec, *]
  · split at h <;> cases h; simp [Lin.exec, *]

theorem memOk_jumpTo {i : Instr} {f : Frame} {l : Nat} (h : jumpTo i f = some l) (M : Nat)
    (g : Frame) : i.memOk M g = true := by
  cases i <;> simp_all [jumpTo, Lin.Instr.memOk]

/-- Jumps change only the position. -/
theorem Hops.same {P : Prog} {n : Nat} {s t : Lin.State} (h : Hops P n s t) :
    t = { s with pc := t.pc } := by
  induction h with
  | refl => rfl
  | jump _ _ _ _ _ ih => rw [ih]

theorem Hops.step {P : Prog} {κ : CostModel} {ω : Oracle} {n : Nat} {s t s' : Lin.State}
    (h : Hops P (n + 1) s t) (hs : Lin.step κ P ω s = some s') : Hops P n s' t := by
  cases h with
  | jump hw hf hi hj h =>
    rw [Lin.step_fetch hw hf hi (memOk_jumpTo hj _ _), exec_jumpTo hj] at hs
    cases hs; exact h

/-- What a taken edge tells holds in frame `f`. -/
def Taken.Means (f : Frame) : Taken → Prop
  | .none => True
  | .zero x => f x = 0
  | .fails cs => cs.all (Cmp.holds f) = false

theorem Taken.zeroes_spec {F : List Fact} {f : Frame} (hF : Holds F f) {k : Taken} {y : Nat}
    (hk : k.Means f) (h : k.zeroes F y = true) : f y = 0 := by
  cases k with
  | none => cases h
  | zero x => simp only [Taken.zeroes, beq_iff_eq] at h; subst h; exact hk
  | fails cs =>
    simp only [Taken.zeroes, List.contains_iff_mem] at h
    simp only [Taken.Means] at hk
    rw [cond_val hF h, hk]; rfl

theorem Taken.fails_spec {F : List Fact} {f : Frame} (hF : Holds F f) {k : Taken} {cs : List Cmp}
    (hk : k.Means f) (h : k.fails' F cs = true) : cs.all (Cmp.holds f) = false := by
  cases k with
  | none => cases h
  | zero x =>
    simp only [Taken.fails', List.contains_iff_mem] at h
    simp only [Taken.Means] at hk
    have := cond_val hF h
    rw [hk] at this
    split at this
    · cases this
    · rename_i hn; simpa using hn
  | fails cs' => simp only [Taken.fails', beq_iff_eq] at h; subst h; exact hk

/-- A jump threaded through jumps sure to be taken reaches its new target by such jumps. -/
theorem reaches_hops {P : Prog} {F : List Fact} {k : Taken} {s : Lin.State} {fn : Lin.Fn}
    (hw : s.world.halted = false) (hf : P.funs[s.fn]? = some fn) (hF : Holds F s.frame)
    (hk : k.Means s.frame) :
    ∀ (n l l' : Nat), reaches (fn.code[·]?) F k n l l' = true →
      ∃ m, Hops P m { s with pc := l } { s with pc := l' }
  | 0, l, l', h => by simp only [reaches, beq_iff_eq] at h; subst h; exact ⟨0, .refl _⟩
  | n + 1, l, l', h => by
    simp only [reaches, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨0, .refl _⟩
    split at h
    · rename_i l₂ hc
      obtain ⟨m, hm⟩ := reaches_hops hw hf hF hk n l₂ l' h
      exact ⟨m + 1, .jump hw hf hc rfl hm⟩
    · rename_i y l₂ hc
      simp only [Bool.and_eq_true] at h
      obtain ⟨m, hm⟩ := reaches_hops hw hf hF hk n l₂ l' h.2
      exact ⟨m + 1, .jump hw hf hc (by simp [jumpTo, Taken.zeroes_spec hF hk h.1]) hm⟩
    · rename_i cs l₂ hc
      simp only [Bool.and_eq_true] at h
      obtain ⟨m, hm⟩ := reaches_hops hw hf hF hk n l₂ l' h.2
      exact ⟨m + 1, .jump hw hf hc (by simp [jumpTo, Taken.fails_spec hF hk h.1]) hm⟩
    · cases h

/-! ## The refinement -/

section Lock
variable {P P' : Prog} {FS : Array (Array (List Fact))}

/-- The parts of an accepted check. -/
structure Checked (P P' : Prog) (FS : Array (Array (List Fact))) : Prop where
  main : P'.main = P.main
  mem : P'.mem = P.mem
  len : P'.funs.length = P.funs.length
  fn : ∀ i fn, P.funs[i]? = some fn → ∃ fn', P'.funs[i]? = some fn' ∧ fnOk FS i fn fn' = true
  wf : wfCheck P' = true

theorem checked_of (h : check P P' FS = true) : Checked P P' FS := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hm, hmem⟩, hf⟩, hw⟩ := h
  obtain ⟨hl, hk⟩ := all2_spec hf
  exact ⟨hm, hmem, hl, fun i fn h => by simpa using hk i fn h, hw⟩

theorem fnOk_spec {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) :
    fn'.frame = fn.frame ∧ fn'.ret = fn.ret ∧ factsOf FS i 0 = [] ∧
      fn'.code.length = fn.code.length ∧
      ∀ pc ins, fn.code[pc]? = some ins → ∃ ins', fn'.code[pc]? = some ins' ∧
        instrRw (fn.code[·]?) (factsOf FS i pc) ins ins' = true ∧ succOk FS i pc ins' = true := by
  simp only [fnOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨-, hfr⟩, hr⟩, he⟩, hc⟩ := h
  obtain ⟨hl, hk⟩ := all2_spec hc
  exact ⟨hfr, hr, he, hl, fun pc ins h => by simpa using hk pc ins h⟩

variable (P FS) in
/-- The facts of the running position hold in a state, and every suspended activation returns to
a position with no facts. -/
def Inv (t : Lin.State) : Prop :=
  (∀ fn, P.funs[t.fn]? = some fn → Holds (factsOf FS t.fn t.pc) t.frame) ∧
    ∀ a ∈ t.stack, factsOf FS a.fn a.pc = []

theorem holds_nil (f : Frame) : Holds [] f := fun _ h => by cases h

/-- The facts of a successor that follow from facts that hold, hold. -/
theorem holds_sub {G F : List Fact} {f : Frame} (h : G.all (F.contains ·) = true) (hF : Holds F f) :
    Holds G f := fun fa hm => hF fa (by
  simp only [List.all_eq_true, List.contains_iff_mem] at h; exact h fa hm)

/-- After an instruction that falls through and writes `v` to its destination `x`, the facts of
the next position hold and the stack keeps its positions without facts. -/
theorem inv_next {s : Lin.State} {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn) (hI : Inv P FS s)
    {ins' : Instr} (hsucc : succOk FS s.fn s.pc ins' = true) {x : Nat} {v : UInt64}
    (hd : dest ins' = some x)
    (hg : ∀ fa ∈ gen (factsOf FS s.fn s.pc) ins', fa.holds (s.frame.set x v) = true)
    {st : List Lin.Act} (hst : st = s.stack) {mem : Flat.Heap} {w : World} {clk : Nat} :
    Inv P FS ⟨s.fn, s.pc + 1, s.frame.set x v, st, mem, w, clk⟩ := by
  refine ⟨fun _ _ => ?_, hst ▸ hI.2⟩
  have e : succOk FS s.fn s.pc ins' =
      (factsOf FS s.fn (s.pc + 1)).all ((transfer (factsOf FS s.fn s.pc) ins').contains ·) := by
    cases ins' <;> simp_all [succOk, dest]
  rw [e] at hsucc
  exact holds_sub hsucc (transfer_holds (hI.1 fn hf) hd hg)

/-- At position `l` of the same function with the same frame and stack, reached by a jump whose
facts at `l` follow from those at its position, the facts hold. -/
theorem inv_jump {s : Lin.State} {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn) (hI : Inv P FS s)
    {l : Nat} (h : (factsOf FS s.fn l).all ((factsOf FS s.fn s.pc).contains ·) = true)
    {mem : Flat.Heap} {w : World} {clk : Nat} :
    Inv P FS ⟨s.fn, l, s.frame, s.stack, mem, w, clk⟩ :=
  ⟨fun _ _ => holds_sub h (hI.1 fn hf), hI.2⟩

/-- After an instruction that falls through, keeps the frame and writes no slot, the facts of
the next position hold. -/
theorem inv_same {s : Lin.State} {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn) (hI : Inv P FS s)
    {ins' : Instr} (hsucc : succOk FS s.fn s.pc ins' = true) (hd : dest ins' = none)
    (hn : ∀ l, ins' ≠ .jmp l) (hc : ∀ g a d, ins' ≠ .call g a d) (hr : ins' ≠ .ret)
    {mem : Flat.Heap} {w : World} {clk : Nat} :
    Inv P FS ⟨s.fn, s.pc + 1, s.frame, s.stack, mem, w, clk⟩ := by
  refine inv_jump hf hI ?_
  cases ins' <;> simp_all [succOk, transfer, dest]

theorem reaches_self (code : Nat → Option Instr) (F : List Fact) (k : Taken) (l : Nat) :
    reaches code F k fuel l l = true := by simp [reaches]

/-- From a state in which the facts hold, a step of `P` is matched by a step of `P'` to a state
that the source reaches by jumps sure to be taken, in which the facts hold. -/
theorem step_sync (hc : Checked P P' FS) {κ : CostModel} {ω : Oracle} {s s' : Lin.State}
    (hI : Inv P FS s) (hs : Lin.step κ P ω s = some s') :
    ∃ m t', Lin.step κ P' ω s = some t' ∧ Hops P m s' t' ∧ Inv P FS t' := by
  cases hh : s.world.halted
  case true =>
    rw [Lin.step_halted κ P ω s hh] at hs; cases hs
    exact ⟨0, s, Lin.step_halted κ P' ω s hh, .refl _, hI⟩
  case false =>
  obtain ⟨fn, hf⟩ : ∃ fn, P.funs[s.fn]? = some fn := by
    cases h : P.funs[s.fn]? with
    | none => simp [Lin.step, hh, h] at hs
    | some fn => exact ⟨fn, rfl⟩
  obtain ⟨ins, hi, hmo, hex⟩ := Sel.step_fetch_inv hh hf hs
  obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
  obtain ⟨hfr, hret, -, -, hcode⟩ := fnOk_spec hok
  obtain ⟨ins', hi', hrw, hsucc⟩ := hcode _ _ hi
  have hF := hI.1 fn hf
  rw [← hc.mem] at hmo
  cases ins <;> cases ins' <;> simp only [instrRw, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
    Lin.Instr.mov.injEq, Lin.Instr.bin.injEq, Lin.Instr.load.injEq, Lin.Instr.store.injEq,
    Lin.Instr.jmp.injEq, Lin.Instr.jz.injEq, Lin.Instr.jcmp.injEq, Lin.Instr.call.injEq,
    Lin.Instr.ext.injEq, Lin.Instr.tick.injEq, reduceCtorEq, false_or, or_false] at hrw
  case mov.mov x a x' a' =>
    obtain ⟨rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨0, _, Lin.step_fetch hh hf' hi' hmo, .refl _, inv_next hf hI hsucc rfl (gen_mov hF) rfl⟩
  case bin.bin op x a b op' x' a' b' =>
    have e : op' = op ∧ x' = x ∧ a'.eval s.frame = a.eval s.frame ∧
        b'.eval s.frame = b.eval s.frame := by
      rcases hrw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, opRw_eval hF ha, opRw_eval hF hb⟩
    obtain ⟨rfl, rfl, ha, hb⟩ := e
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨0, _, Lin.step_fetch hh hf' hi' rfl, ?_, inv_next hf hI hsucc rfl (gen_bin hF) rfl⟩
    rw [ha, hb]; exact .refl _
  case load.load w x a off w' x' a' off' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨0, _, Lin.step_fetch hh hf' hi' hmo, .refl _,
      inv_next hf hI hsucc rfl (fun _ h => by simp [gen] at h) rfl⟩
  case store.store w a off b w' a' off' b' =>
    have e : w' = w ∧ a' = a ∧ off' = off ∧ b'.eval s.frame = b.eval s.frame := by
      rcases hrw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, opRw_eval hF hb⟩
    obtain ⟨rfl, rfl, rfl, hb⟩ := e
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨0, _, Lin.step_fetch hh hf' hi' (by simpa [Lin.Instr.memOk] using hmo), ?_,
      inv_same hf hI hsucc rfl (by simp) (by simp) (by simp)⟩
    rw [hb]; exact .refl _
  case jmp.jmp l l' =>
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    obtain ⟨m, hm⟩ := reaches_hops (P := P) (k := .none) hh hf hF trivial fuel l l'
      (hrw.elim (fun e => e ▸ reaches_self _ _ _ _) id)
    exact ⟨m, _, Lin.step_fetch hh hf' hi' rfl, hm, inv_jump hf hI (by simpa [succOk] using hsucc)⟩
  case jz.jz c l c' l' =>
    have hr : reaches (fn.code[·]?) (factsOf FS s.fn s.pc) (Taken.of (.jz c' l')) fuel l l' = true :=
      hrw.elim (fun e => e.2 ▸ reaches_self _ _ _ _) (·.2)
    have hcc : c' = c := by rcases hrw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    subst hcc
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    simp only [succOk, Bool.and_eq_true] at hsucc
    have hst := Lin.step_fetch (κ := κ) (ω := ω) hh hf' hi' rfl
    simp only [Lin.exec] at hst
    by_cases hz : c'.eval s.frame = 0
    · simp only [hz, ite_true] at hst ⊢
      have hk : (Taken.of (.jz c' l')).Means s.frame := by
        cases c' <;> simp_all [Taken.of, Taken.Means]
      obtain ⟨m, hm⟩ := reaches_hops (P := P) hh hf hF hk fuel l l' hr
      exact ⟨m, _, hst, hm, inv_jump hf hI hsucc.1⟩
    · simp only [hz, ite_false] at hst ⊢
      exact ⟨0, _, hst, .refl _, inv_jump hf hI hsucc.2⟩
  case jz.jcmp c l cs l' =>
    cases c with
    | imm => simp at hrw
    | slot x =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.contains_iff_mem] at hrw
    obtain ⟨⟨-, hm⟩, hr⟩ := hrw
    have hv := cond_val hF hm
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    simp only [succOk, Bool.and_eq_true] at hsucc
    have hst := Lin.step_fetch (κ := κ) (ω := ω) hh hf' hi' rfl
    simp only [Lin.exec] at hst
    cases ha : cs.all (Cmp.holds s.frame)
    · simp only [ha] at hv hst
      simp only [Flat.eval_slot, hv, ite_true, Bool.false_eq_true, ite_false] at hst ⊢
      obtain ⟨m, hm⟩ := reaches_hops (P := P) hh hf hF (k := .fails cs) ha fuel l l' hr
      exact ⟨m, _, hst, hm, inv_jump hf hI hsucc.1⟩
    · simp only [ha] at hv hst
      simp only [Flat.eval_slot, hv, ite_true] at hst ⊢
      exact ⟨0, _, hst, .refl _, inv_jump hf hI hsucc.2⟩
  case jcmp.jcmp cs l cs' l' =>
    have hr : reaches (fn.code[·]?) (factsOf FS s.fn s.pc) (.fails cs') fuel l l' = true :=
      hrw.elim (fun e => e.2 ▸ reaches_self _ _ _ _) (·.2)
    have hall : cs'.all (Cmp.holds s.frame) = cs.all (Cmp.holds s.frame) :=
      hrw.elim (fun e => e.1 ▸ rfl) (fun h => cmpsRw_all hF h.1)
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    simp only [succOk, Bool.and_eq_true] at hsucc
    have hst := Lin.step_fetch (κ := κ) (ω := ω) hh hf' hi' rfl
    simp only [Lin.exec, hall] at hst
    cases ha : cs.all (Cmp.holds s.frame)
    · simp only [ha, Bool.false_eq_true, ite_false] at hst ⊢
      obtain ⟨m, hm⟩ := reaches_hops (P := P) hh hf hF (k := .fails cs') (hall.trans ha) fuel l l' hr
      exact ⟨m, _, hst, hm, inv_jump hf hI hsucc.1⟩
    · simp only [ha, ite_true] at hst ⊢
      exact ⟨0, _, hst, .refl _, inv_jump hf hI hsucc.2⟩
  case call.call g args d g' args' d' =>
    obtain ⟨rfl, rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨0, _, Lin.step_fetch hh hf' hi' rfl, .refl _, fun gf hg => ?_, fun a ha => ?_⟩
    · obtain ⟨gf', -, hgok⟩ := hc.fn _ _ hg
      rw [(fnOk_spec hgok).2.2.1]; exact holds_nil _
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp only [succOk, transfer, List.contains_nil, List.all_eq_true] at hsucc
        exact List.eq_nil_iff_forall_not_mem.mpr fun fa hm => by simpa using hsucc fa hm
      · exact hI.2 a ha
  case ret.ret =>
    simp only [Lin.exec] at hex
    split at hex
    · cases hex
    rename_i a st hst
    cases hex
    refine ⟨0, _, (Lin.step_fetch hh hf' hi' rfl).trans (by simp only [Lin.exec, hst, hret]),
      .refl _, fun _ _ => ?_, fun b hb => hI.2 b ?_⟩
    · show Holds (factsOf FS a.fn a.pc) _
      rw [hI.2 a (by rw [hst]; exact List.mem_cons_self)]; exact holds_nil _
    · rw [hst]; exact List.mem_cons_of_mem _ hb
  case ext.ext sym nr x args sym' nr' x' args' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨0, _, Lin.step_fetch hh hf' hi' hmo, .refl _,
      inv_next hf hI hsucc rfl (fun _ h => by simp [gen] at h) rfl⟩
  case tick.tick t t' =>
    subst hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨0, _, Lin.step_fetch hh hf' hi' rfl, .refl _,
      inv_same hf hI hsucc rfl (by simp) (by simp) (by simp)⟩

/-- The rewrite keeps every call, so the callees' stack needs combine alike. -/
theorem callMax_rw (acc : List Nat) {F : Nat → List Fact} {code : Nat → Option Instr}
    {g : Nat → Instr → Bool} :
    ∀ {k : Nat} {c c' : List Instr},
      all2 (fun pc ins ins' => instrRw code (F pc) ins ins' && g pc ins') k c c' = true →
      Lin.callMax acc c' = Lin.callMax acc c
  | _, [], [], _ => rfl
  | k, i :: c, i' :: c', h => by
    simp only [all2, Bool.and_eq_true] at h
    have ih := callMax_rw acc h.2
    have hr := h.1.1
    cases i <;> cases i' <;> simp only [instrRw, beq_iff_eq, Bool.or_eq_true, reduceCtorEq,
      false_or, or_false, Bool.false_eq_true, Lin.Instr.call.injEq] at hr <;>
      simp only [Lin.callMax, ih]
    obtain ⟨rfl, rfl, rfl⟩ := hr; rfl
  | _, [], _ :: _, h => by simp [all2] at h
  | _, _ :: _, [], h => by simp [all2] at h

theorem needsFrom_rw (φ : FrameModel) :
    ∀ {k : Nat} {fs fs' : List Lin.Fn} (acc : List Nat), all2 (fnOk FS) k fs fs' = true →
      Lin.needsFrom φ acc fs' = Lin.needsFrom φ acc fs
  | _, [], [], _, _ => rfl
  | k, f :: fs, f' :: fs', acc, h => by
    simp only [all2, Bool.and_eq_true] at h
    have hf := h.1
    simp only [fnOk, Bool.and_eq_true, beq_iff_eq] at hf
    have e : Lin.fnNeed φ acc f' = Lin.fnNeed φ acc f := by
      simp only [Lin.fnNeed, hf.1.1.1.2, callMax_rw acc hf.2]
    simp only [Lin.needsFrom, e]; exact needsFrom_rw φ _ h.2
  | _, [], _ :: _, _, h => by simp [all2] at h
  | _, _ :: _, [], _, h => by simp [all2] at h

theorem inv_init (hc : Checked P P' FS) : Inv P FS P.init :=
  ⟨fun fn hf => by
    obtain ⟨_, -, hok⟩ := hc.fn _ _ hf
    rw [show P.init.pc = 0 from rfl, (fnOk_spec hok).2.2.1]; exact holds_nil _,
   fun _ h => by cases h⟩

/-- An accepted check gives a refinement counted in whole frames. Its index counts the jumps
that the source still has to take to reach the target's position. -/
def lockOfCheck (h : check P P' FS = true) : Lock P P' 0 0 where
  Idx := Nat
  lt := (· < ·)
  ltWf := Nat.lt_wfRel.wf
  R n s t := Hops P n s t ∧ Inv P FS t
  init := ⟨0, by
    rw [show P'.init = P.init by simp [Lin.Prog.init, (checked_of h).main]]
    exact ⟨.refl _, inv_init (checked_of h)⟩⟩
  step {κ ω n s t s'} hR hs := by
    obtain ⟨hH, hI⟩ := hR
    cases n with
    | zero =>
      cases hH
      obtain ⟨m, t', ht, hm, hI'⟩ := step_sync (checked_of h) hI hs
      exact .inl ⟨m, t', ht, hm, hI'⟩
    | succ n => exact .inr ⟨n, Nat.lt_succ_self n, hH.step hs, hI⟩
  world hR := by have e := congrArg Lin.State.world hR.1.same; exact e
  clock hR := by have e := congrArg Lin.State.clock hR.1.same; exact e
  boundary {n s t} hR hs hb := by
    obtain ⟨fn, l, hf, hi⟩ := hb
    obtain ⟨hH, -⟩ := hR
    cases hH with
    | jump _ hf' hi' hj _ =>
      rw [hf] at hf'; cases hf'; rw [hi] at hi'; cases hi'
      simp [jumpTo] at hj
    | refl =>
    obtain ⟨fn', hf', hok⟩ := (checked_of h).fn _ _ hf
    obtain ⟨ins', hi', hrw, -⟩ := (fnOk_spec hok).2.2.2.2 _ _ hi
    cases ins' <;> simp only [instrRw, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
      reduceCtorEq, false_or, Bool.false_eq_true, Lin.Instr.jz.injEq] at hrw
    all_goals first
      | (rcases hrw with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> exact ⟨hs, fn', _, hf', hi'⟩)
      | simp at hrw
  stackBytes φ := by
    have hc := checked_of h
    have e : P'.stackBytes φ = P.stackBytes φ := by
      unfold Lin.Prog.stackBytes Lin.needs
      rw [hc.main]
      simp only [check, Bool.and_eq_true] at h
      rw [needsFrom_rw φ [] h.1.2]
    rw [FrameModel.words_zero, e]; exact Nat.le_refl _
  wf _ := wfCheck_sound (checked_of h).wf

end Lock

/-- The pass is a refinement counted in whole frames: the accepted rewrite, or the identity. -/
def lock (P : Prog) : Lock P (branches P) 0 0 := by
  unfold branches; dsimp only
  split
  · rename_i h; exact lockOfCheck h
  · exact Lock.id P 0 0

end Millipede.RegAlloc.Branch
