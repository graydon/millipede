module

public import Millipede.RegAlloc.Sound
public import Millipede.RegAlloc.IdOps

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
a word (`Fact.const`), that it holds the value of another slot (`Fact.copy`), that it holds an
operation of two operands (`Fact.val`), or that the position is never reached (`Fact.never`). A
comparison `op a b` of `eq`, `ne`, `ult` or `ule` makes a `cond` fact about its destination, a
conjunction `band` of two slots with conditions makes one about the conjunction, a negation
`bxor y 1` of a slot with a condition makes one about the opposite comparison or about `y = 0`, a
move of an immediate makes a `const` fact, a mask `band y 255` makes a `val` fact, and a move of a
slot copies the slot's facts and makes a `copy` fact. A slot that holds 1 or 0 has the condition
that it is not 0, so a flag set to 0 on one path and to 1 on another keeps a condition after the
join. A comparison names an operand by the slot it is a copy of, so that its fact outlives the
moves between them, unless that slot is the comparison's destination. An instruction that writes
a slot forgets every fact that mentions it.

Besides replacing an operand slot by its constant, the rewrite turns a `jz` on a slot known to be 0
into a jump to its target and one on a slot known not to be 0 into a jump to the next position, a
`jz` on a slot that holds 1 exactly when slot `z` is not 0 into a `jz` on `z`, an operation whose
right operand is known to be its identity into a move of its left operand, and a byte store of a
slot masked to its low byte into a store of the unmasked operand, which writes the same byte.

A jump whose target starts a path the original code is sure to take goes to the end of that path
instead. The path passes jumps sure to be taken, `jz` tests sure to fall through, ticks, moves and
binary operations. A jump is sure to be taken when it is a `jmp`, when it is a `jz` on a slot known
to be 0, or when the edge it is reached by tells that its condition fails: the taken edge of
`jcmp cs` tells that not every comparison of `cs` holds, and so that a slot with the condition
`cs` is 0. A `jz` is sure to fall through when its slot is known to hold a word other than 0. A
move on the path tracks facts as it does when it runs, so the `jz` that tests a flag set to 0 on
the false arm of a conjunction is sure to be taken, and a failed test of the conjunction jumps
straight past the join. A move or binary operation that starts such a path becomes a jump to its
end, so a flag set to 1 or 0 just before the join that tests it costs one jump, and a chain of
`||` that has found its answer jumps past the tests of the later operands.

The rewritten program does not run the moves it skips, so their destinations may hold other values
there. A fact `stale x` marks such a slot `x`, which the rewritten program may not read until it
writes it again, and it may not call or make an extern call while any slot is stale. The pass
first threads past moves, and threads only past ticks and jumps when that leaves a stale slot that
is read.

The facts are those that hold on every path to a position, computed by iteration from the
function's entry, where nothing is known, and they are validated by a checker, as the allocation
is. A slot is stale at a position when it is stale on some edge into it. The checker requires the
facts of every successor to follow from those of the instruction (`transfer`, `follows`) unless the
position is never reached, the facts at entry and after a call to be empty, each rewritten
instruction to read no stale slot, and each to be one of the rewrites above of the original, or
the original with a jump's target replaced by the end of a path the source is sure to take from it
(`reaches`). When it accepts, the rewritten program steps as the original from every state in
which the facts hold and that agrees with it off the stale slots, except that after a threaded jump
the source runs the path it skipped while the rewritten program waits (`step_sync`). The rewritten
program's clock then falls behind, by the ticks of the path. The pass is therefore a refinement
whose index counts the steps of those paths (`lockOfCheck`).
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
  /-- Slot `x` holds `op a b`. -/
  | val (x : Nat) (op : BinOp) (a b : Operand)
  /-- The position is never reached, which is what the pass knows of code that no edge from the
  entry reaches. -/
  | never
  /-- The rewritten program's slot `x` may differ from the original's, which is not a fact about
  the original's frame and so holds in every frame. -/
  | stale (x : Nat)
deriving DecidableEq, Repr

/-- Whether a fact holds in frame `f`. -/
def Fact.holds (f : Frame) : Fact → Bool
  | .cond x cs => f x == if cs.all (Cmp.holds f) then 1 else 0
  | .const x w => f x == w
  | .copy x y => f x == f y
  | .val x op a b => f x == op.eval (a.eval f) (b.eval f)
  | .never => false
  | .stale _ => true

/-- Whether a fact mentions slot `y`, as its subject or in an operand. -/
def Fact.mentions (y : Nat) : Fact → Bool
  | .cond x cs => x == y || (Cmp.ops cs).contains (.slot y)
  | .const x _ => x == y
  | .copy x z => x == y || z == y
  | .val x _ a b => x == y || a == .slot y || b == .slot y
  | .never => false
  | .stale x => x == y

/-- Whether a fact is a `stale` one. -/
def Fact.isStale : Fact → Bool
  | .stale _ => true
  | _ => false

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

/-- The fact that slot `x` holds 1 or 0, as the condition that `x` is not 0. -/
def isBool (x : Nat) : Fact := .cond x [⟨.ne, .slot x, .imm 0⟩]

/-- The condition of slot `y` in the facts `F`, if one is known, preferring one that does not
mention `y`, which is one that outlives a write of `y`. -/
def condOf (F : List Fact) (y : Nat) : Option (List Cmp) :=
  match F.findSome? fun fa => match fa with
    | .cond z cs => if z = y ∧ (Cmp.ops cs).contains (.slot y) = false then some cs else none
    | _ => none with
  | some cs => some cs
  | none => F.findSome? fun fa => match fa with
    | .cond z cs => if z = y then some cs else none
    | _ => none

/-- The operand that slot `y` is known to hold masked to its low byte, if one is known. -/
def maskOf (F : List Fact) (y : Nat) : Option Operand :=
  F.findSome? fun fa => match fa with
    | .val z .band a (.imm 255) => if z = y then some a else none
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

/-- `canon`, unless that is slot `x`, which an instruction writing `x` would make stale. -/
def canonAvoid (F : List Fact) (x : Nat) (o : Operand) : Operand :=
  if canon F o = .slot x then o else canon F o

/-- The condition fact about `x` for the comparisons `cs`, unless they mention `x`. -/
def condFact (x : Nat) (cs : List Cmp) : List Fact :=
  if (Cmp.ops cs).contains (.slot x) then [] else [.cond x cs]

/-- The comparisons that hold exactly when slot `y`, which holds 1 when every comparison of `cs`
holds and 0 otherwise, is 0: the opposite comparison of a single one, or else `y = 0`. -/
def negOf (y : Operand) : List Cmp → List Cmp
  | [c] => match Cmp.neg c with
    | some c' => [c']
    | none => [⟨.eq, y, .imm 0⟩]
  | _ => [⟨.eq, y, .imm 0⟩]

/-- The facts that instruction `ins` makes true of its destination, from the facts `F` before it. -/
def gen (F : List Fact) : Instr → List Fact
  | .mov x (.imm w) => .const x w :: if w = 0 ∨ w = 1 then [isBool x] else []
  | .mov x (.slot y) =>
    if x = y then F.filter (·.mentions x) else
      ((condOf F y).map fun cs => condFact x cs ++ [isBool x]).getD [] ++
        ((constOf F y).map fun w => [.const x w]).getD [] ++
        ((y :: copiesOf F y).filter (· != x)).map (.copy x)
  | .bin op x a b =>
    if isCmp op then condFact x [⟨op, canonAvoid F x a, canonAvoid F x b⟩] ++ [isBool x] else
    match op, a, b with
    | .band, .slot y, .slot z =>
      match condOf F y, condOf F z with
      | some c₁, some c₂ => condFact x (c₁ ++ c₂) ++ [isBool x]
      | _, _ => []
    | .band, .slot y, .imm 255 =>
      if canonAvoid F x (.slot y) = .slot x then [] else
        [.val x .band (canonAvoid F x (.slot y)) (.imm 255)]
    | .bxor, .slot y, .imm 1 =>
      match condOf F y with
      | some cs => condFact x (negOf (canonAvoid F x (.slot y)) cs) ++ [isBool x]
      | none => []
    | _, _, _ => []
  | _ => []

/-- The slot that instruction `ins` writes, if it writes one slot. -/
def dest : Instr → Option Nat
  | .mov x _ | .bin _ x _ _ | .load _ x _ _ | .ext _ _ x _ _ | .base x | .block x => some x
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

/-- The stored operand of a byte store rewritten with the facts `F`: as `opRw`, or the operand a
slot is known to hold masked to its low byte, which a byte store writes the same. -/
def byteRw (F : List Fact) (w : Flat.Width) (b b' : Operand) : Bool :=
  opRw F b b' || (w == .w8 && match b with
    | .slot y => F.contains (.val y .band b' (.imm 255))
    | _ => false)

/-- Operand `o` is known to be 0 with the facts `F`. -/
def isZero (F : List Fact) : Operand → Bool
  | .imm w => w == 0
  | .slot y => F.contains (.const y 0)

/-- Slot operand `o` is known not to be 0 with the facts `F`. An immediate is not, so that the
reactor loop's `jz` on a non-zero constant, which marks a reactor step, stays. -/
def nonZero (F : List Fact) : Operand → Bool
  | .imm _ => false
  | .slot y => match constOf F y with
    | some w => w != 0
    | none => false

/-- Operand `b` is known to hold a right identity of `op` with the facts `F`. -/
def idImm (F : List Fact) (op : BinOp) : Operand → Bool
  | .imm w => op.rightId w
  | .slot y => match constOf F y with
    | some w => op.rightId w
    | none => false

/-- The operand of a `jz` rewritten with the facts `F`: the same operand, or a slot `z` in place
of a slot known to hold 1 when `z` is not 0 and 0 otherwise, which is 0 exactly when `z` is. -/
def jzSame (F : List Fact) (c c' : Operand) : Bool :=
  c == c' || match c, c' with
    | .slot x, .slot z => F.contains (.cond x [⟨.ne, .slot z, .imm 0⟩])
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

/-- What a taken edge still tells after slot `x` is written. -/
def Taken.kill (x : Nat) : Taken → Taken
  | .zero y => if y = x then .none else .zero y
  | .fails cs => if (Cmp.ops cs).contains (.slot x) then .none else .fails cs
  | .none => .none

/-- What the taken edge of instruction `ins` tells. -/
def Taken.of : Instr → Taken
  | .jz (.slot x) _ => .zero x
  | .jcmp cs _ => .fails cs
  | _ => .none

/-- Slot `y` is 0 on a taken edge with the facts `F`. -/
def Taken.zeroes (F : List Fact) (y : Nat) (k : Taken) : Bool :=
  F.contains (.const y 0) || match k with
    | .zero x => x == y
    | .fails cs => F.contains (.cond y cs)
    | .none => false

/-- Not every comparison of `cs` holds on a taken edge with the facts `F`. -/
def Taken.fails' (F : List Fact) (cs : List Cmp) : Taken → Bool
  | .fails cs' => cs' == cs
  | .zero x => F.contains (.cond x cs)
  | .none => false

/-- The facts after skipping instruction `ins`, which writes slot `x`: those after `ins`, and that
`x` is stale, since the rewritten program does not write it. -/
def skipFacts (F : List Fact) (ins : Instr) (x : Nat) : List Fact := transfer F ins ++ [.stale x]

/-- The facts on arrival at `l'` of the path from `l` that the original code `code` takes, on a
taken edge `k` with the facts `F`, through at most `fuel` instructions: jumps sure to be taken,
ticks, and moves and binary operations, whose destinations become stale. -/
def walk (code : Nat → Option Instr) (F : List Fact) (k : Taken) :
    Nat → Nat → Nat → Option (List Fact)
  | 0, l, l' => if l = l' then some F else none
  | fuel + 1, l, l' => if l = l' then some F else
    match code l with
    | some (.jmp l₂) => walk code F k fuel l₂ l'
    | some (.jz (.slot y) l₂) =>
      if k.zeroes F y then walk code F k fuel l₂ l'
      else if nonZero F (.slot y) then walk code F k fuel (l + 1) l' else none
    | some (.jcmp cs l₂) => if k.fails' F cs then walk code F k fuel l₂ l' else none
    | some (.mov x a) => walk code (skipFacts F (.mov x a) x) (k.kill x) fuel (l + 1) l'
    | some (.bin op x a b) => walk code (skipFacts F (.bin op x a b) x) (k.kill x) fuel (l + 1) l'
    | some (.tick _) => walk code F k fuel (l + 1) l'
    | _ => none

/-- The facts `H` of a position follow from the facts `G` on an edge into it: the edge is never
taken, or every fact of `H` other than a `stale` one is one of `G` and every slot stale in `G` is
stale in `H`. -/
def follows (H G : List Fact) : Bool :=
  G.contains .never || H.all (fun fa => fa.isStale || G.contains fa) && G.all (fun fa => !fa.isStale || H.contains fa)

/-- Whether a jump to `l` may go to `l'` instead, on a taken edge `k` with the facts `F`, where
`G` gives the facts of each position: the path that the original code takes from `l` reaches `l'`
and the facts of `l'` follow from those on arrival. -/
def reaches (code : Nat → Option Instr) (G : Nat → List Fact) (F : List Fact) (k : Taken)
    (fuel l l' : Nat) : Bool :=
  match walk code F k fuel l l' with
  | some H => follows (G l') H
  | none => false

/-- How many instructions deep a jump may be threaded. -/
abbrev fuel : Nat := 24

/-- Operand `o` is a slot that the facts `F` mark stale. -/
def staleOp (F : List Fact) : Operand → Bool
  | .slot y => F.contains (.stale y)
  | .imm _ => false

/-- Some slot is stale in the facts `F`. -/
def anyStale (F : List Fact) : Bool := F.any (·.isStale)

/-- Instruction `ins` reads no slot that the facts `F` mark stale, where a return reads the
returned operands `ret`, and a call or an extern call happens with no stale slot. -/
def clean (F : List Fact) (ret : List Operand) : Instr → Bool
  | .mov _ a | .load _ _ a _ | .jz a _ => !staleOp F a
  | .bin _ _ a b | .store _ a _ b => !staleOp F a && !staleOp F b
  | .jcmp cs _ => (Cmp.ops cs).all (!staleOp F ·)
  | .jmp _ | .tick _ | .base _ | .block _ => true
  | .ret => ret.all (!staleOp F ·)
  | .call .. | .ext .. => !anyStale F

/-- Whether `ins'` is `ins` of the code `code` at position `pc` rewritten with the facts `G pc`,
where `G` gives the facts of each position: the same instruction, a binary operation or store
with operands replaced by known constants, a binary operation whose right operand is known to be
its identity as a move of its left operand, a byte store of a value masked to its low byte as a
store of the unmasked value, a `jcmp` with comparisons so rewritten, a `jz` on a slot with a known
condition as a `jcmp` on that condition, or a `jz` on an operand known to be 0 or not 0 as a jump
to its target or to the next position. A jump may go to a position that its target reaches by
the path of `walk`, and the facts there must follow from those on arrival. -/
def instrRw (code : Nat → Option Instr) (G : Nat → List Fact) (pc : Nat) (ins ins' : Instr) :
    Bool :=
  let F := G pc
  match ins, ins' with
  | .bin op x a b, .bin op' x' a' b' => op == op' && x == x' && opRw F a a' && opRw F b b'
  | .bin op x a b, .mov x' a' => x == x' && opRw F a a' && idImm F op b
  | .mov x a, .jmp l' => reaches code G (skipFacts F (.mov x a) x) .none fuel (pc + 1) l'
  | .bin op x a b, .jmp l' => reaches code G (skipFacts F (.bin op x a b) x) .none fuel (pc + 1) l'
  | .store w a off b, .store w' a' off' b' => w == w' && a == a' && off == off' && byteRw F w b b'
  | .jmp l, .jmp l' => reaches code G F .none fuel l l'
  | .jz c l, .jmp l' =>
    (isZero F c && reaches code G F .none fuel l l') ||
      (nonZero F c && l' == pc + 1 && follows (G (pc + 1)) F)
  | .jz c l, .jz c' l' => jzSame F c c' && reaches code G F (Taken.of ins') fuel l l'
  | .jcmp cs l, .jcmp cs' l' => cmpsRw F cs cs' && reaches code G F (.fails cs') fuel l l'
  | .jz (.slot x) l, .jcmp cs l' =>
    !cs.isEmpty && F.contains (.cond x cs) && reaches code G F (.fails cs) fuel l l'
  | ins, ins' => ins == ins'

/-- The facts of function `i` at position `pc`, which are `[]` when absent. -/
def factsOf (FS : Array (Array (List Fact))) (i pc : Nat) : List Fact := (FS.getD i #[]).getD pc []

/-- The facts on the fall-through edge of instruction `ins` with the facts `F` before it: those of
`F`, and for a `jcmp cs`, whose comparisons then all hold, that a slot with the condition `cs`
holds 1. -/
def fallFacts (F : List Fact) : Instr → List Fact
  | .jcmp cs _ => F ++ F.filterMap fun fa => match fa with
    | .cond x cs' => if cs' = cs then some (.const x 1) else none
    | _ => none
  | _ => F

/-- The facts at the next position after `ins'` at position `pc` of function `i` follow from those
at `pc`, and a call returns to a position with no facts. `instrRw` checks a jump's taken edge. -/
def succOk (FS : Array (Array (List Fact))) (i pc : Nat) (ins' : Instr) : Bool :=
  let F := factsOf FS i pc
  match ins' with
  | .jmp _ | .ret => true
  | .jz _ _ | .jcmp _ _ => follows (factsOf FS i (pc + 1)) (fallFacts F ins')
  | .call .. => (factsOf FS i (pc + 1)).isEmpty
  | ins' => follows (factsOf FS i (pc + 1)) (transfer F ins')

/-- `succOk`, or the position is never reached. -/
def succOkN (FS : Array (Array (List Fact))) (i pc : Nat) (ins' : Instr) : Bool :=
  (factsOf FS i pc).contains .never || succOk FS i pc ins'

/-- The check of one function: the same name, frame, returned operands and length, no facts at
entry, and every instruction rewritten with the facts at its position, reading no stale slot,
whose successors' facts follow unless it is never reached. -/
def fnOk (FS : Array (Array (List Fact))) (i : Nat) (fn fn' : Lin.Fn) : Bool :=
  fn'.name == fn.name && fn'.frame == fn.frame && fn'.data == fn.data && fn'.ret == fn.ret &&
    (factsOf FS i 0).isEmpty &&
    all2 (fun pc ins ins' => instrRw (fn.code[·]?) (factsOf FS i) pc ins ins' &&
      clean (factsOf FS i pc) fn'.ret ins' && succOkN FS i pc ins') 0 fn.code fn'.code

/-- `fnOk` with the source code in an array, which is what the compiled code runs, since a jump is
checked by looking up the instructions it may skip. -/
def fnOkFast (FS : Array (Array (List Fact))) (i : Nat) (fn fn' : Lin.Fn) : Bool :=
  let code := fn.code.toArray
  fn'.name == fn.name && fn'.frame == fn.frame && fn'.data == fn.data && fn'.ret == fn.ret &&
    (factsOf FS i 0).isEmpty &&
    all2 (fun pc ins ins' => instrRw (code[·]?) (factsOf FS i) pc ins ins' &&
      clean (factsOf FS i pc) fn'.ret ins' && succOkN FS i pc ins') 0 fn.code fn'.code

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

/-- The stored operand of a store of width `w` rewritten with the facts `F`. -/
def rwStored (F : List Fact) (w : Flat.Width) (b : Operand) : Operand :=
  match w, b with
  | .w8, .slot y => match maskOf F y with
    | some a => a
    | none => rwOp F b
  | _, _ => rwOp F b

/-- An instruction at position `pc` rewritten with the facts `F` before it. -/
def rwInstr (F : List Fact) (pc : Nat) : Instr → Instr
  | .bin op x a b =>
    match rwOp F b with
    | .imm w => if op.rightId w then .mov x (rwOp F a) else .bin op x (rwOp F a) (.imm w)
    | b' => .bin op x (rwOp F a) b'
  | .store w a off b => .store w a off (rwStored F w b)
  | .jcmp cs l => .jcmp (cs.map fun c => ⟨c.op, rwOp F c.a, rwOp F c.b⟩) l
  | .jz c l =>
    if isZero F c then .jmp l else if nonZero F c then .jmp (pc + 1) else
    match c with
    | .slot x =>
      match condOf F x with
      | some cs@(_ :: _) =>
        if (Cmp.ops cs).contains (.slot x) then .jz c l else
        match cs with
        | [⟨.ne, .slot z, .imm 0⟩] => .jz (.slot z) l
        | _ => .jcmp cs l
      | _ => .jz c l
    | _ => .jz c l
  | i => i

/-- The target of a jump. -/
def jumpTarget : Instr → Option Nat
  | .jmp l | .jz _ l | .jcmp _ l => some l
  | _ => none

/-- The edges out of instruction `ins` at position `pc` of the threaded code, with the facts `F`
before it, each with the facts on arrival. A taken edge whose target differs from that of the
original instruction `orig` arrives with the facts at the end of the original code's path to it
(`walk` in `code`). -/
def edges (code : Nat → Option Instr) (orig : Instr) (F : List Fact) (pc : Nat) (ins : Instr) :
    List (Nat × List Fact) :=
  let tk (l : Nat) : List Fact := match jumpTarget orig, dest orig with
    | some l₀, _ => if l₀ == l then F else (walk code F (Taken.of ins) fuel l₀ l).getD F
    | none, some x => (walk code (skipFacts F orig x) .none fuel (pc + 1) l).getD F
    | none, none => F
  match ins with
  | .jmp l => [(l, tk l)]
  | .jz _ l | .jcmp _ l => [(l, tk l), (pc + 1, fallFacts F ins)]
  | .ret => []
  | ins => [(pc + 1, transfer F ins)]

/-- The positions that the edges out of instruction `ins` at position `pc` reach, which the
rewrite of an instruction does not change. -/
def targets (pc : Nat) : Instr → List Nat
  | .jmp l => [l]
  | .jz _ l | .jcmp _ l => [l, pc + 1]
  | .ret => []
  | _ => [pc + 1]

/-- The meet of the facts on two edges into a position: the facts of both, and the slots stale on
either. -/
def meet (H G : List Fact) : List Fact :=
  H.filter (fun fa => fa.isStale || G.contains fa) ++ G.filter (fun fa => fa.isStale && !H.contains fa)

/-- The facts on arrival at position `q`, met over the edges into it from the positions `ps` in
order, each with the facts `fin` before it, starting from `acc`. The threaded code is `code` and
the original `orig`. -/
def arrive (orig code : Array Instr) (fin : Array (Option (List Fact))) (q : Nat) :
    List Nat → Option (List Fact) → Option (List Fact)
  | [], acc => acc
  | p :: ps, acc =>
    let acc := match fin[p]! with
      | none => acc
      | some F => (edges (orig[·]?) orig[p]! F p (rwInstr F p code[p]!)).foldl (fun acc (t, G) =>
          if t == q then some (match acc with
            | none => G
            | some H => meet H G) else acc) acc
    arrive orig code fin q ps acc

/-- The facts that hold on every path to each position of the threaded code `code`, by iteration
from the entry, where nothing is known: each round meets, at every position, the facts on arrival
along each edge from a position reached in the round before. `none` stands for a position not
reached. Each instruction is rewritten with the facts before it.

A round recomputes only the positions with an edge from a position that the round before changed,
because the facts at every other position are those of the round before. -/
def flow (orig code : Array Instr) : Array (List Fact) := Id.run do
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
      let v := arrive orig code fin q (preds[q]!) (start[q]!)
      if v == fin[q]! then none else some (q, v)
    if upd.isEmpty then break
    fin := upd.foldl (fun a (q, v) => a.set! q v) fin
    dirty := []
    for (p, _) in upd do
      for q in targets p (code[p]?.getD .ret) do
        if q ≤ n && seen[q]! != round + 1 then
          seen := seen.set! q (round + 1)
          dirty := q :: dirty
  return (fin.extract 0 n).map (·.getD [.never])

/-- The slot of operand `o` as a bit mask. -/
def opMask : Operand → Nat
  | .slot y => 1 <<< y
  | .imm _ => 0

/-- The slots that instruction `ins` reads, as a bit mask, where a return reads `ret` and a call
or an extern call counts as reading every slot below `all`. -/
def useMask (all : Nat) (ret : List Operand) : Instr → Nat
  | .mov _ a | .load _ _ a _ | .jz a _ => opMask a
  | .bin _ _ a b | .store _ a _ b => opMask a ||| opMask b
  | .jcmp cs _ => (Cmp.ops cs).foldl (· ||| opMask ·) 0
  | .ret => ret.foldl (· ||| opMask ·) 0
  | .call .. | .ext .. => all
  | _ => 0

/-- The slots that a move, a binary operation or a load writes, as a bit mask. -/
def defMask : Instr → Nat
  | .mov x _ | .bin _ x _ _ | .load _ x _ _ => 1 <<< x
  | _ => 0

/-- The slots live before each position of `code`, as bit masks, by backward iteration. The pass
uses them only to choose where threads end; the checker does not read them. -/
def liveMasks (fn : Lin.Fn) (code : Array Instr) : Array Nat := Id.run do
  let n := code.size
  let all := (1 <<< (fn.frame + 1)) - 1
  let mut live : Array Nat := Array.replicate (n + 1) 0
  for _ in [0:64] do
    let mut changed := false
    for idx in [0:n] do
      let pc := n - 1 - idx
      let ins := code[pc]!
      let out := (targets pc ins).foldl (fun acc q => acc ||| live[q]?.getD 0) 0
      let v := useMask all fn.ret ins ||| (out ^^^ (out &&& defMask ins))
      if v != live[pc]! then
        live := live.set! pc v
        changed := true
    if !changed then break
  return live

/-- The first position at or after `l` that is not a tick, looking at most `n` positions ahead.
A tick selects to no machine instruction, so a jump to `l` from just before `l` costs nothing
when this is the position after the jump. -/
def skipTicks (code : Array Instr) : Nat → Nat → Nat
  | 0, l => l
  | n + 1, l => match code[l]? with
    | some (.tick _) => skipTicks code n (l + 1)
    | _ => l

/-- The position a jump to `l` reaches on a taken edge `k`, with the facts `F`, by following the
path of `walk` through at most `fuel` instructions: the last position after a jump or a test at
which no slot the path has written (`w`, a bit mask) is live (`live`), or else `best`, where only
positions after a jump that costs something count. Moves and binary operations are passed only
when `wr`. Whether the path so far has such a jump is `tk`: a jump costs something unless its
target is the next position but for ticks. A test that the path falls through is not counted,
because when every edge into it knows its outcome it becomes a jump to the next position, which
costs nothing, and a jump threaded past it would cost one. -/
def thread (code : Array Instr) (live : Array Nat) (wr : Bool) (F : List Fact)
    (k : Taken) (w best : Nat) (tk : Bool) : Nat → Nat → Nat
  | 0, _ => best
  | fuel + 1, l =>
    let go (l₂ : Nat) (t : Bool) : Nat :=
      thread code live wr F k w (if t && w &&& live[l₂]?.getD 0 == 0 then l₂ else best) t fuel l₂
    let far (l₂ : Nat) : Bool := tk || skipTicks code 8 (l + 1) != skipTicks code 8 l₂
    match code[l]? with
    | some (.jmp l₂) => if l₂ == l then best else go l₂ (far l₂)
    | some (.jz (.slot y) l₂) =>
      if k.zeroes F y && l₂ != l then go l₂ (far l₂)
      else if nonZero F (.slot y) then go (l + 1) tk
      else best
    | some (.jcmp cs l₂) => if k.fails' F cs && l₂ != l then go l₂ (far l₂) else best
    | some (.tick _) => thread code live wr F k w best tk fuel (l + 1)
    | some (.mov x a) =>
      if wr then thread code live wr (skipFacts F (.mov x a) x) (k.kill x) (w ||| 1 <<< x) best tk fuel (l + 1)
      else best
    | some (.bin op x a b) =>
      if wr then
        thread code live wr (skipFacts F (.bin op x a b) x) (k.kill x) (w ||| 1 <<< x) best tk fuel (l + 1)
      else best
    | _ => best

/-- An instruction with its jump target `l'`. -/
def retarget (l' : Nat) : Instr → Instr
  | .jmp _ => .jmp l'
  | .jz c _ => .jz c l'
  | .jcmp cs _ => .jcmp cs l'
  | i => i

/-- One function rewritten, with the facts at each position, passing moves and binary operations in
threads when `wr`. A jump whose target starts a path sure to be taken goes to the end of the path
instead, a move or binary operation that starts one becomes a jump to its end, the facts are
computed for the code so threaded, and each instruction is rewritten with them. A threading the
final facts do not support is undone, and a position that nothing reaches keeps its instruction. -/
def rwFnWith (wr : Bool) (fn : Lin.Fn) : Lin.Fn × Array (List Fact) := Id.run do
  let code := fn.code.toArray
  let live := liveMasks fn code
  let F₀ := flow code code
  let mut cur := code
  for h : pc in [0:code.size] do
    let F := F₀[pc]?.getD []
    let i := rwInstr F pc code[pc]
    match i, code[pc] with
    | .jmp l, .jmp l₀ | .jmp l, .jz _ l₀ | .jz _ l, .jz _ l₀ | .jcmp _ l, .jz _ l₀
    | .jcmp _ l, .jcmp _ l₀ =>
      let l' := thread code live wr F (Taken.of i) 0 l
        (skipTicks code 8 (pc + 1) != skipTicks code 8 l) fuel l
      if l' != l && l == l₀ then cur := cur.set! pc (retarget l' code[pc])
    | _, .mov x _ | _, .bin _ x _ _ =>
      if wr then
        let l' := thread code live wr (skipFacts F code[pc] x) .none (1 <<< x) (pc + 1) false fuel (pc + 1)
        if l' != pc + 1 then cur := cur.set! pc (.jmp l')
    | _, _ => pure ()
  let mut FS := flow code cur
  for _ in [0:3] do
    let mut undo := false
    for h : pc in [0:code.size] do
      match code[pc], cur[pc]! with
      | .jmp l, .jmp l' | .jz _ l, .jz _ l' | .jcmp _ l, .jcmp _ l' =>
        let i := rwInstr (FS[pc]?.getD []) pc cur[pc]!
        if l' != l && thread code live wr (FS[pc]?.getD []) (Taken.of i) 0 l
            (skipTicks code 8 (pc + 1) != skipTicks code 8 l) fuel l != l' then
          cur := cur.set! pc code[pc]
          undo := true
      | .mov x _, .jmp l' | .bin _ x _ _, .jmp l' =>
        let F := skipFacts (FS[pc]?.getD []) code[pc] x
        if thread code live wr F .none (1 <<< x) (pc + 1) false fuel (pc + 1) != l' then
          cur := cur.set! pc code[pc]
          undo := true
      | _, _ => pure ()
    if !undo then break
    FS := flow code cur
  -- A position that nothing reaches keeps its instruction, so that a move there, which the
  -- allocator drops, does not become a jump.
  let out := (Array.range code.size).map fun pc =>
    let F := FS[pc]?.getD []
    if F.contains .never then code[pc]! else rwInstr F pc cur[pc]!
  return ({ fn with code := out.toList }, FS)

/-- Whether the stale slots of a rewrite `fn'` with facts `FS` meet what the checker asks: none at
entry or after a call, and no rewritten instruction reads one. -/
def staleOk (fn' : Lin.Fn) (FS : Array (List Fact)) : Bool :=
  (FS.getD 0 []).isEmpty && (fn'.code.zipIdx.all fun (ins, pc) =>
    clean (FS.getD pc []) fn'.ret ins && match ins with
      | .call .. => (FS.getD (pc + 1) []).isEmpty
      | _ => true)

/-- One function rewritten, with the facts at each position: with moves and binary operations
passed in threads when the stale slots that leaves are never read, and otherwise without. -/
def rwFn (fn : Lin.Fn) : Lin.Fn × Array (List Fact) :=
  let r := rwFnWith true fn
  if staleOk r.1 r.2 then r else rwFnWith false fn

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
  | val y op a b =>
    simp only [Fact.mentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    simp only [Fact.holds, Frame.set_ne _ _ h.1.1, eval_set h.1.2, eval_set h.2]
  | never => rfl
  | stale _ => rfl

theorem cond_val {F : List Fact} {f : Frame} (hF : Holds F f) {y : Nat} {cs : List Cmp}
    (h : Fact.cond y cs ∈ F) : f y = if cs.all (Cmp.holds f) then 1 else 0 := by
  simpa [Fact.holds] using hF _ h

theorem condOf_mem {F : List Fact} {y : Nat} {cs : List Cmp} (h : condOf F y = some cs) :
    Fact.cond y cs ∈ F := by
  unfold condOf at h
  split at h
  · rename_i h'
    cases h
    obtain ⟨fa, hm, he⟩ := List.exists_of_findSome?_eq_some h'
    cases fa <;> simp at he; obtain ⟨⟨rfl, -⟩, rfl⟩ := he; exact hm
  · obtain ⟨fa, hm, he⟩ := List.exists_of_findSome?_eq_some h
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

theorem canonAvoid_eval {F : List Fact} {f : Frame} (hF : Holds F f) (x : Nat) (o : Operand) :
    (canonAvoid F x o).eval f = o.eval f := by
  unfold canonAvoid; split
  · rfl
  · exact canon_eval hF o

/-- A slot with a condition holds 1 or 0. -/
theorem cond_bool {F : List Fact} {f : Frame} (hF : Holds F f) {y : Nat} {cs : List Cmp}
    (h : Fact.cond y cs ∈ F) : f y = 0 ∨ f y = 1 := by
  rw [cond_val hF h]; split <;> simp

theorem holds_isBool {f : Frame} {x : Nat} {v : UInt64} (h : v = 0 ∨ v = 1) :
    (isBool x).holds (f.set x v) = true := by
  rcases h with rfl | rfl <;> simp [isBool, Fact.holds, Cmp.holds, BinOp.eval]

theorem set_self (f : Frame) (x : Nat) : f.set x (f x) = f := by
  funext y; simp only [Frame.set]; split <;> simp_all

theorem isZero_eval {F : List Fact} {f : Frame} (hF : Holds F f) {o : Operand}
    (h : isZero F o = true) : o.eval f = 0 := by
  cases o with
  | imm w => simpa [isZero] using h
  | slot y =>
    simp only [isZero, List.contains_iff_mem] at h
    simpa [Fact.holds] using hF _ h

theorem nonZero_eval {F : List Fact} {f : Frame} (hF : Holds F f) {o : Operand}
    (h : nonZero F o = true) : o.eval f ≠ 0 := by
  cases o with
  | imm w => cases h
  | slot y =>
    simp only [nonZero] at h
    split at h
    · rename_i w hc
      have := hF _ (constOf_mem hc); simp only [Fact.holds, beq_iff_eq] at this
      simpa [this] using h
    · cases h

theorem jzSame_zero {F : List Fact} {f : Frame} (hF : Holds F f) {c c' : Operand}
    (h : jzSame F c c' = true) : (c'.eval f = 0 ↔ c.eval f = 0) := by
  simp only [jzSame, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Iff.rfl
  · cases c with
    | imm => cases h
    | slot x =>
    cases c' with
    | imm => cases h
    | slot z =>
    have := cond_val hF (List.contains_iff_mem.1 h)
    simp only [List.all_cons, List.all_nil, Bool.and_true, Cmp.holds, BinOp.eval,
      Flat.eval_slot, Flat.eval_imm] at this ⊢
    rw [this]; by_cases hz : f z = 0 <;> simp [hz]

theorem idImm_eval {F : List Fact} {f : Frame} (hF : Holds F f) {op : BinOp} {b : Operand}
    (h : idImm F op b = true) (a : UInt64) : op.eval a (b.eval f) = a := by
  cases b with
  | imm w => exact BinOp.eval_rightId h a
  | slot y =>
    simp only [idImm] at h
    split at h
    · rename_i w hc
      have := hF _ (constOf_mem hc); simp only [Fact.holds, beq_iff_eq] at this
      simp only [Flat.eval_slot, this]; exact BinOp.eval_rightId h a
    · cases h

theorem opRw_eval {F : List Fact} {f : Frame} (hF : Holds F f) {o o' : Operand}
    (h : opRw F o o' = true) : o'.eval f = o.eval f := by
  simp only [opRw, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · cases o <;> cases o' <;> simp at h
    have := hF _ h; simp only [Fact.holds, beq_iff_eq] at this; exact this.symm

theorem toUInt8_band (v : UInt64) : (v &&& 255).toUInt8 = v.toUInt8 := by
  rw [UInt64.toUInt8_and]; exact UInt8.toBitVec_inj.1 (by simp; exact BitVec.and_allOnes ..)

/-- A store of a rewritten operand writes the same memory. -/
theorem byteRw_store {F : List Fact} {f : Frame} (hF : Holds F f) {w : Flat.Width} {b b' : Operand}
    (h : byteRw F w b b' = true) (m : Flat.Heap) (a : UInt64) :
    m.store w a (b'.eval f) = m.store w a (b.eval f) := by
  simp only [byteRw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨rfl, h⟩
  · rw [opRw_eval hF h]
  · cases b with
    | imm => cases h
    | slot y =>
      simp only [List.contains_iff_mem] at h
      have := hF _ h; simp only [Fact.holds, beq_iff_eq, Flat.eval_imm] at this
      simp only [Flat.Heap.store, Flat.eval_slot, this, BinOp.eval, toUInt8_band]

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
  | imm w =>
    simp only [gen, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp [Fact.holds]
    · split at hm
      · simp only [List.mem_singleton] at hm; subst hm; exact holds_isBool (by assumption)
      · cases hm
  | slot y =>
    simp only [gen] at hm
    split at hm
    · rename_i hxy; subst hxy
      simp only [Flat.eval_slot, set_self]; exact hF _ (List.mem_filter.1 hm).1
    rename_i hxy
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · cases hc : condOf F y with
      | none => simp [hc] at hm
      | some cs =>
        simp only [hc, Option.map_some, Option.getD_some, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact holds_condFact hm (by simpa using cond_val hF (condOf_mem hc))
        · exact holds_isBool (cond_bool hF (condOf_mem hc))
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

theorem eqZero_val {f : Frame} {o : Operand} {A : Bool} (hv : o.eval f = if A then 1 else 0) :
    (o.eval f ^^^ 1) = if [(⟨.eq, o, .imm 0⟩ : Cmp)].all (Cmp.holds f) then 1 else 0 := by
  cases A <;> simp [hv, Cmp.holds, BinOp.eval] <;> decide

theorem negOf_val {f : Frame} {o : Operand} {cs : List Cmp}
    (hv : o.eval f = if cs.all (Cmp.holds f) then 1 else 0) :
    (o.eval f ^^^ 1) = if (negOf o cs).all (Cmp.holds f) then 1 else 0 := by
  match cs, hv with
  | [c], hv =>
    cases hn : Cmp.neg c with
    | some c' =>
      simp only [negOf, hn, List.all_cons, List.all_nil, Bool.and_true, neg_holds hn] at hv ⊢
      rw [hv]; exact bxor_val _
    | none => simp only [negOf, hn]; exact eqZero_val hv
  | [], hv => exact eqZero_val hv
  | _ :: _ :: _, hv => exact eqZero_val hv

theorem gen_bin {F : List Fact} {f : Frame} (hF : Holds F f) {op : BinOp} {x : Nat}
    {a b : Operand} :
    ∀ fa ∈ gen F (.bin op x a b), fa.holds (f.set x (op.eval (a.eval f) (b.eval f))) = true := by
  intro fa hm
  simp only [gen] at hm
  split at hm
  · rename_i hc
    rcases List.mem_append.1 hm with hm | hm
    · refine holds_condFact hm ?_
      simp only [List.all_cons, List.all_nil, Bool.and_true, Cmp.holds, canonAvoid_eval hF]
      exact isCmp_val hc _ _
    · simp only [List.mem_singleton] at hm; subst hm
      refine holds_isBool ?_
      rw [isCmp_val hc]; split <;> simp
  · split at hm
    · rename_i y z _
      cases h₁ : condOf F y <;> cases h₂ : condOf F z <;> simp only [h₁, h₂] at hm <;>
        try simp at hm
      rename_i c₁ c₂
      have hv : (BinOp.band.eval ((Operand.slot y).eval f) ((Operand.slot z).eval f)) =
          if (c₁ ++ c₂).all (Cmp.holds f) then 1 else 0 := by
        simp only [Operand.eval, cond_val hF (condOf_mem h₁), cond_val hF (condOf_mem h₂),
          BinOp.eval, band_val, List.all_append]
      rcases hm with hm | rfl
      · exact holds_condFact hm hv
      · exact holds_isBool (by rw [hv]; split <;> simp)
    · rename_i y _
      split at hm
      · cases hm
      · rename_i hne
        simp only [List.mem_singleton] at hm; subst hm
        simp only [Fact.holds, Frame.set_same, eval_set hne, canonAvoid_eval hF, Flat.eval_imm,
          beq_self_eq_true]
    · rename_i y _
      cases h₁ : condOf F y with
      | none => simp [h₁] at hm
      | some cs =>
        simp only [h₁, List.mem_append, List.mem_singleton] at hm
        have hv := negOf_val (o := canonAvoid F x (.slot y))
          (by rw [canonAvoid_eval hF]; exact cond_val hF (condOf_mem h₁))
        rw [canonAvoid_eval hF] at hv
        rcases hm with hm | rfl
        · exact holds_condFact hm hv
        · exact holds_isBool (by simp only [Operand.eval, BinOp.eval] at hv ⊢; rw [hv]; split <;> simp)
    · simp at hm

theorem transfer_eq {F : List Fact} {ins : Instr} {x : Nat} (hd : dest ins = some x) :
    transfer F ins = F.filter (!·.mentions x) ++ gen F ins := by
  cases ins <;> simp_all [transfer, dest]

/-- The facts after an instruction that writes `v` to its destination `x` hold, when those before
it hold and those it makes hold after the write. -/
theorem transfer_holds {F : List Fact} {f : Frame} (hF : Holds F f) {ins : Instr} {x : Nat}
    {v : UInt64} (hd : dest ins = some x) (hg : ∀ fa ∈ gen F ins, fa.holds (f.set x v) = true) :
    Holds (transfer F ins) (f.set x v) := by
  rw [transfer_eq hd]
  intro fa hm
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_filter, Bool.not_eq_true'] at hm
    rw [holds_set hm.2]; exact hF _ hm.1
  · exact hg _ hm

/-! ## Stale slots -/

/-- The slots that the facts `F` mark stale. -/
def StaleIn (F : List Fact) (y : Nat) : Prop := Fact.stale y ∈ F

theorem staleIn_transfer {F : List Fact} {ins : Instr} {y : Nat} (hc : ∀ g a d, ins ≠ .call g a d)
    (h : StaleIn F y) (hd : dest ins ≠ some y) : StaleIn (transfer F ins) y := by
  unfold StaleIn at *
  cases hx : dest ins with
  | none => cases ins <;> simp_all [transfer, dest]
  | some x =>
    rw [transfer_eq hx]
    refine List.mem_append_left _ (List.mem_filter.2 ⟨h, ?_⟩)
    simp only [Fact.mentions, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    exact fun e => hd (e ▸ hx)

theorem follows_holds {H G : List Fact} {f : Frame} (h : follows H G = true) (hG : Holds G f) :
    Holds H f := fun fa hm => by
  simp only [follows, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at h
  rcases h with h | h
  · exact absurd (hG _ h) (by simp [Fact.holds])
  rcases h.1 fa hm with h1 | h1
  · cases fa <;> simp_all [Fact.isStale, Fact.holds]
  · exact hG fa h1

theorem follows_stale {H G : List Fact} {f : Frame} {y : Nat} (h : follows H G = true)
    (hG : Holds G f) (hy : StaleIn G y) : StaleIn H y := by
  simp only [follows, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_iff_mem] at h
  rcases h with h | h
  · exact absurd (hG _ h) (by simp [Fact.holds])
  exact (h.2 _ hy).resolve_left (by simp [Fact.isStale])

theorem not_staleIn {F : List Fact} (h : anyStale F = false) (y : Nat) : ¬ StaleIn F y := fun hy => by
  simp only [anyStale, List.any_eq_false] at h; exact absurd rfl (h _ hy)

/-- `t` is `u` except in the clock and the slots of `S`. -/
structure Agree (S : Nat → Prop) (u t : Lin.State) : Prop where
  fn : t.fn = u.fn
  pc : t.pc = u.pc
  stack : t.stack = u.stack
  mem : t.mem = u.mem
  world : t.world = u.world
  blocks : t.blocks = u.blocks
  frame : ∀ y, ¬ S y → t.frame y = u.frame y

theorem Agree.refl (S : Nat → Prop) (u : Lin.State) : Agree S u u :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Agree.frame_eq {F : List Fact} {u t : Lin.State} (h : Agree (StaleIn F) u t)
    (hn : anyStale F = false) : t.frame = u.frame := funext fun y => h.frame y (not_staleIn hn y)

theorem Agree.eval {F : List Fact} {u t : Lin.State} (h : Agree (StaleIn F) u t) {o : Operand}
    (ho : staleOp F o = false) : o.eval t.frame = o.eval u.frame := by
  cases o with
  | imm => rfl
  | slot y => exact h.frame y (by simpa [staleOp, StaleIn] using ho)

theorem Agree.all {F : List Fact} {u t : Lin.State} (h : Agree (StaleIn F) u t) :
    ∀ {cs : List Cmp}, (Cmp.ops cs).all (!staleOp F ·) = true →
      cs.all (Cmp.holds t.frame) = cs.all (Cmp.holds u.frame)
  | [], _ => rfl
  | c :: cs, hc => by
    simp only [Cmp.ops, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [List.all_cons, Cmp.holds, h.eval hc.1, h.eval hc.2.1, h.all hc.2.2]

/-- An instruction that reads no stale slot steps states that agree off the stale slots to states
that agree off the stale slots it does not write, and advances their clocks alike. -/
theorem exec_agree {costModel : CostModel} {D : UInt64} {oracle : Oracle} {P : Prog} {fn : Lin.Fn} {ins : Instr} {F : List Fact}
    {u t v : Lin.State} (hA : Agree (StaleIn F) u t) (hc : clean F fn.ret ins = true)
    (he : Lin.exec costModel D oracle P fn ins u = some v) :
    ∃ t', Lin.exec costModel D oracle P fn ins t = some t' ∧
      Agree (fun y => StaleIn F y ∧ dest ins ≠ some y ∧ ins ≠ .ret) v t' ∧ t'.clock + u.clock = t.clock + v.clock := by
  have hset : ∀ {x : Nat} {a b : UInt64} {i : Instr}, i ≠ .ret → a = b →
      ∀ y, ¬ (StaleIn F y ∧ some x ≠ some y ∧ i ≠ .ret) →
      t.frame.set x a y = u.frame.set x b y := fun {x} {a} {b} {i} hi hab y hy => by
    subst hab; simp only [Frame.set]
    split
    · rfl
    · exact hA.frame y fun h => hy ⟨h, by simp_all, hi⟩
  have keep : ∀ {d : Option Nat} {i : Instr}, i ≠ .ret → ∀ y, ¬ (StaleIn F y ∧ d ≠ some y ∧ i ≠ .ret) →
      t.frame y = u.frame y ∨ d = some y :=
    fun {d} {i} hi y hy => by
      by_cases h : StaleIn F y
      · exact .inr (by simpa [h, hi] using hy)
      · exact .inl (hA.frame y h)
  have ⟨hfn, hpc, hst, hm, hw, hb, _⟩ := hA
  cases ins <;> simp only [Lin.exec, Option.some.injEq] at he <;> (try subst he) <;>
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at hc
  case mov x a =>
    exact ⟨_, rfl, ⟨hfn, by simp [hpc], hst, hm, hw, hb, hset (by simp) (hA.eval hc)⟩, by simp⟩
  case bin op x a b =>
    exact ⟨_, rfl, ⟨hfn, by simp [hpc], hst, hm, hw, hb, hset (by simp) (by rw [hA.eval hc.1, hA.eval hc.2])⟩,
      by simp⟩
  case load w x a off =>
    exact ⟨_, rfl, ⟨hfn, by simp [hpc], hst, hm, hw, hb, hset (by simp) (by rw [hA.eval hc, hm])⟩, by simp⟩
  case store w a off b =>
    refine ⟨_, rfl, ⟨hfn, by simp [hpc], hst, by simp [hm, hA.eval hc.1, hA.eval hc.2], hw, hb,
      fun y hy => ?_⟩, by simp⟩
    rcases keep (by simp) y hy with h | h
    · exact h
    · cases h
  case jmp l =>
    refine ⟨_, rfl, ⟨hfn, rfl, hst, hm, hw, hb, fun y hy => ?_⟩, by simp⟩
    rcases keep (by simp) y hy with h | h
    · exact h
    · cases h
  case jz c l =>
    refine ⟨_, rfl, ⟨hfn, by simp [hpc, hA.eval hc], hst, hm, hw, hb, fun y hy => ?_⟩, by simp⟩
    rcases keep (by simp) y hy with h | h
    · exact h
    · cases h
  case jcmp cs l =>
    refine ⟨_, rfl, ⟨hfn, by simp [hpc, hA.all hc], hst, hm, hw, hb, fun y hy => ?_⟩, by simp⟩
    rcases keep (by simp) y hy with h | h
    · exact h
    · cases h
  case call g args d =>
    have e := hA.frame_eq hc
    exact ⟨_, rfl, ⟨rfl, rfl, by simp [e, hfn, hpc, hst], by simp [hm, hb], hw, by simp [hb], fun y _ => by simp [e]⟩, by simp⟩
  case ret =>
    have e : fn.ret.map (Operand.eval t.frame) = fn.ret.map (Operand.eval u.frame) :=
      List.map_congr_left fun o ho => hA.eval (by simpa using List.all_eq_true.1 hc o ho)
    split at he
    · cases he
    rename_i a st hs
    cases he
    simp only [Lin.exec, hst, hs, e]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, hm, hw, by simp [hb], fun y _ => rfl⟩, by simp⟩
  case ext sym nr x args _ =>
    have e := hA.frame_eq hc
    exact ⟨_, rfl, ⟨hfn, by simp [hpc], hst, by simp [e, hm, hw], by simp [e, hm, hw], hb,
      fun y _ => by simp [e, hm, hw]⟩, by simp⟩
  case base x =>
    exact ⟨_, rfl, ⟨hfn, by simp [hpc], hst, hm, hw, hb, hset (by simp) rfl⟩, by simp⟩
  case block x =>
    exact ⟨_, rfl, ⟨hfn, by simp [hpc], hst, hm, hw, hb, hset (by simp) (congrArg (fun b : Blocks => b.cur.base) hb)⟩, by simp⟩
  case tick tk =>
    refine ⟨_, rfl, ⟨hfn, by simp [hpc], hst, hm, hw, hb, fun y hy => ?_⟩, by simp; omega⟩
    rcases keep (by simp) y hy with h | h
    · exact h
    · cases h

theorem memOk_agree {F : List Fact} {u t : Lin.State} (hA : Agree (StaleIn F) u t) {ins : Instr}
    {ret : List Operand} (hc : clean F ret ins = true) :
    ins.memOk t.blocks t.frame = ins.memOk u.blocks u.frame := by
  rw [hA.blocks]
  cases ins <;> simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at hc <;>
    simp only [Lin.Instr.memOk]
  · rw [hA.eval hc]
  · rw [hA.eval hc.1]
  · rw [hA.frame_eq hc]

/-! ## Paths ahead -/

/-- The position and the frame after instruction `i` at position `pc` with frame `f`, when it is
a move, a binary operation, a tick or a jump other than a `jz` on an immediate, which change only
the position, the frame and the clock. A `jz` on an immediate marks a reactor step. -/
def silent (pc : Nat) (i : Instr) (f : Frame) : Option (Nat × Frame) :=
  match i with
  | .mov x a => some (pc + 1, f.set x (a.eval f))
  | .bin op x a b => some (pc + 1, f.set x (op.eval (a.eval f) (b.eval f)))
  | .tick _ => some (pc + 1, f)
  | .jmp l => some (l, f)
  | .jz (.slot y) l => some (if f y = 0 then l else pc + 1, f)
  | .jcmp cs l => some (if cs.all (Cmp.holds f) then pc + 1 else l, f)
  | _ => none

theorem exec_silent {costModel : CostModel} {D : UInt64} {oracle : Oracle} {P : Prog} {fn : Lin.Fn} {i : Instr} {s : Lin.State}
    {l : Nat} {f : Frame} (h : silent s.pc i s.frame = some (l, f)) :
    ∃ c, Lin.exec costModel D oracle P fn i s = some { s with pc := l, frame := f, clock := c } := by
  cases i
  case jz c l' => cases c <;> simp only [silent, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl⟩
  all_goals simp only [silent, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl⟩

theorem memOk_silent {pc : Nat} {i : Instr} {f : Frame} {l : Nat} {f' : Frame}
    (h : silent pc i f = some (l, f')) (b : Blocks) (g : Frame) :
    i.memOk b g = true := by
  cases i <;> simp_all [silent, Lin.Instr.memOk]

/-- `t` is `s` after `n` steps of `P` that `silent` describes, with the clock of `s`. -/
inductive Hops (P : Prog) : Nat → Lin.State → Lin.State → Prop
  | refl (s : Lin.State) : Hops P 0 s s
  | hop {n : Nat} {s t : Lin.State} {fn : Lin.Fn} {i : Instr} {l : Nat} {f : Frame} :
      s.world.halted = false → P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
      silent s.pc i s.frame = some (l, f) → Hops P n { s with pc := l, frame := f } t →
      Hops P (n + 1) s t

/-- The steps change only the position and the frame. -/
theorem Hops.same {P : Prog} {n : Nat} {s t : Lin.State} (h : Hops P n s t) :
    t = { s with pc := t.pc, frame := t.frame } := by
  induction h with
  | refl => rfl
  | hop _ _ _ _ _ ih => exact ih

theorem Hops.clock {P : Prog} {n : Nat} {s t : Lin.State} (h : Hops P n s t) (c : Nat) :
    Hops P n { s with clock := c } { t with clock := c } := by
  induction h with
  | refl => exact .refl _
  | hop hw hf hi hj _ ih => exact .hop hw hf hi hj ih

theorem Hops.step {P : Prog} {costModel : CostModel} {D : UInt64} {oracle : Oracle} {n : Nat} {s t s' : Lin.State}
    (h : Hops P (n + 1) s t) (hs : Lin.step costModel D P oracle s = some s') :
    Hops P n s' { t with clock := s'.clock } := by
  cases h with
  | hop hw hf hi hj h =>
    obtain ⟨c, he⟩ := exec_silent (costModel := costModel) (oracle := oracle) hj
    rw [Lin.step_fetch hw hf hi (memOk_silent hj _ _), he] at hs
    cases hs; exact h.clock c

/-- What a taken edge tells holds in frame `f`. -/
def Taken.Means (f : Frame) : Taken → Prop
  | .none => True
  | .zero x => f x = 0
  | .fails cs => cs.all (Cmp.holds f) = false

theorem Taken.kill_means {f : Frame} {k : Taken} (hk : k.Means f) (x : Nat) (v : UInt64) :
    (k.kill x).Means (f.set x v) := by
  cases k with
  | none => trivial
  | zero y =>
    simp only [Taken.kill]; split
    · trivial
    · rename_i h; simpa [Taken.Means, Frame.set_ne _ _ h] using hk
  | fails cs =>
    simp only [Taken.kill]; split
    · trivial
    · rename_i h; simpa [Taken.Means, all_set (Bool.eq_false_iff.2 h)] using hk

theorem Taken.zeroes_spec {F : List Fact} {f : Frame} (hF : Holds F f) {k : Taken} {y : Nat}
    (hk : k.Means f) (h : k.zeroes F y = true) : f y = 0 := by
  simp only [Taken.zeroes, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · simpa [Fact.holds] using hF _ h
  · cases k with
    | none => cases h
    | zero x => simp only [beq_iff_eq] at h; subst h; exact hk
    | fails cs =>
      simp only [List.contains_iff_mem] at h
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

/-- The facts after skipping an instruction that writes `v` to its destination `x` hold. -/
theorem skip_holds {F : List Fact} {f : Frame} (hF : Holds F f) {ins : Instr} {x : Nat}
    {v : UInt64} (hd : dest ins = some x) (hg : ∀ fa ∈ gen F ins, fa.holds (f.set x v) = true) :
    Holds (skipFacts F ins x) (f.set x v) := fun fa hm => by
  rcases List.mem_append.1 hm with hm | hm
  · exact transfer_holds hF hd hg fa hm
  · simp only [List.mem_singleton] at hm; subst hm; rfl

theorem staleIn_skip {F : List Fact} {ins : Instr} {x y : Nat} (hd : dest ins = some x)
    (h : StaleIn F y) : StaleIn (skipFacts F ins x) y := by
  by_cases hy : y = x
  · subst hy; exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact List.mem_append_left _
      (staleIn_transfer (by intro g a d e; subst e; cases hd) h (by rw [hd]; simpa using Ne.symm hy))

theorem ne_of_not_staleIn_skip {F : List Fact} {ins : Instr} {x y : Nat}
    (h : ¬ StaleIn (skipFacts F ins x) y) : y ≠ x := fun e =>
  h (e ▸ List.mem_append_right _ (List.mem_singleton_self _))

/-- The path of `walk` is a run of steps that `silent` describes, which ends in a frame in which
the facts on arrival hold and that differs from the first only in the slots stale on arrival. -/
theorem walk_hops {P : Prog} {s : Lin.State} {fn : Lin.Fn} (hw : s.world.halted = false)
    (hf : P.funs[s.fn]? = some fn) :
    ∀ (n l l' : Nat) (F : List Fact) (k : Taken) (f : Frame) (H : List Fact), Holds F f →
      k.Means f → walk (fn.code[·]?) F k n l l' = some H →
      ∃ m f', Hops P m { s with pc := l, frame := f } { s with pc := l', frame := f' } ∧
        Holds H f' ∧ (∀ y, ¬ StaleIn H y → f' y = f y) ∧ ∀ y, StaleIn F y → StaleIn H y
  | 0, l, l', F, k, f, H, hF, _, h => by
    simp only [walk] at h; split at h
    · cases h; subst l; exact ⟨0, f, .refl _, hF, fun _ _ => rfl, fun _ h => h⟩
    · cases h
  | n + 1, l, l', F, k, f, H, hF, hk, h => by
    simp only [walk] at h
    split at h
    · cases h; subst l; exact ⟨0, f, .refl _, hF, fun _ _ => rfl, fun _ h => h⟩
    have step : ∀ {i : Instr} {l₂ : Nat} {f₂ : Frame} {F₂ : List Fact} {k₂ : Taken},
        fn.code[l]? = some i → silent l i f = some (l₂, f₂) → Holds F₂ f₂ → k₂.Means f₂ →
        (∀ y, ¬ StaleIn F₂ y → f₂ y = f y) → (∀ y, StaleIn F y → StaleIn F₂ y) →
        walk (fn.code[·]?) F₂ k₂ n l₂ l' = some H →
        ∃ m f', Hops P m { s with pc := l, frame := f } { s with pc := l', frame := f' } ∧
          Holds H f' ∧ (∀ y, ¬ StaleIn H y → f' y = f y) ∧ ∀ y, StaleIn F y → StaleIn H y :=
      fun {i} {l₂} {f₂} {F₂} {k₂} hi hj hF₂ hk₂ hfr hst hw' => by
        obtain ⟨m, f', hm, hH, hfr', hst'⟩ := walk_hops hw hf n l₂ l' F₂ k₂ f₂ H hF₂ hk₂ hw'
        exact ⟨m + 1, f', .hop hw hf hi hj hm, hH, fun y hy => (hfr' y hy).trans
          (hfr y fun h => hy (hst' y h)), fun y hy => hst' y (hst y hy)⟩
    split at h
    · rename_i l₂ hc
      exact step hc rfl hF hk (fun _ _ => rfl) (fun _ h => h) h
    · rename_i y l₂ hc
      split at h
      · rename_i hz
        exact step hc (by simp [silent, Taken.zeroes_spec hF hk hz]) hF hk
          (fun _ _ => rfl) (fun _ h => h) h
      split at h
      · rename_i hn
        exact step hc (by simp [silent, show f y ≠ 0 from nonZero_eval hF hn]) hF hk (fun _ _ => rfl) (fun _ h => h) h
      · cases h
    · rename_i cs l₂ hc
      split at h
      · rename_i hz
        exact step hc (by simp [silent, Taken.fails_spec hF hk hz]) hF hk
          (fun _ _ => rfl) (fun _ h => h) h
      · cases h
    · rename_i x a hc
      exact step hc rfl (skip_holds hF rfl (gen_mov hF)) (Taken.kill_means hk x _)
        (fun y hy => Frame.set_ne _ _ (ne_of_not_staleIn_skip hy)) (fun _ h => staleIn_skip rfl h) h
    · rename_i op x a b hc
      exact step hc rfl (skip_holds hF rfl (gen_bin hF)) (Taken.kill_means hk x _)
        (fun y hy => Frame.set_ne _ _ (ne_of_not_staleIn_skip hy)) (fun _ h => staleIn_skip rfl h) h
    · rename_i t hc
      exact step hc rfl hF hk (fun _ _ => rfl) (fun _ h => h) h
    · cases h

/-! ## The refinement -/

section Lock
variable {P P' : Prog} {FS : Array (Array (List Fact))}

/-- The parts of an accepted check. -/
abbrev Checked (P P' : Prog) (FS : Array (Array (List Fact))) : Prop := Passed P P' (fnOk FS)

theorem checked_of (h : check P P' FS = true) : Checked P P' FS := passed_of h

theorem fnOk_spec {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) :
    fn'.frame = fn.frame ∧ fn'.ret = fn.ret ∧ factsOf FS i 0 = [] ∧
      fn'.code.length = fn.code.length ∧
      ∀ pc ins, fn.code[pc]? = some ins → ∃ ins', fn'.code[pc]? = some ins' ∧
        instrRw (fn.code[·]?) (factsOf FS i) pc ins ins' = true ∧
        clean (factsOf FS i pc) fn'.ret ins' = true ∧ succOkN FS i pc ins' = true := by
  simp only [fnOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨-, hfr⟩, -⟩, hr⟩, he⟩, hc⟩ := h
  obtain ⟨hl, hk⟩ := all2_spec hc
  exact ⟨hfr, hr, he, hl, fun pc ins h => by simpa [and_assoc] using hk pc ins h⟩

variable (P FS) in
/-- The facts of the running position hold in a state, and every suspended activation returns to
a position with no facts. -/
def Inv (t : Lin.State) : Prop :=
  (∀ fn, P.funs[t.fn]? = some fn → Holds (factsOf FS t.fn t.pc) t.frame) ∧
    ∀ a ∈ t.stack, factsOf FS a.fn a.pc = []

/-- The rewrite keeps each function's block size. -/
theorem fnOk_data {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) : fn'.data = fn.data := by
  simp only [fnOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- A call places the same block in the rewritten program. -/
theorem data_eq (hc : Checked P P' FS) (g : Nat) :
    (P'.funs[g]?.map (·.data)).getD 0 = (P.funs[g]?.map (·.data)).getD 0 := by
  cases h : P.funs[g]? with
  | some fn =>
    obtain ⟨fn', hf', hok⟩ := hc.fn _ _ h
    simp [hf', fnOk_data hok]
  | none =>
    have : P'.funs[g]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢; rw [hc.len]; exact h
    simp [this]

theorem holds_nil (f : Frame) : Holds [] f := fun _ h => by cases h

variable (P FS) in
/-- What a step of `P'` from a state `u` of `P` to `v` does, in a function whose facts at `u` are
`F`, when `u` steps to `s'` in `P`: `s'` reaches a state `w` by steps that `silent` describes, the
facts hold in `w`, `v` agrees with `w` off the slots stale at `w`, and a slot stale in `F` that
`ins'` does not write is stale at `w` unless `ins'` is a return. -/
def Sync (F : List Fact) (ins' : Instr) (s' v : Lin.State) : Prop :=
  ∃ m w, Hops P m s' w ∧ Inv P FS w ∧ Agree (StaleIn (factsOf FS w.fn w.pc)) w v ∧
    v.clock = w.clock ∧
    ∀ y, StaleIn F y → dest ins' ≠ some y → ins' ≠ .ret → StaleIn (factsOf FS w.fn w.pc) y

/-- After an instruction other than a call that falls through, whose successor's facts follow,
the facts of the next position hold when those of `transfer` do. -/
theorem sync_next {s : Lin.State} {ins' : Instr} (hc : ∀ g a d, ins' ≠ .call g a d)
    (hsucc : follows (factsOf FS s.fn (s.pc + 1)) (transfer (factsOf FS s.fn s.pc) ins') = true)
    {f : Frame} (hT : Holds (transfer (factsOf FS s.fn s.pc) ins') f) {st : List Lin.Act}
    (hst : ∀ a ∈ st, factsOf FS a.fn a.pc = []) {mem : Flat.Heap} {w : World} {clk : Nat}
    {bl : Blocks} :
    Sync P FS (factsOf FS s.fn s.pc) ins' ⟨s.fn, s.pc + 1, f, st, mem, w, clk, bl⟩
      ⟨s.fn, s.pc + 1, f, st, mem, w, clk, bl⟩ :=
  ⟨0, _, .refl _, ⟨fun _ _ => follows_holds hsucc hT, hst⟩, Agree.refl _ _, rfl,
    fun _ hy hd _ => follows_stale hsucc hT (staleIn_transfer hc hy hd)⟩

/-- The facts of the successor of an instruction that writes no slot and falls through. -/
theorem succ_same {s : Lin.State} {ins' : Instr} (hsucc : succOk FS s.fn s.pc ins' = true)
    (hd : dest ins' = none) (hn : ∀ l, ins' ≠ .jmp l) (hc : ∀ g a d, ins' ≠ .call g a d)
    (hr : ins' ≠ .ret) (hz : ∀ c l, ins' ≠ .jz c l) (hj : ∀ cs l, ins' ≠ .jcmp cs l) :
    follows (factsOf FS s.fn (s.pc + 1)) (transfer (factsOf FS s.fn s.pc) ins') = true := by
  cases ins' <;> simp_all [succOk, transfer, dest]

theorem succ_next {s : Lin.State} {ins' : Instr} (hsucc : succOk FS s.fn s.pc ins' = true)
    {x : Nat} (hd : dest ins' = some x) :
    follows (factsOf FS s.fn (s.pc + 1)) (transfer (factsOf FS s.fn s.pc) ins') = true := by
  cases ins' <;> simp_all [succOk, dest]

/-- A step to position `l` with frame `f`, where the facts `F` hold and `f` differs from the
frame of `s` only in slots stale in `F`, matched by a jump to `l'`, checked by `reaches`. -/
theorem sync_walk {s : Lin.State} {fn : Lin.Fn} (hh : s.world.halted = false)
    (hf : P.funs[s.fn]? = some fn) (hI : Inv P FS s) {F : List Fact} {k : Taken} {f : Frame}
    (hF : Holds F f) (hk : k.Means f) (hfr : ∀ y, ¬ StaleIn F y → f y = s.frame y)
    (hst : ∀ y, StaleIn (factsOf FS s.fn s.pc) y → StaleIn F y) {l l' : Nat} {ins' : Instr}
    (hr : reaches (fn.code[·]?) (factsOf FS s.fn) F k fuel l l' = true) :
    Sync P FS (factsOf FS s.fn s.pc) ins' { s with pc := l, frame := f } { s with pc := l' } := by
  unfold reaches at hr
  split at hr
  · rename_i H hw
    obtain ⟨m, f', hm, hH, hfr', hst'⟩ := walk_hops hh hf fuel l l' F k f H hF hk hw
    refine ⟨m, _, hm, ⟨fun _ _ => follows_holds hr hH, hI.2⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => ((hfr' y fun h => hy (follows_stale hr hH h)).trans
        (hfr y fun h => hy (follows_stale hr hH (hst' y h)))).symm⟩, rfl,
      fun y hy _ _ => follows_stale hr hH (hst' y (hst y hy))⟩
  · cases hr

/-- A jump that goes to `l'` where the source goes to `l`, checked by `reaches`. -/
theorem sync_jump {s : Lin.State} {fn : Lin.Fn} (hh : s.world.halted = false)
    (hf : P.funs[s.fn]? = some fn) (hI : Inv P FS s) {k : Taken} (hk : k.Means s.frame)
    {l l' : Nat} {ins' : Instr}
    (hr : reaches (fn.code[·]?) (factsOf FS s.fn) (factsOf FS s.fn s.pc) k fuel l l' = true) :
    Sync P FS (factsOf FS s.fn s.pc) ins' { s with pc := l } { s with pc := l' } :=
  sync_walk hh hf hI (hI.1 fn hf) hk (fun _ _ => rfl) (fun _ h => h) hr

theorem fall_sub {F : List Fact} {ins : Instr} {fa : Fact} (h : fa ∈ F) : fa ∈ fallFacts F ins := by
  cases ins <;> simp_all [fallFacts]

theorem fall_holds {F : List Fact} {f : Frame} (hF : Holds F f) {ins : Instr}
    (hc : ∀ cs l, ins = .jcmp cs l → cs.all (Cmp.holds f) = true) : Holds (fallFacts F ins) f := by
  cases ins <;> try exact hF
  rename_i cs l
  intro fa hm
  simp only [fallFacts, List.mem_append, List.mem_filterMap] at hm
  rcases hm with hm | ⟨fb, hb, he⟩
  · exact hF _ hm
  · cases fb <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    have := hc _ _ rfl
    simp only [Fact.holds, cond_val hF hb, this, ite_true, beq_self_eq_true]

/-- The fall-through edge of a jump, with the facts `G` on it. -/
theorem sync_fall {s : Lin.State} {G : List Fact} (hI : Inv P FS s)
    (hG : Holds G s.frame) (hsub : ∀ fa ∈ factsOf FS s.fn s.pc, fa ∈ G) {ins' : Instr}
    (h : follows (factsOf FS s.fn (s.pc + 1)) G = true) :
    Sync P FS (factsOf FS s.fn s.pc) ins' { s with pc := s.pc + 1 } { s with pc := s.pc + 1 } :=
  ⟨0, _, .refl _, ⟨fun _ _ => follows_holds h hG, hI.2⟩, Agree.refl _ _, rfl,
    fun _ hy _ _ => follows_stale h hG (hsub _ hy)⟩

/-- What `step_sync` knows when it reaches the case analysis on the instruction. This is evidence
that a step of `P` from `s` to `s'` executes `ins` of `fn`, whose rewrite in `P'` is `ins'` of `fn'`. -/
structure StepFacts (P P' : Prog) (FS : Array (Array (List Fact))) (costModel : CostModel)
    (D : UInt64) (oracle : Oracle) (s s' : Lin.State) (fn fn' : Lin.Fn) (ins ins' : Instr) :
    Prop where
  /-- the world has not halted -/
  halted : s.world.halted = false
  /-- `fn` is the running function of `P` -/
  fn_eq : P.funs[s.fn]? = some fn
  /-- the invariant holds in `s` -/
  inv : Inv P FS s
  /-- `ins` satisfies the memory obligations in `P'` -/
  memOk : ins.memOk s.blocks s.frame = true
  /-- executing `ins` in `s` gives `s'` -/
  exec : Lin.exec costModel D oracle P fn ins s = some s'
  /-- `ins'` touches no slot that its facts have lost -/
  clean : clean (factsOf FS s.fn s.pc) fn'.ret ins' = true
  /-- the facts at the successors of `ins'` follow from those after it -/
  succ : succOk FS s.fn s.pc ins' = true
  /-- the rewrite returns the same words -/
  ret : fn'.ret = fn.ret

/-- Unfold the instruction rewrite relation `instrRw` in hypothesis `h` for a pair of instructions
and split it into its conditions. -/
macro "instr_rw" " at " h:ident : tactic => `(tactic|
  simp only [instrRw, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, Lin.Instr.mov.injEq,
    Lin.Instr.load.injEq, Lin.Instr.call.injEq, Lin.Instr.ext.injEq, Lin.Instr.tick.injEq,
    Lin.Instr.base.injEq, Lin.Instr.block.injEq, reduceCtorEq] at $h:ident)

/-- The step matches when `jz c l` is rewritten to `jz c' l'`, as in `step_sync_key`, that is for two zero tests. -/
theorem step_sync_jz_jz (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {s s' : Lin.State} {fn fn' : Lin.Fn} (c : Operand) (l : Nat) (c' : Operand) (l' : Nat)
    (facts : StepFacts P P' FS costModel D oracle s s' fn fn' (.jz c l) (.jz c' l'))
    (hrw : instrRw (fn.code[·]?) (factsOf FS s.fn) s.pc (.jz c l) (.jz c' l') = true) :
    ((Instr.jz c' l').memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' (.jz c' l') s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) (.jz c' l') s' v := by
  obtain ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ := facts
  have hF := hI.1 fn hf
  instr_rw at hrw
  obtain ⟨hj, hr⟩ := hrw
  have hcc := jzSame_zero hF hj
  simp only [Lin.exec, Option.some.injEq] at hex; subst hex
  simp only [succOk] at hsucc
  refine ⟨rfl, _, rfl, ?_⟩
  by_cases hz : c'.eval s.frame = 0
  · simp only [hz, hcc.1 hz, ite_true]
    have hk : (Taken.of (.jz c' l')).Means s.frame := by
      cases c' <;> simp_all [Taken.of, Taken.Means]
    exact sync_jump hh hf hI hk hr
  · simp only [hz, mt hcc.2 hz, ite_false]
    exact sync_fall hI hF (fun _ h => h) hsucc

/-- The step matches when `jz c l` is rewritten to `jcmp cs l'`, as in `step_sync_key`, that is for a zero test rewritten to a comparison. -/
theorem step_sync_jz_jcmp (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {s s' : Lin.State} {fn fn' : Lin.Fn} (c : Operand) (l : Nat) (cs : List Cmp) (l' : Nat)
    (facts : StepFacts P P' FS costModel D oracle s s' fn fn' (.jz c l) (.jcmp cs l'))
    (hrw : instrRw (fn.code[·]?) (factsOf FS s.fn) s.pc (.jz c l) (.jcmp cs l') = true) :
    ((Instr.jcmp cs l').memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' (.jcmp cs l') s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) (.jcmp cs l') s' v := by
  obtain ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ := facts
  have hF := hI.1 fn hf
  instr_rw at hrw
  cases c with
  | imm => simp at hrw
  | slot x =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.contains_iff_mem] at hrw
  obtain ⟨⟨-, hm⟩, hr⟩ := hrw
  have hv := cond_val hF hm
  simp only [Lin.exec, Option.some.injEq] at hex; subst hex
  simp only [succOk] at hsucc
  refine ⟨rfl, _, rfl, ?_⟩
  cases ha : cs.all (Cmp.holds s.frame)
  · simp only [ha] at hv
    simp only [Flat.eval_slot, hv, ite_true, Bool.false_eq_true, ite_false]
    exact sync_jump (k := .fails cs) hh hf hI ha hr
  · simp only [ha] at hv
    simp only [Flat.eval_slot, hv, ite_true]
    exact sync_fall hI (fall_holds hF fun _ _ e => by cases e; exact ha) (fun _ h => fall_sub h) hsucc

/-- The step matches when `jcmp cs l` is rewritten to `jcmp cs' l'`, as in `step_sync_key`, that is for two comparisons. -/
theorem step_sync_jcmp_jcmp (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {s s' : Lin.State} {fn fn' : Lin.Fn} (cs : List Cmp) (l : Nat) (cs' : List Cmp) (l' : Nat)
    (facts : StepFacts P P' FS costModel D oracle s s' fn fn' (.jcmp cs l) (.jcmp cs' l'))
    (hrw : instrRw (fn.code[·]?) (factsOf FS s.fn) s.pc (.jcmp cs l) (.jcmp cs' l') = true) :
    ((Instr.jcmp cs' l').memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' (.jcmp cs' l') s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) (.jcmp cs' l') s' v := by
  obtain ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ := facts
  have hF := hI.1 fn hf
  instr_rw at hrw
  obtain ⟨hcs, hr⟩ := hrw
  have hall : cs'.all (Cmp.holds s.frame) = cs.all (Cmp.holds s.frame) := cmpsRw_all hF hcs
  simp only [Lin.exec, Option.some.injEq] at hex; subst hex
  simp only [succOk] at hsucc
  refine ⟨rfl, _, rfl, ?_⟩
  simp only [hall]
  cases ha : cs.all (Cmp.holds s.frame)
  · simp only [Bool.false_eq_true, ite_false]
    exact sync_jump (k := .fails cs') hh hf hI (hall.trans ha) hr
  · simp only [ite_true]
    exact sync_fall hI (fall_holds hF fun _ _ e => by cases e; exact hall.trans ha)
      (fun _ h => fall_sub h) hsucc

/-- The step matches when `call g args d` is rewritten to `call g' args' d'`, as in `step_sync_key`, that is for two calls. -/
theorem step_sync_call_call (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {s s' : Lin.State} {fn fn' : Lin.Fn} (g : Nat) (args : List Operand) (d : Nat) (g' : Nat) (args' : List Operand) (d' : Nat)
    (facts : StepFacts P P' FS costModel D oracle s s' fn fn' (.call g args d) (.call g' args' d'))
    (hrw : instrRw (fn.code[·]?) (factsOf FS s.fn) s.pc (.call g args d) (.call g' args' d') = true) :
    ((Instr.call g' args' d').memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' (.call g' args' d') s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) (.call g' args' d') s' v := by
  obtain ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ := facts
  have hF := hI.1 fn hf
  instr_rw at hrw
  obtain ⟨rfl, rfl, rfl⟩ := hrw
  simp only [Lin.exec, Option.some.injEq] at hex; subst hex
  refine ⟨rfl, _, rfl, 0, _, .refl _, ⟨fun gf hg => ?_, fun a ha => ?_⟩,
    by simp only [data_eq hc]; exact Agree.refl _ _, rfl,
    fun y hy _ _ => absurd hy (not_staleIn (by simpa [clean] using hcl) y)⟩
  · obtain ⟨gf', -, hgok⟩ := hc.fn _ _ hg
    rw [(fnOk_spec hgok).2.2.1]; exact holds_nil _
  · simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simpa [succOk] using hsucc
    · exact hI.2 a ha

/-- The step matches when `ret` is rewritten to `ret`, as in `step_sync_key`, that is for two returns. -/
theorem step_sync_ret_ret (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {s s' : Lin.State} {fn fn' : Lin.Fn} 
    (facts : StepFacts P P' FS costModel D oracle s s' fn fn' (.ret) (.ret))
    (hrw : instrRw (fn.code[·]?) (factsOf FS s.fn) s.pc (.ret) (.ret) = true) :
    ((Instr.ret).memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' (.ret) s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) (.ret) s' v := by
  obtain ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ := facts
  have hF := hI.1 fn hf
  instr_rw at hrw
  simp only [Lin.exec] at hex
  split at hex
  · cases hex
  rename_i a st hst
  cases hex
  refine ⟨rfl, _, by simp only [Lin.exec, hst, hret], 0, _, .refl _, ⟨fun _ _ => ?_,
    fun b hb => hI.2 b ?_⟩, Agree.refl _ _, rfl, fun _ _ _ h => absurd rfl h⟩
  · show Holds (factsOf FS a.fn a.pc) _
    rw [hI.2 a (by rw [hst]; exact List.mem_cons_self)]; exact holds_nil _
  · rw [hst]; exact List.mem_cons_of_mem _ hb

/-- The step of `P'` that matches a step of `P`, instruction by instruction: when `ins'` rewrites
`ins` under the facts at `s`, `ins'` meets its memory obligation and executes to a state `v` that
`Sync` relates to `s'`. The proof is a case analysis on the pair of instructions. -/
theorem step_sync_key (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {s s' : Lin.State} {fn fn' : Lin.Fn} {ins ins' : Instr}
    (facts : StepFacts P P' FS costModel D oracle s s' fn fn' ins ins')
    (hrw : instrRw (fn.code[·]?) (factsOf FS s.fn) s.pc ins ins' = true) :
    (ins'.memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' ins' s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) ins' s' v := by
  obtain ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ := facts
  have hF := hI.1 fn hf
  have hrw0 := hrw
  cases ins <;> cases ins' <;> instr_rw at hrw
  case base.base x x' =>
    obtain rfl := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨hmo, _, rfl, sync_next (by simp) (succ_next hsucc rfl)
      (transfer_holds hF rfl (fun _ h => by simp [gen] at h)) hI.2⟩
  case block.block x x' =>
    obtain rfl := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨hmo, _, rfl, sync_next (by simp) (succ_next hsucc rfl)
      (transfer_holds hF rfl (fun _ h => by simp [gen] at h)) hI.2⟩
  case mov.mov x a x' a' =>
    obtain ⟨rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨hmo, _, rfl, sync_next (by simp) (succ_next hsucc rfl)
      (transfer_holds hF rfl (gen_mov hF)) hI.2⟩
  case bin.bin op x a b op' x' a' b' =>
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨rfl, _, rfl, ?_⟩
    have hT := transfer_holds hF rfl (gen_bin hF (op := op) (x := x) (a := a') (b := b'))
    rw [opRw_eval hF ha, opRw_eval hF hb] at hT ⊢
    exact sync_next (by simp) (succ_next hsucc rfl) hT hI.2
  case bin.mov op x a b x' a' =>
    obtain ⟨⟨rfl, ha⟩, hb⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨rfl, _, rfl, ?_⟩
    have hT := transfer_holds hF rfl (gen_mov hF (x := x) (a := a'))
    rw [opRw_eval hF ha] at hT ⊢
    rw [idImm_eval hF hb]
    exact sync_next (by simp) (succ_next hsucc rfl) hT hI.2
  case jz.jmp c l l' =>
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨rfl, _, rfl, ?_⟩
    rcases hrw with ⟨hz, hr⟩ | ⟨⟨hn, rfl⟩, hfo⟩
    · simp only [isZero_eval hF hz, ite_true]
      exact sync_jump (k := .none) hh hf hI trivial hr
    · simp only [nonZero_eval hF hn, ite_false]
      exact sync_fall hI hF (fun _ h => h) hfo
  case mov.jmp x a l' =>
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨rfl, _, rfl, sync_walk hh hf hI (skip_holds hF rfl (gen_mov hF)) (k := .none) trivial
      (fun y hy => Frame.set_ne _ _ (ne_of_not_staleIn_skip hy)) (fun _ h => staleIn_skip rfl h) hrw⟩
  case bin.jmp op x a b l' =>
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨rfl, _, rfl, sync_walk hh hf hI (skip_holds hF rfl (gen_bin hF)) (k := .none) trivial
      (fun y hy => Frame.set_ne _ _ (ne_of_not_staleIn_skip hy)) (fun _ h => staleIn_skip rfl h) hrw⟩
  case load.load w x a off w' x' a' off' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨hmo, _, rfl, sync_next (by simp) (succ_next hsucc rfl)
      (transfer_holds hF rfl (fun _ h => by simp [gen] at h)) hI.2⟩
  case store.store w a off b w' a' off' b' =>
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    refine ⟨by simpa [Lin.Instr.memOk] using hmo, _, rfl, ?_⟩
    rw [byteRw_store hF hb]
    exact sync_next (by simp) (succ_same hsucc rfl (by simp) (by simp) (by simp) (by simp) (by simp))
      (by simpa [transfer, dest] using hF) hI.2
  case jmp.jmp l l' =>
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨rfl, _, rfl, sync_jump (k := .none) hh hf hI trivial hrw⟩
  case jz.jz c l c' l' =>
    exact step_sync_jz_jz hc c l c' l' ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ hrw0
  case jz.jcmp c l cs l' =>
    exact step_sync_jz_jcmp hc c l cs l' ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ hrw0
  case jcmp.jcmp cs l cs' l' =>
    exact step_sync_jcmp_jcmp hc cs l cs' l' ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ hrw0
  case call.call g args d g' args' d' =>
    exact step_sync_call_call hc g args d g' args' d' ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ hrw0
  case ret.ret =>
    exact step_sync_ret_ret hc ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ hrw0
  case ext.ext sym nr x args c sym' nr' x' args' c' =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨hmo, _, rfl, sync_next (by simp) (succ_next hsucc rfl)
      (transfer_holds hF rfl (fun _ h => by simp [gen] at h)) hI.2⟩
  case tick.tick t t' =>
    subst hrw
    simp only [Lin.exec, Option.some.injEq] at hex; subst hex
    exact ⟨rfl, _, rfl, sync_next (by simp) (succ_same hsucc rfl (by simp) (by simp) (by simp) (by simp) (by simp))
      (by simpa [transfer, dest] using hF) hI.2⟩

/-- From a state `s` in which the facts hold, a step of `P` is matched by a step of `P'` from any
state that agrees with `s` off the stale slots, which advances the clock alike, to a state that
agrees off the stale slots with a state that the source reaches by steps that `silent` describes,
in which the facts hold. -/
theorem step_sync (hc : Checked P P' FS) {costModel : CostModel} {D : UInt64} {oracle : Oracle} {s t s' : Lin.State}
    (hI : Inv P FS s) (hA : Agree (StaleIn (factsOf FS s.fn s.pc)) s t)
    (hs : Lin.step costModel D P oracle s = some s') :
    ∃ m w t', Lin.step costModel D P' oracle t = some t' ∧ Hops P m s' w ∧ Inv P FS w ∧
      Agree (StaleIn (factsOf FS w.fn w.pc)) w t' ∧ t'.clock + s.clock = t.clock + s'.clock := by
  cases hh : s.world.halted
  case true =>
    rw [Lin.step_halted costModel D P oracle s hh] at hs; cases hs
    exact ⟨0, s, t, Lin.step_halted costModel D P' oracle t (hA.world ▸ hh), .refl _, hI, hA, by omega⟩
  case false =>
  obtain ⟨fn, hf⟩ : ∃ fn, P.funs[s.fn]? = some fn := by
    cases h : P.funs[s.fn]? with
    | none => simp [Lin.step, hh, h] at hs
    | some fn => exact ⟨fn, rfl⟩
  obtain ⟨ins, hi, hmo, hex⟩ := Sel.step_fetch_inv hh hf hs
  obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
  obtain ⟨hfr, hret, -, -, hcode⟩ := fnOk_spec hok
  obtain ⟨ins', hi', hrw, hcl, hsucc⟩ := hcode _ _ hi
  have hF := hI.1 fn hf
  replace hsucc : succOk FS s.fn s.pc ins' = true := by
    simp only [succOkN, Bool.or_eq_true] at hsucc
    exact hsucc.resolve_left fun h => by simpa [Fact.holds] using hF _ (List.contains_iff_mem.1 h)
  -- the step of `P'` from `s`, matched with that of `P`
  suffices key : (ins'.memOk s.blocks s.frame = true) ∧ ∃ v, Lin.exec costModel D oracle P' fn' ins' s = some v ∧
      Sync P FS (factsOf FS s.fn s.pc) ins' s' v by
    obtain ⟨hmo', v, hv, m, w, hm, hIw, hAw, hcl', hcarry⟩ := key
    obtain ⟨t', ht', hA', hclk⟩ := exec_agree hA hcl hv
    have hw : w.clock = s'.clock := by have e := congrArg Lin.State.clock hm.same; exact e
    refine ⟨m, w, t', ?_, hm, hIw, ⟨by rw [hA'.fn, hAw.fn], by rw [hA'.pc, hAw.pc],
      by rw [hA'.stack, hAw.stack], by rw [hA'.mem, hAw.mem], by rw [hA'.world, hAw.world], by rw [hA'.blocks, hAw.blocks],
      fun y hy => ?_⟩, by omega⟩
    · rw [Lin.step_fetch (hA.world ▸ hh) (hA.fn ▸ hf') (hA.pc ▸ hi')
        ((memOk_agree hA hcl).trans hmo')]
      exact ht'
    · rw [hA'.frame y fun h => hy (hcarry y h.1 h.2.1 h.2.2), hAw.frame y hy]
  exact step_sync_key hc ⟨hh, hf, hI, hmo, hex, hcl, hsucc, hret⟩ hrw

/-- The rewrite keeps every call. -/
theorem call_of_rw {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) {g : Nat}
    {args : List Operand} {d : Nat} (hm : Instr.call g args d ∈ fn'.code) :
    Instr.call g args d ∈ fn.code := by
  obtain ⟨-, -, -, hl, hk⟩ := fnOk_spec h
  obtain ⟨pc, hpc⟩ := List.mem_iff_getElem?.1 hm
  have hlt : pc < fn.code.length := by
    rw [← hl]; exact (List.getElem?_eq_some_iff.1 hpc).1
  obtain ⟨ins', h1, h2, -⟩ := hk pc _ (List.getElem?_eq_getElem hlt)
  rw [hpc] at h1; cases h1
  have e : fn.code[pc] = .call g args d := by
    cases hi : fn.code[pc] <;> rw [hi] at h2 <;> simp_all [instrRw]
  exact e ▸ List.getElem_mem hlt

/-- The rewrite keeps every C call. -/
theorem cStack_of_rw {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) {ins' : Instr}
    (hm : ins' ∈ fn'.code) (hpos : 0 < ins'.cStack) : ∃ ins ∈ fn.code, ins'.cStack ≤ ins.cStack := by
  obtain ⟨-, -, -, hl, hk⟩ := fnOk_spec h
  obtain ⟨pc, hpc⟩ := List.mem_iff_getElem?.1 hm
  have hlt : pc < fn.code.length := by
    rw [← hl]; exact (List.getElem?_eq_some_iff.1 hpc).1
  obtain ⟨ins'', h1, h2, -⟩ := hk pc _ (List.getElem?_eq_getElem hlt)
  rw [hpc] at h1; cases h1
  refine ⟨_, List.getElem_mem hlt, ?_⟩
  cases ins' <;> simp only [Lin.Instr.cStack, Nat.lt_irrefl] at hpos ⊢
  cases hi : fn.code[pc] <;> rw [hi] at h2 <;> simp_all [instrRw, Lin.Instr.cStack]

theorem inv_init (hc : Checked P P' FS) (start : Start) : Inv P FS (P.init start) :=
  ⟨fun fn hf => by
    obtain ⟨_, -, hok⟩ := hc.fn _ _ hf
    rw [show (P.init start).pc = 0 from rfl, (fnOk_spec hok).2.2.1]; exact holds_nil _,
   fun _ h => by cases h⟩

/-- An accepted check gives a refinement counted in whole frames. The source runs ahead to a state
`u` by the steps the target skipped, which the index counts, and the target agrees with `u` off
the slots stale there. -/
def lockOfCheck (h : check P P' FS = true) : Lock P P' 0 0 where
  Idx := Nat
  lt := (· < ·)
  ltWf := Nat.lt_wfRel.wf
  R n s t := ∃ u, Hops P n s u ∧ Inv P FS u ∧ Agree (StaleIn (factsOf FS u.fn u.pc)) u t
  init start := ⟨0, P.init start, .refl _, inv_init (checked_of h) start, by
    rw [show P'.init start = P.init start by simp [Lin.Prog.init, (checked_of h).main]]
    exact Agree.refl _ _⟩
  step {costModel D oracle n s t s'} hR hs := by
    obtain ⟨u, hH, hI, hA⟩ := hR
    cases n with
    | zero =>
      cases hH
      obtain ⟨m, w, t', ht, hm, hI', hA', hclk⟩ := step_sync (checked_of h) hI hA hs
      exact .inl ⟨m, t', 1, Nat.one_pos, Sem.run_one ht, ⟨w, hm, hI', hA'⟩, by omega⟩
    | succ n =>
      exact .inr ⟨n, Nat.lt_succ_self n, _, hH.step hs, hI,
        ⟨hA.fn, hA.pc, hA.stack, hA.mem, hA.world, hA.blocks, hA.frame⟩⟩
  world hR := by
    obtain ⟨u, hH, -, hA⟩ := hR
    have e := congrArg Lin.State.world hH.same; exact hA.world.trans e
  boundary {n s t} hR hs hb := by
    obtain ⟨fn, l, hf, hi⟩ := hb
    obtain ⟨u, hH, -, hA⟩ := hR
    cases hH with
    | hop _ hf' hi' hj _ =>
      rw [hf] at hf'; cases hf'; rw [hi] at hi'; cases hi'
      simp [silent] at hj
    | refl =>
    obtain ⟨fn', hf', hok⟩ := (checked_of h).fn _ _ hf
    obtain ⟨ins', hi', hrw, -⟩ := (fnOk_spec hok).2.2.2.2 _ _ hi
    refine ⟨hA.stack.trans hs, fn', ?_⟩
    rw [hA.fn, hA.pc]
    cases ins' <;> simp only [instrRw, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
      reduceCtorEq, Bool.false_eq_true, isZero, nonZero, jzSame, or_false] at hrw
    case jz c l' => obtain ⟨rfl, -⟩ := hrw; exact ⟨_, hf', hi'⟩
    all_goals simp at hrw
  stackBytes frameModel := by
    rw [FrameModel.words_zero]
    exact (checked_of h).stackBytes_le fun _ _ _ _ _ hok =>
      ⟨(fnOk_spec hok).1 ▸ Nat.le_refl _, fnOk_data hok, fun _ _ _ hm => ⟨_, _, call_of_rw hok hm⟩,
        fun _ hm hpos => cStack_of_rw hok hm hpos⟩
  wf _ := wfCheck_sound (checked_of h).wf
  mem := (checked_of h).mem

end Lock

/-- The pass is a refinement counted in whole frames: the accepted rewrite, or the identity. -/
def lock (P : Prog) : Lock P (branches P) 0 0 := by
  unfold branches; dsimp only
  split
  · rename_i h; exact lockOfCheck h
  · exact Lock.id P 0 0

end Millipede.RegAlloc.Branch
