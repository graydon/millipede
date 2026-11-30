module

public import Millipede.Compile.Lin

@[expose] public section

/-!
# The region bases a module's functions pass

A function compiled on its own owns the memory need that its signature records, from the region
base its caller passes, and passes each callee a region base inside that memory. The check here
shows this of a module's allocated code. A base fact of a function at a position says that a slot
holds the function's region base plus an offset. The facts at each position are computed by a
forward analysis and then checked one instruction at a time. At a function's entry the facts name
the locations that hold its base slot, a copy or an addition of an immediate makes a new fact, and
every other write of a slot removes the slot's facts. At a call the callee's region base must be
the caller's base plus an offset at which the callee's memory need fits in the caller's.

The entry function of a program is checked too. Its region base is the data region's address,
which its `base` instruction reads, so in the entry function `base x` makes the fact that `x` holds
the region base. No function may call the entry function.
-/

namespace Millipede.Mod

open Lin (Instr)
open Flat (Operand)

/-- The base facts of a position: each pair `(x, c)` says that slot `x` holds the region base plus
`c` (data). -/
abbrev BFacts := List (Nat × Nat)

/-- The facts of `fs` about slots other than `x`. -/
def BFacts.kill (fs : BFacts) (x : Nat) : BFacts := fs.filter (·.1 != x)

/-- The offsets that `fs` gives slot `y`. -/
def BFacts.offs (fs : BFacts) (y : Nat) : List Nat :=
  fs.filterMap fun (z, c) => if z = y then some c else none

/-- The facts after an instruction other than a call or a jump, for a function whose memory need
is `mi` and which is the entry function when `top` holds: a move from a slot copies the slot's
facts, an addition of an immediate to a slot shifts them while they stay within the memory need,
`base x` in the entry function makes `x` hold the region base, and every other write removes the
facts of the slot it writes. -/
def BFacts.next (mi : Nat) (top : Bool) (fs : BFacts) : Instr → BFacts
  | .mov x (.slot y) => (fs.offs y).map (x, ·) ++ fs.kill x
  | .bin .add x (.slot y) (.imm n) =>
    ((fs.offs y).filter (· + n.toNat ≤ mi)).map (fun c => (x, c + n.toNat)) ++ fs.kill x
  | .base x => if top then (x, 0) :: fs.kill x else fs.kill x
  | .mov x _ | .bin _ x _ _ | .load _ x _ _ | .ext _ _ x _ _ => fs.kill x
  | _ => fs

/-- Whether the facts `t` at a successor are among `fs`, where `none` marks a position the
analysis did not reach. -/
def BFacts.sub (t : Option BFacts) (fs : BFacts) : Bool :=
  match t with
  | some ts => ts.all (fs.contains ·)
  | none => false

/-- Whether the argument operand that lands in location `x` is a slot with offset `c` in `fs`. -/
def BFacts.argAt (fs : BFacts) (args : List Operand) (x c : Nat) : Bool :=
  match args[x]? with
  | some (.slot y) => fs.contains (y, c)
  | _ => false

/-- The offsets to try for a callee's region base: those of the argument operand in the first
location of `xs`, and zero when `xs` is empty. -/
def BFacts.cands (fs : BFacts) (args : List Operand) : List Nat → List Nat
  | [] => [0]
  | x :: _ => match args[x]? with
    | some (.slot y) => fs.offs y
    | _ => []

/-- What the check reads of a module's view (data): its number of imports, the number of the entry
function when the module holds it, the memory need of each function, the number of words each
function returns, the locations that hold an import's base slot at its entry, the live locations
that hold an own function's base slot at its entry, and the facts at each position of each own
function. -/
structure BaseView where
  base : Nat
  top : Option Nat
  mem : Nat → Nat
  rl : Nat → Nat
  impBase : Nat → List Nat
  seed : Nat → List Nat
  facts : Nat → Nat → Option BFacts

/-- The check of a call of `g` with arguments `args` and destination `d` from function `i` with
the facts `fs`, followed by the facts `t` at the next position. The callee's base is the caller's
plus an offset `c` at which the callee's memory need fits in the caller's, and the callee is not
the entry function. The facts after the call keep only the slots outside the returned words. -/
def BaseView.callOk (B : BaseView) (i : Nat) (fs : BFacts) (g : Nat) (args : List Operand)
    (d : Nat) (t : Option BFacts) : Bool :=
  if g < B.base then
    (BFacts.cands fs args (B.impBase g)).any (fun c =>
      decide (c + B.mem g ≤ B.mem i) && (B.impBase g).all fun x => fs.argAt args x c) &&
    BFacts.sub t (fs.filter fun (x, _) => x < d || d + B.rl g ≤ x)
  else
    match B.facts g 0 with
    | none => false
    | some e =>
      B.top != some g &&
      (BFacts.cands fs args (e.map (·.1))).any (fun c =>
        decide (c + B.mem g ≤ B.mem i) && e.all fun (x, c0) => fs.argAt args x (c + c0)) &&
      BFacts.sub t (fs.filter fun (x, _) => x < d || d + B.rl g ≤ x)

/-- The check of instruction `ins` at position `pc` of function `i` with the facts `fs`. -/
def BaseView.insOk (B : BaseView) (i pc : Nat) (fs : BFacts) : Instr → Bool
  | .jmp l => BFacts.sub (B.facts i l) fs
  | .jz _ l | .jcmp _ l => BFacts.sub (B.facts i l) fs && BFacts.sub (B.facts i (pc + 1)) fs
  | .ret => true
  | .call g args d => B.callOk i fs g args d (B.facts i (pc + 1))
  | ins => BFacts.sub (B.facts i (pc + 1)) (BFacts.next (B.mem i) (B.top == some i) fs ins)

/-- The check of own function `i` with code `fn`: its entry facts say only that the live locations
of its base slot hold its base, and each reached position passes `insOk`. -/
def BaseView.fnOk (B : BaseView) (i : Nat) (fn : Lin.Fn) : Bool :=
  (match B.facts i 0 with
    | some e => e.all fun (x, c) => c == 0 && (B.seed i).contains x
    | none => false) &&
  fn.code.zipIdx.all fun (ins, pc) => match B.facts i pc with
    | some fs => B.insOk i pc fs ins
    | none => true

/-- The check of the module's own functions `p`, numbered from `B.base`. -/
def BaseView.ok (B : BaseView) (p : List Lin.Fn) : Bool :=
  (p.zipIdx B.base).all fun (fn, i) => B.fnOk i fn

/-! ## The analysis -/

/-- The successors of instruction `ins` at `pc` with their facts, given the facts `fs` before it. -/
def BaseView.succs (rl : Nat → Nat) (mi : Nat) (top : Bool) (pc : Nat) (fs : BFacts) :
    Instr → List (Nat × BFacts)
  | .jmp l => [(l, fs)]
  | .jz _ l | .jcmp _ l => [(l, fs), (pc + 1, fs)]
  | .ret => []
  | .call g _ d => [(pc + 1, fs.filter fun (x, _) => x < d || d + rl g ≤ x)]
  | ins => [(pc + 1, BFacts.next mi top fs ins)]

/-- The facts at a position met by an edge with the facts `o`: those on every edge so far. -/
def BFacts.meet : Option BFacts → BFacts → Option BFacts
  | none, o => some o
  | some a, o => some (a.filter (o.contains ·))

/-- One round of the analysis of the code `code` of a function with memory need `mi`, which is the
entry function when `top` holds. -/
def BaseView.round (rl : Nat → Nat) (mi : Nat) (top : Bool) (code : Array Instr)
    (a : Array (Option BFacts)) : Array (Option BFacts) :=
  (List.range code.size).foldl (fun a pc =>
    match a[pc]?, code[pc]? with
    | some (some fs), some ins =>
      (BaseView.succs rl mi top pc fs ins).foldl (fun a (l, o) =>
        if l < a.size then a.set! l (BFacts.meet a[l]! o) else a) a
    | _, _ => a) a

/-- Rounds of the analysis until nothing changes, at most `fuel` of them. -/
def BaseView.iter (rl : Nat → Nat) (mi : Nat) (top : Bool) (code : Array Instr) :
    Nat → Array (Option BFacts) → Array (Option BFacts)
  | 0, a => a
  | fuel + 1, a =>
    let a' := BaseView.round rl mi top code a
    if a' == a then a else BaseView.iter rl mi top code fuel a'

/-- The facts of one function with code `code`, memory need `mi` and entry locations `seed`, which
is the entry function when `top` holds. -/
def BaseView.analyse (rl : Nat → Nat) (mi : Nat) (top : Bool) (seed : List Nat)
    (code : Array Instr) : Array (Option BFacts) :=
  let a0 := (Array.replicate code.size none).set! 0 (some (seed.map (·, 0)))
  BaseView.iter rl mi top code (code.size + 64) a0

end Millipede.Mod
