module

public import Millipede.Compile.Lin
public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# The instruction budget of selected code

The resource clause of `compile_sound` bounds the machine instructions of reactor step `k` by
`p.stepCost k ω t.κ`. The Lin clock is the sum of the weights of the executed `tick`s, and every
other Lin instruction costs nothing on that clock but becomes machine instructions. An ISA states
how many in its `Counts`:

* `ins P g pc fn i` is the number of machine instructions one Lin step of `i` executes, at
  position `pc` of function `g` with code `fn`. It is the length of the selected block, except
  that a `call`'s count runs through the callee's entry sequence and stops before the result
  stores of the call block, a `ret`'s count includes the caller's result stores, one per
  returned word, and `exit`'s count stops at the system call.
* `entry` is the number of instructions of `main`'s entry sequence, which runs before Lin's first
  step.

The two clocks are related by a potential. A certificate `N` gives, for each code position, the
instructions that may still run from there before the credit of later ticks pays for them, or
`none` for an unreached position. `budgetOk C κ P N` checks locally that one Lin step pays for its
machine instructions out of the potential, `ins + N(next) ≤ N(here) + weight`, with the call and
return sequences split between the two frames. It also checks that the result stores after a
return never leave a negative potential behind, that every `jz` on a non-zero constant, the
reactor loop's test, has potential exactly 0, and that `main`'s entry plus the potential at its
first position is at most 0. These checks bound the instructions of every reactor step by the
advance of its Lin clock.

`potential C κ P` computes the least certificate by fixed-point iteration from `-∞`. It is not
trusted, because `compile` runs `budgetOk` on it and refuses the program when the check fails.
The local checks and the certificate are computed from the instruction counts of the program,
`C.ins P`, and the number of words each function returns, which compiled code reads from arrays
built once per program.
-/

namespace Millipede.Sel

/-- An ISA's instruction counts for each Lin step and for `main`'s entry sequence. -/
structure Counts where
  ins : Lin.Prog → Nat → Nat → Lin.Fn → Lin.Instr → Nat
  entry : Lin.Prog → Nat

/-- The frame size of Lin function `g`, or 0 when it is missing. -/
def calleeFrame (P : Lin.Prog) (g : Nat) : Nat := ((P.funs[g]?).map Lin.Fn.frame).getD 0

/-- A potential certificate, which gives `N i pc` for position `pc` of function `i`, or `none`
for an unreached position. -/
abbrev Cert := Nat → Nat → Option Int

/-- The successor `t` is certified and `c + N(t) ≤ v`. -/
def succOk (N : Cert) (i t : Nat) (v : Int) (c : Nat) : Bool :=
  match N i t with
  | some w => decide ((c : Int) + w ≤ v)
  | none => false

/-- The instruction count of one Lin step of a program, `C.ins P`. -/
abbrev InsCount := Nat → Nat → Lin.Fn → Lin.Instr → Nat

/-- The local check at position `pc` of function `i` (whose code is `fn`), certified with
potential `v`, for its instruction, where `ins` counts the machine instructions of a Lin step and
function `g` returns `rl g` words. -/
def instrOk (ins : InsCount) (rl : Nat → Nat) (κ : CostModel) (N : Cert) (i pc : Nat) (fn : Lin.Fn)
    (v : Int) (instr : Lin.Instr) : Bool :=
  match instr with
  | .jmp l => succOk N i l v (ins i pc fn instr)
  | .jz (.imm u) l =>
    if u = 0 then succOk N i l v (ins i pc fn instr)
    else succOk N i (pc + 1) v (ins i pc fn instr) && decide (v = 0)
  | .jz (.slot _) l | .jcmp _ l =>
    succOk N i (pc + 1) v (ins i pc fn instr) && succOk N i l v (ins i pc fn instr)
  | .call g _ _ =>
    match N g 0, N i (pc + 1) with
    | some e, some w =>
      decide ((ins i pc fn instr : Int) + e + (rl g : Int) + w ≤ v) &&
        decide (0 ≤ (rl g : Int) + w)
    | _, _ => false
  | .ret => decide ((ins i pc fn instr : Int) ≤ v + fn.ret.length)
  | .ext _ nr _ _ _ =>
    if nr then decide ((ins i pc fn instr : Int) ≤ v) else succOk N i (pc + 1) v (ins i pc fn instr)
  | .tick t =>
    match N i (pc + 1) with
    | some w => decide ((ins i pc fn instr : Int) + w ≤ v + (t.cost κ : Int))
    | none => false
  | _ => succOk N i (pc + 1) v (ins i pc fn instr)

/-- The local checks along a code list, the first instruction at position `pc`. -/
def codeOk (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) (N : Cert) (i : Nat) (fn : Lin.Fn) :
    Nat → List Lin.Instr → Bool
  | _, [] => true
  | pc, instr :: rest =>
    (match N i pc with
     | some v => instrOk ins rl costModel N i pc fn v instr
     | none => true) && codeOk ins rl costModel N i fn (pc + 1) rest

/-- The local checks of the functions from number `i` on. -/
def funsOk (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) (N : Cert) : Nat → List Lin.Fn → Bool
  | _, [] => true
  | i, fn :: fs => codeOk ins rl costModel N i fn 0 fn.code && funsOk ins rl costModel N (i + 1) fs

variable (C : Counts)

/-- The budget check of certificate `N`. `main`'s entry of `C.entry P` instructions followed by
the potential `N main 0` fits in potential 0, and every certified position passes its local
check. -/
def budgetOk (costModel : CostModel) (P : Lin.Prog) (N : Cert) : Bool :=
  (match N P.main 0 with
   | some v => decide ((C.entry P : Int) + v ≤ 0)
   | none => false) && funsOk (C.ins P) (RegAlloc.retLen P) costModel N 0 P.funs

theorem natAt_frames_eq (P : Lin.Prog) : Lin.natAt P.frames = calleeFrame P := by
  funext g; simp [calleeFrame]

/-! ## Computing a certificate -/

/-- `a + b`, with `none` standing for `-∞`. -/
def addI (c : Int) : Option Int → Option Int
  | some w => some (c + w)
  | none => none

/-- `max`, with `none` standing for `-∞`. -/
def maxI : Option Int → Option Int → Option Int
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

/-- The values computed so far. -/
abbrev Table := Array (Array (Option Int))

/-- Looks up a position in a table. -/
def Table.get (T : Table) (i pc : Nat) : Option Int := (T[i]?.bind fun r => r[pc]?).join

/-- The least potential that position `pc` of function `i` needs given the table, with `none`
standing for `-∞`. -/
def need (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) (T : Table) (i pc : Nat) (fn : Lin.Fn)
    (instr : Lin.Instr) : Option Int :=
  match instr with
  | .jmp l => addI (ins i pc fn instr) (T.get i l)
  | .jz (.imm u) l =>
    if u = 0 then addI (ins i pc fn instr) (T.get i l) else addI (ins i pc fn instr) (T.get i (pc + 1))
  | .jz (.slot _) l | .jcmp _ l =>
    maxI (addI (ins i pc fn instr) (T.get i (pc + 1))) (addI (ins i pc fn instr) (T.get i l))
  | .call g _ _ =>
    match T.get g 0, T.get i (pc + 1) with
    | some e, some w => some ((ins i pc fn instr : Int) + e + rl g + w)
    | _, _ => none
  | .ret => some ((ins i pc fn instr : Int) - fn.ret.length)
  | .ext _ nr _ _ _ => if nr then some (ins i pc fn instr) else addI (ins i pc fn instr) (T.get i (pc + 1))
  | .tick t => addI ((ins i pc fn instr : Int) - t.cost costModel) (T.get i (pc + 1))
  | _ => addI (ins i pc fn instr) (T.get i (pc + 1))

/-- The lower bound a position gets because it follows a `call`: the result stores after the
return must not leave a negative potential. -/
def afterCall (rl : Nat → Nat) (code : Array Lin.Instr) (pc : Nat) : Option Int :=
  match pc with
  | 0 => none
  | q + 1 =>
    match code[q]? with
    | some (.call g _ _) => some (-(rl g : Int))
    | _ => none

/-- One backward sweep over the code of function `i`, from position `pc - 1` down to 0. -/
def sweepFn (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) (i : Nat) (fn : Lin.Fn)
    (code : Array Lin.Instr) : Nat → Table → Table
  | 0, T => T
  | pc + 1, T =>
    let v := match code[pc]? with
      | some (.jz (.imm u) l) =>
        if u = 0 then need ins rl costModel T i pc fn (.jz (.imm u) l)
        else match need ins rl costModel T i pc fn (.jz (.imm u) l) with
          | some x => if x ≤ 0 then some 0 else some x
          | none => some 0
      | some instr => maxI (need ins rl costModel T i pc fn instr) (afterCall rl code pc)
      | none => none
    sweepFn ins rl costModel i fn code pc (T.modify i fun r => r.set! pc v)

/-- One sweep over the functions from number `i` on, taking callees first since they have smaller
numbers. -/
def sweep (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) : Nat → List Lin.Fn → Table → Table
  | _, [], T => T
  | i, fn :: fs, T => sweep ins rl costModel (i + 1) fs (sweepFn ins rl costModel i fn fn.code.toArray fn.code.length T)

/-- Sweeps until nothing changes, at most `fuel` times. -/
def iterate (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) (fs : List Lin.Fn) :
    Nat → Table → Table
  | 0, T => T
  | fuel + 1, T =>
    let T' := sweep ins rl costModel 0 fs T
    if T' == T then T else iterate ins rl costModel fs fuel T'

/-- A certificate for the budget check of the functions `fs`, the least solution of the local
constraints, found by iterating backward sweeps from `-∞`. Positions that stay `none` are
unconstrained. -/
def potentialOf (ins : InsCount) (rl : Nat → Nat) (costModel : CostModel) (fs : List Lin.Fn) : Table :=
  iterate ins rl costModel fs (fs.length + 64) (fs.map fun fn => Array.replicate fn.code.length none).toArray

/-- A certificate for `budgetOk C costModel P`. -/
def potential (costModel : CostModel) (P : Lin.Prog) : Table := potentialOf (C.ins P) (RegAlloc.retLen P) costModel P.funs

/-! ## Counts that agree on the program

The check and the certificate use the counts only at the functions of the program, so counts
that agree there, such as counts that read tables built for the program, give the same results. -/

section Congr
variable {ins ins' : InsCount} {rl : Nat → Nat} {costModel : CostModel}

/-- `ins` and `ins'` agree on the functions `fs`, numbered from `i`. -/
def InsAgree (ins ins' : InsCount) (i : Nat) (fs : List Lin.Fn) : Prop :=
  ∀ k fn, fs[k]? = some fn → ∀ pc instr, ins (i + k) pc fn instr = ins' (i + k) pc fn instr

theorem InsAgree.tail {i : Nat} {fn : Lin.Fn} {fs : List Lin.Fn} (h : InsAgree ins ins' i (fn :: fs)) :
    InsAgree ins ins' (i + 1) fs := fun k fn' hk pc instr => by
  rw [show i + 1 + k = i + (k + 1) by omega]; exact h (k + 1) fn' hk pc instr

theorem InsAgree.head {i : Nat} {fn : Lin.Fn} {fs : List Lin.Fn} (h : InsAgree ins ins' i (fn :: fs))
    (pc : Nat) (instr : Lin.Instr) : ins i pc fn instr = ins' i pc fn instr := h 0 fn rfl pc instr

theorem codeOk_congr {N : Cert} {i : Nat} {fn : Lin.Fn}
    (h : ∀ pc instr, ins i pc fn instr = ins' i pc fn instr) :
    ∀ pc code, codeOk ins rl costModel N i fn pc code = codeOk ins' rl costModel N i fn pc code
  | _, [] => rfl
  | pc, instr :: rest => by simp only [codeOk, instrOk, h, codeOk_congr h (pc + 1) rest]

theorem funsOk_congr {N : Cert} : ∀ {i : Nat} {fs : List Lin.Fn}, InsAgree ins ins' i fs →
    funsOk ins rl costModel N i fs = funsOk ins' rl costModel N i fs
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [funsOk, codeOk_congr h.head, funsOk_congr h.tail]

theorem sweepFn_congr {i : Nat} {fn : Lin.Fn} {code : Array Lin.Instr}
    (h : ∀ pc instr, ins i pc fn instr = ins' i pc fn instr) :
    ∀ pc T, sweepFn ins rl costModel i fn code pc T = sweepFn ins' rl costModel i fn code pc T
  | 0, _ => rfl
  | pc + 1, T => by simp only [sweepFn, need, h, sweepFn_congr h pc]

theorem sweep_congr : ∀ {i : Nat} {fs : List Lin.Fn}, InsAgree ins ins' i fs →
    ∀ T, sweep ins rl costModel i fs T = sweep ins' rl costModel i fs T
  | _, [], _, _ => rfl
  | _, _ :: _, h, T => by simp only [sweep, sweepFn_congr h.head, sweep_congr h.tail]

theorem potentialOf_congr {fs : List Lin.Fn} (h : InsAgree ins ins' 0 fs) :
    potentialOf ins rl costModel fs = potentialOf ins' rl costModel fs := by
  suffices ∀ n T, iterate ins rl costModel fs n T = iterate ins' rl costModel fs n T by simp only [potentialOf, this]
  intro n
  induction n with
  | zero => intro T; rfl
  | succ n ih => intro T; simp only [iterate, sweep_congr h, ih]

end Congr

end Millipede.Sel
