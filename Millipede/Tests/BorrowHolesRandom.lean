module

public import Millipede.Compile.BorrowSoundInv
meta import Millipede.Compile.BorrowSoundInv

/-!
# Random programs through the borrow checker

A generator draws small functions that borrow, reborrow, slice, copy and pass references in
every way the checks allow, from a fixed sequence of seeds. Every function that the checks
accept is run, and every visit of its run must keep the guarantee, `Borrow.NoAlias.Visit.sound`,
be good in the sense of `Borrow.NoAlias.CVisit.good`, and have an outcome that keeps the
invariant, `CVisit.postOk`, which is what `Borrow.NoAlias.Preserved.Statement` and the
statements per constructor say of the run.

The suite catches a seeded bug: with `Borrow.accessArg` passing every argument as a read, which
is the hole the borrow checker had, some accepted functions pass an exclusive reference and a
shared reborrow of it to one call, and the first `#guard` on the runs fails.
-/

namespace Millipede.Tests.BorrowHolesRandom

open Millipede.Core

/-- Run the type, linearity and borrow checks on one function, given the functions it may
call. -/
def checkOne (f : Fn) (callable : List (String × Sig)) : Except String Unit := do
  Check.fn .w64 callable f
  Borrow.fn .w64 f

/-- The state of the generator, a 64-bit linear congruential sequence. This is data. -/
structure R where
  s : Nat

/-- The next number below `n`, and the next state. -/
def R.next (r : R) (n : Nat) : Nat × R :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 2^64
  ((s / 65536) % (max n 1), ⟨s⟩)

/-- A computation that draws random numbers. -/
abbrev G := StateM R
instance : Inhabited Place := ⟨.var 0⟩
instance : Inhabited Val := ⟨.unit⟩

/-- A random number below `n`. -/
def pick (n : Nat) : G Nat := modifyGet fun r => r.next n

/-- A random element of a list. -/
def choose {α} [Inhabited α] (xs : List α) : G α := do
  let i ← pick xs.length
  return xs[i]!

/-- A pair of words. -/
def stru : Ty := .pair .u64 .u64
/-- An enum of two constructors without payloads. -/
def twoTags : Ty := .enum (.cons .unit (.cons .unit .nil)) false

/-- The places of a type without references that the variables of types `env` reach, with
their types. -/
def places (env : List Ty) : List (Place × Ty) :=
  (List.range env.length).flatMap fun i =>
    match env[i]! with
    | .scalar .u64 => [(.var i, .u64)]
    | .arr .u64 2 => [(.var i, .arr .u64 2), (.index (.var i) (.lit .usize 0), .u64),
        (.index (.var i) (.lit .usize 1), .u64)] ++
        ((List.range env.length).filterMap fun j =>
          if env[j]! == .usize then some (.index (.var i) (.var j), .u64) else none)
    | .struct (.cons .u64 (.cons .u64 .nil)) false =>
        [(.var i, stru), (.field (.var i) 0, .u64), (.field (.var i) 1, .u64)]
    | .ref _ t => [(.deref (.var i), t)] ++
        (match t with
         | .struct (.cons .u64 (.cons .u64 .nil)) false =>
           [(.field (.deref (.var i)) 0, .u64), (.field (.deref (.var i)) 1, .u64)]
         | .arr .u64 2 => [(.index (.deref (.var i)) (.lit .usize 0), .u64)]
         | _ => [])
    | .slice _ .u64 => [(.index (.var i) (.lit .usize 0), .u64)]
    | .struct (.cons (.ref true t) (.cons (.ref true u) .nil)) false =>
        [(.deref (.field (.var i) 0), t), (.deref (.field (.var i) 1), u)]
    | _ => []

/-- The variables that hold a reference or a slice. -/
def refVars (env : List Ty) : List Nat :=
  (List.range env.length).filter fun i =>
    match env[i]! with
    | .ref _ _ | .slice _ _ => true
    | _ => false

/-- A borrow of a random place. -/
def genBorrow (env : List Ty) : G (Option (Ty × Exp)) := do
  let ps := places env
  if ps.isEmpty then return none
  let (p, t) ← choose ps
  let e ← choose [true, false]
  return some (.ref e t, .borrow e p)

/-- A call of up to three reference and slice variables, to a callee named by its signature. -/
def genCall (env : List Ty) : G (Option Exp) := do
  let rs := refVars env
  if rs.isEmpty then return none
  let n ← pick 3
  let args ← if (← pick 2) = 0 then pure ((rs.take 2).reverse)
    else (List.range (n + 1)).mapM fun _ => choose rs
  let sig : Sig := ⟨args.map (env[·]!), .u64⟩
  return some (.call (.fn s!"f{args.length}{repr sig.params}") sig (args.map .var))

/-- A random value of a `let`, with its type: a word, an array, a pair, a borrow, a double
borrow, a slice, a copy of a reference, a reference read out of a pair, an `if`, a `match` or
a `let` of borrows, or a block that calls with a borrow. -/
def genBound (env : List Ty) : G (Option (Ty × Exp)) := do
  match ← pick 19 with
  | 16 | 17 | 18 => genBorrow env
  | 12 =>
    let cands := (List.range env.length).filter fun i => env[i]! == .arr .u64 2
    if cands.isEmpty then return none
    let i ← choose cands
    let e ← choose [true, false]
    return some (.ref e .u64, .letIn .usize (.atom (.lit .usize 1)) (.borrow e (.index (.var (i + 1)) (.var 0))))
  | 13 => return some (twoTags, .ctor twoTags (← pick 2) .unit)
  | 14 =>
    let cands := (List.range env.length).filter fun i => env[i]! == twoTags
    if cands.isEmpty then return none
    let i ← choose cands
    -- arms see one more variable
    match ← genBorrow (.unit :: env), ← genBorrow (.unit :: env) with
    | some (t, a), some (u, b) => if t == u then return some (t, .matchEnum (.var i) (.ofList [a, b])) else return none
    | _, _ => return none
  | 15 =>
    match ← genBorrow env with
    | some (t, b) =>
      match ← genCall (t :: env) with
      | some c => return some (.u64, .letIn t b (.seq c (.atom (.lit .u64 1))))
      | none => return none
    | none => return none
  | 0 => return some (.u64, .atom (.lit .u64 3))
  | 1 => return some (.arr .u64 2, .mk (.arr .u64 2) [.lit .u64 1, .lit .u64 2])
  | 2 => return some (stru, .mk stru [.lit .u64 1, .lit .u64 2])
  | 3 | 4 | 5 => genBorrow env
  | 6 => -- borrow2
    let ps := places env
    if ps.isEmpty then return none
    let (p, t) ← choose ps
    let (q, u) ← choose ps
    return some (.pair (.ref true t) (.ref true u), .borrow2 p q)
  | 7 => -- slice
    let cands := (List.range env.length).filter fun i =>
      match env[i]! with
        | .arr .u64 2 | .slice _ .u64 => true
        | _ => false
    if cands.isEmpty then return none
    let i ← choose cands
    let e ← choose [true, false]
    let lo ← pick 2
    return some (.slice e .u64, .slice e (.var i) (.lit .usize lo) (.lit .usize (lo + 1)))
  | 8 => -- copy a ref var
    let cands := (List.range env.length).filter fun i =>
      match env[i]! with
        | .ref .. | .slice .. => true
        | .struct (.cons (.ref true _) (.cons (.ref true _) .nil)) false => true
        | _ => false
    if cands.isEmpty then return none
    let i ← choose cands
    return some (env[i]!, .atom (.var i))
  | 9 => -- read a pair component
    let cands := (List.range env.length).filter fun i =>
      match env[i]! with
        | .struct (.cons (.ref true _) (.cons (.ref true _) .nil)) false => true
        | _ => false
    if cands.isEmpty then return none
    let i ← choose cands
    let k ← pick 2
    match env[i]! with
    | .struct (.cons a (.cons b .nil)) false =>
      return some (if k = 0 then a else b, .read (.field (.var i) k))
    | _ => return none
  | 10 => -- if
    match ← genBorrow env, ← genBorrow env with
    | some (t, a), some (u, b) => if t == u then return some (t, .ite (.lit .bool 1) a b) else return none
    | _, _ => return none
  | _ => return some (.usize, .atom (.lit .usize 1))

/-- A random statement: a call, an assignment or a read. -/
def genStmt0 (env : List Ty) : G (Option Exp) := do
  match ← pick 4 with
  | 0 | 1 => genCall env
  | 2 =>
    let ps := (places env).filter (·.2 == .u64)
    if ps.isEmpty then return none
    let (p, _) ← choose ps
    match ← pick 2 with
    | 0 => return some (.assign p (.atom (.lit .u64 7)))
    | _ =>
      match ← genBound env with
      | some (.u64, b) => return some (.assign p b)
      | _ => return none
  | _ =>
    let ps := places env
    if ps.isEmpty then return none
    let (p, _) ← choose ps
    return some (.read p)

/-- A random statement, inside a loop that may leave by `break` or `continue`, inside a `let`,
in both branches of an `if`, or alone. -/
def genStmt (env : List Ty) : G (Option Exp) := do
  match ← pick 6 with
  | 0 =>
    match ← genStmt0 (.usize :: env) with
    | some b =>
      let k ← pick 3
      let tail : Exp := if k = 0 then .brk else if k = 1 then .cont else .atom .unit
      return some (.loop .usize (.lit .usize 0) (.lit .usize 2) 2 (.seq b (.ite (.lit .bool 1) tail (.atom .unit))))
    | none => return none
  | 1 =>
    match ← genBound env with
    | some (t, b) =>
      match ← genStmt0 (t :: env) with
      | some st => return some (.letIn t b (.seq st (.atom .unit)))
      | none => return none
    | none => return none
  | 2 =>
    match ← genStmt0 env, ← genStmt0 env with
    | some a, some b => return some (.ite (.lit .bool 0) (.seq a (.atom .unit)) (.seq b (.atom .unit)))
    | _, _ => return none
  | _ => genStmt0 env

/-- A random body of `fuel` statements and `let`s, which ends with a call and `return`. -/
def genBody : List Ty → Nat → G Exp
  | env, 0 => do
    match ← genCall env with
    | some c => return .seq c (.ret (.lit .u64 0))
    | none => return .ret (.lit .u64 0)
  | env, fuel + 1 => do
    match ← pick 3 with
    | 0 =>
      match ← genStmt env with
      | some s => return .seq s (← genBody env fuel)
      | none => genBody env fuel
    | _ =>
      match ← genBound env with
      | some (t, b) => return .letIn t b (← genBody (t :: env) fuel)
      | none => genBody env fuel

mutual
/-- The callees of a term with their signatures. -/
partial def callsOf : Exp → List (String × Sig)
  | .call (.fn s) sig _ => [(s, sig)]
  | .letIn _ a b | .seq a b | .ite _ a b => callsOf a ++ callsOf b
  | .assign _ a | .loop _ _ _ _ a => callsOf a
  | .matchEnum _ arms => callsArms arms
  | .switch _ _ arms d => callsArms arms ++ callsOf d
  | _ => []
/-- The callees of a list of terms with their signatures. -/
partial def callsArms : ExpList → List (String × Sig)
  | .nil => []
  | .cons a r => callsOf a ++ callsArms r
end

/-- The environment in which each callee gives back the word 0 and the values it was passed for
its exclusive parameters. -/
def envOf (calls : List (String × Sig)) : Env := fun sym passed world =>
  match calls.lookup sym with
  | some sig =>
    let finals := (sig.params.zip passed).filterMap fun (t, v) => if t.isExclusive then some v else none
    some { result := .u64 0, finals, world }
  | none => none

/-- The context of the runs. -/
def runCtx (calls : List (String × Sig)) : Ctx :=
  { width := .w64, env := envOf calls, oracle := fun _ _ => ⟨0, []⟩ }

/-- The parameter types of the generated functions, each with an argument. -/
def paramChoices : List (Ty × Val) :=
  [(.ref true .u64, .u64 3), (.ref false .u64, .u64 4), (.slice true .u64, .agg [.u64 1, .u64 2]),
   (.slice false .u64, .agg [.u64 1, .u64 2]), (.ref true (.arr .u64 2), .agg [.u64 1, .u64 2]),
   (.u64, .u64 5), (.ref true stru, .agg [.u64 1, .u64 2])]

/-- A random function from a seed, with arguments for its parameters. -/
def genFn (seed fuel : Nat) : Fn × List Val :=
  let go : G (Fn × List Val) := do
    let n ← pick 4
    let ps ← (List.range n).mapM fun _ => choose paramChoices
    let body ← genBody (ps.map (·.1)).reverse fuel
    return ({ name := "t", sig := ⟨ps.map (·.1), .u64⟩, body }, ps.map (·.2))
  (go.run ⟨seed⟩).1


/-- Whether a generated function passes the checks, and if it does, whether every visit of its
run keeps the borrow checker's guarantee, is good and keeps the invariant. -/
def trial (seed : Nat) : Bool × Bool :=
  let (f, args) := genFn seed (5 + seed % 5)
  let calls := callsOf f.body
  match checkOne f calls with
  | .ok () =>
    (true, (Borrow.NoAlias.fnCVisits (runCtx calls) calls f args []).all fun cv =>
      cv.visit.sound .w64 && cv.good && cv.postOk (runCtx calls))
  | .error _ => (false, true)

/-- The trials of `count` seeds. -/
def trials (count : Nat) : List (Bool × Bool) :=
  (List.range count).map fun i => trial (i * 7919 + 13)

-- every run of a function that passes the checks keeps the guarantee and the invariant, and a
-- quarter of the functions pass them
#guard (trials 1500).all (·.2)
#guard (trials 1500).countP (·.1) > 300

end Millipede.Tests.BorrowHolesRandom
