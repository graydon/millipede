module

public import Millipede.Compile.LinSyntax

/-!
# Linearize

`linearize` translates a Flat module to a Lin module over frame slots, one function at a time.
Every instruction that is not control is kept with the same slots, and structured control becomes
labels and jumps.

An `ite` becomes a `jnz` to its then-branch, placed after its else-branch and a `jmp` over the
then-branch. A `block` places a label after its body, a `loop` places one before it, and
`br depth` jumps to the label of the `depth`th enclosing one. Labels are numbered as the
translation goes, so each is placed once, and a `br` with no target jumps to a label that is never
placed, so the Lin code is stuck where the Flat code is.

A function's code ends with `ret []`,
because falling off the end of a Flat body returns no words. The correctness theorem is
`Linearize.correct` in `Millipede.Compile.LinearizeCorrect`.
-/

namespace Millipede.Linearize

open Millipede.Flat (Stmt)

/-- The Lin operand of a Flat operand: a slot becomes the location that is the same slot. -/
@[expose] public def operand : Flat.Operand → Lin.Operand Nat
  | .slot n => .loc n
  | .imm value => .imm value

/-- The code of one statement and the next unused label number. This is data. -/
public structure Out where
  /-- the statement's code -/
  code : List (Lin.Instr Nat)
  /-- the first label number the code does not use -/
  next : Nat

/-- The code of a statement whose enclosing `block`s and `loop`s, innermost first, have the
labels `targets`, with labels numbered from `next` on. -/
@[expose] public def stmt : Stmt → (targets : List Nat) → (next : Nat) → Out
  | .skip, _, next => ⟨[], next⟩
  | .mov dst src, _, next => ⟨[.mov dst (operand src)], next⟩
  | .bin dst op lhs rhs, _, next => ⟨[.bin dst op (operand lhs) (operand rhs)], next⟩
  | .frameAddr dst offset, _, next => ⟨[.frameAddr dst offset], next⟩
  | .load dst width addr offset, _, next => ⟨[.load dst width (operand addr) offset], next⟩
  | .store width addr offset src, _, next =>
    ⟨[.store width (operand addr) offset (operand src)], next⟩
  | .call sym args dsts cCall, _, next => ⟨[.call sym (args.map operand) dsts cCall], next⟩
  | .syscall args dst, _, next => ⟨[.syscall (args.map operand) dst], next⟩
  | .ret vals, _, next => ⟨[.ret (vals.map operand)], next⟩
  | .tick n, _, next => ⟨[.tick n], next⟩
  | .br depth, targets, next =>
    match targets[depth]? with
    | some target => ⟨[.jmp target], next⟩
    | none => ⟨[.jmp next], next + 1⟩
  | .seq first second, targets, next =>
    let firstOut : Out := stmt first targets next
    let secondOut : Out := stmt second targets firstOut.next
    ⟨firstOut.code ++ secondOut.code, secondOut.next⟩
  | .ite cond thenBranch elseBranch, targets, next =>
    -- label `next` starts the then-branch and label `next + 1` ends the statement
    let elseOut : Out := stmt elseBranch targets (next + 2)
    let thenOut : Out := stmt thenBranch targets elseOut.next
    ⟨.jnz (operand cond) next ::
        (elseOut.code ++ (.jmp (next + 1) :: .label next :: (thenOut.code ++ [.label (next + 1)]))),
      thenOut.next⟩
  | .block body, targets, next =>
    let bodyOut : Out := stmt body (next :: targets) (next + 1)
    ⟨bodyOut.code ++ [.label next], bodyOut.next⟩
  | .loop body, targets, next =>
    let bodyOut : Out := stmt body (next :: targets) (next + 1)
    ⟨.label next :: bodyOut.code, bodyOut.next⟩

/-- The Lin function of a Flat function. Its parameter words arrive in slots `0` to
`params - 1`, as in Flat. -/
@[expose] public def fn (flatFn : Flat.Fn) : Lin.Fn Nat where
  name := flatFn.name
  params := List.range flatFn.params
  results := flatFn.results
  dataBytes := flatFn.dataBytes
  stackSlots := 0
  code := (stmt flatFn.body [] 0).code ++ [.ret []]
  hiddenResult := flatFn.hiddenResult
  hiddenCalls := flatFn.hiddenCalls

end Millipede.Linearize

namespace Millipede

/-- Translate a Flat module to Lin over frame slots, one function at a time. -/
@[expose] public def linearize (flatModule : Flat.Module) : Lin.Module Nat where
  name := flatModule.name
  fns := flatModule.fns.map Linearize.fn
  externs := flatModule.externs

end Millipede
