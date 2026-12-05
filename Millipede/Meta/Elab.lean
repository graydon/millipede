module

public import Millipede.Meta.Elab.Program
public meta import Millipede.Meta.Elab.Program

@[expose] public meta section

/-!
# The `mp def` elaborator

The command `mp def f (x : UInt64) (r : &mut Pt) requires P : T := body` turns a function written
in the surface language into a Core term and a set of declarations about it, in four stages.

1. The body is elaborated into the named A-normal form `AExp` of `Millipede.Meta.ANF`, in which
   every operand of an operation is an atom and each compound operand is bound to a fresh
   temporary. Types are checked on the way, and an error is reported at the subterm that causes
   it.
2. Linearity and borrowing are checked by `AExp.check`, which mirrors `Exp.check` on
   names, so that errors point at source positions.
3. `emit` turns the ANF term into the typed de Bruijn term `f.exp`, resolving variables by name.
   The last parameter is index 0.
4. Declarations about `f.exp` are generated, each checked by the kernel.

The first stage accepts places such as `x`, `p.f`, `a[i]` and slices `a[lo...<hi]`, the
statements of `do` notation, structure literals and updates, enum constructors and `match`,
borrows such as `let r := &mut p`, and calls that pass `&p` or `&mut p`. A Lean constant of type
`Ctor ps t` is applied like a function, which is how a library adds constructors beyond the
derived ones. A structure whose Lean constructor is private to another module is sealed, so
outside that module it cannot be built and its fields cannot be written. A statement such as an
assignment, a call with `&mut` arguments or a borrow takes the rest of its block as its
continuation, so it is spliced in front of that rest instead of being nested inside a `let`.

A slice parameter `(s : &[T; n])` is followed by a hidden `UInt64` parameter `s.len`, which
callers fill in from the slice they pass. The function's precondition then says that `s.len` is
at most `n` and that every cell below it is full, so an access `s[i]` is safe wherever `i < s.len`
is evident. A loop bound is a size expression over literals, `Nat` constants and `s.len`, with
`Nat` meaning.

The fourth stage generates the following declarations.
- `f.exp`, the term. A function with reference parameters or a `requires` clause is a reference
  function, whose result type `T × (M₁ × … × Unit)` adds the final values of its `&mut`
  parameters, last parameter first, and which also gets `f.req` and `f.fnRef`. Any other function
  gets `f.fn`.
- `f`, the simp-normal form of the meaning of `f.exp`, which is an ordinary Lean function. It
  lives in `Id` when no extern call is reached and in `StateM World` with an oracle argument
  otherwise, and its `&mut` parameters are extra results.
- `f.exp_run` or `f.exp_denoteM`, and `f.exp_denote`, the equations between the meaning of
  `f.exp` and `f`.
- `f.lexp`, the term that calls each callee by its signature, and `f.calleeVals` for a pure
  function or `f.calleeSems` for an effectful one, which give each callee's meaning as its normal
  form. `f.lexp_run` or `f.lexp_denoteM`, and `f.lexp_denote`, state that the meaning of `f.lexp`
  under them is `f`. Both normal forms are computed and must agree, which checks the term that
  calls by signature against the body form until the body form is deleted.
- `f.wf`, proved by kernel evaluation of the fast checker `Exp.chk` on `f.exp` and by the `wf`
  theorems of the callees at its call sites.
- `f.isPure` when the term calls no extern and `f` is generated, `f.total` when the term has no
  partial operation, and
  `f.syms`, which lists the extern symbols it can call. Each is proved from the term without its
  callees' bodies and from the callees' theorems of the same name, which is what a caller cites.
- `f.safe`, which says that the term's obligations hold under the precondition, and `f.Safe`, the
  form that callers cite. The verified analyser of `Millipede.Meta.Analyse` is tried first and the
  tactic `mp_safe` after it, and when both fail the goal is left as `f.SafeGoal` for `mp prove`.

`mp program` builds a `Program` from an `init` and a `step` function. Its safety and invariant are
handled in `Millipede.Meta.Program`, and contracts in `Millipede.Meta.Contracts`.

The option `mp.normalForm false` skips `f` and its equations, and then no caller can have them
either, so a caller is declared under the same option. `mp def` waits for the kernel's check of each
theorem it generates (`addThmChecked`), so a rejected one stops the `mp def` before the function is
registered. The option `mp.autoSafe false` skips the attempt at the obligations, though `f.SafeGoal`
is still defined, and `mp.autoSafe.maxHeartbeats` bounds the attempt so that a failing one gives up
early.

The normal form is computed by `simp` with the fixed lemma set of `Millipede.Meta.Sem`. Because
`simp` does not rewrite instance arguments, the `Decidable` instances of `if`s are then
synthesised again and a second pass proves the two forms equal. Finally the carriers of tuple
types are expanded to nested products, so that `vcgen` and `simp` can use a callee's specification
at its declared type. The normal form is computed with every loop bound and callee abstracted
(`normalFormOfExp`), so that the kernel's check of the equation does not evaluate a loop. The
rewrite of a construct that has a continuation, such as a `let`, is a step of the proof, so the
kernel checks the equation without evaluating the meaning of the continuation at each step.

An owned or `&mut` parameter of linear type is used exactly once, while a `&` parameter of linear
type is never moved and so is not counted.

The design is described in doc/design/embedding.md.
The elaborator is split into the modules `Millipede.Meta.Elab.Context`, `Places`, `Syntax`, `Emit`,
`Decls`, `Invariants`, `MpDef` and `Program`, each importing the one before.
-/
