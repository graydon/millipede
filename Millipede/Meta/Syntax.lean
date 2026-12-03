module

public import Lean
public import Millipede.Meta.Basic
public meta import Millipede.Meta.Basic

@[expose] public meta section

/-!
# Surface syntax of `mp def`

The body of an `mp def` is parsed with Lean's own term parser, so `let`, `if … then … else`,
operators, numerals, parentheses, `match`, type ascriptions, field access `p.f`, indexing such as
`a[i]`, `a[i]?` and `a[lo...<hi]`, structure literals and updates, anonymous constructors
`⟨a, b⟩` and `#v[…]` look as they do in Lean. Statements are parsed with Lean's own `do` parser,
which covers `let mut x := v`, assignments to `x`, `p.f` and `a[i]`, `for i in lo...<hi do`,
`break`, `continue` and `return`, but they are translated by `elabSeq` and never by Lean's `do`
elaborator.

This module adds term forms that mean something only inside `mp def`, and none of them is
elaborated as an ordinary Lean term.
- `&mut p` and `&p` pass references to calls and make scoped borrows `let r := &mut p; body`, and
  in parameter types they give the modes `(r : &mut T)` and `(r : &T)`.
- `a[lo...<hi]` is the slice of the elements of `a` from `lo` up to, but not including, `hi`. The
  slice parameter types `&[T; n]` and `&mut [T; n]`, also written `Slice T n`, view
  `a[lo...<hi]` for `a : Arr T n`, and a slice has the elements `s[i]` and the length `s.len`.
- `let (x, y) := &mut (a[i], a[j])` binds two references to two elements of one array or slice.

It also declares the commands `mp def`, with an optional `requires` clause and, through
`Millipede.Meta.Contracts`, an optional `ensures` clause, `mp extern`, `mp program`, `mp prove`
and `#mp_cost`. `mp` is not a reserved keyword, so it stays usable as an identifier elsewhere.
The surface language is described in doc/design/language.md.
-/

namespace Millipede.Meta

/-- A group of parameters `(x y : T)`. -/
syntax mpBinder := "(" ident+ " : " term ")"

/-- `mp def f (x y : UInt64) (r : &mut Pt) requires P : T := body` defines `f.exp`, `f`,
`f.exp_denote`, `f.wf`, `f.safe` and related declarations. -/
syntax (name := mpDef) (docComment)? mpKw "def " ident (ppSpace mpBinder)*
  (&" requires " term)? " : " term " := " term : command

register_option mp.inlineDef : Bool := {
  defValue := false
  descr := "set by `mp def inline`: the definition's Core term and normal form are part of the \
    module's interface, and the Core inliner may inline it into a function of another module" }

/-- `mp def inline f … := body` is `mp def f … := body` whose Core term `f.exp` and normal form
`f` are part of the module's interface, as a C header's `static inline` function is. An importer
is rebuilt when the body changes, and the Core inliner may inline a call of `f` from another
module, which it does for no other function. -/
syntax (name := mpDefInline) (docComment)? mpKw "def " &"inline " ident (ppSpace mpBinder)*
  (&" requires " term)? " : " term " := " term : command

/-- Elaborates the command `stx`, an inline form of a command of kind `kind` whose argument 3 is
the token `inline`, as that command without the token and with `mp.inlineDef` set. -/
def elabInlineAs (kind : Lean.Name) (stx : Lean.Syntax) : Lean.Elab.Command.CommandElabM Unit := do
  let a := stx.getArgs
  let base := Lean.Syntax.node stx.getHeadInfo kind (a.extract 0 3 ++ a.extract 4 a.size)
  Lean.Elab.Command.withScope (fun sc => { sc with opts := mp.inlineDef.set sc.opts true })
    (Lean.Elab.Command.elabCommand base)

@[command_elab mpDefInline] def elabMpDefInline : Lean.Elab.Command.CommandElab :=
  elabInlineAs ``mpDef

/-- `&mut p` is an exclusive reference to the place `p` inside `mp def`, or the mode of a
parameter type. -/
syntax (name := mpRefMut) "&mut " term : term

/-- `&p` is a shared reference to the place `p` inside `mp def`, or the mode of a parameter
type. -/
syntax (name := mpRefShr) "&" term : term

/-- `[T; n]` is a slice of elements of type `T` viewing an array of `n` elements, the same type as
`Slice T n`. It is used only as the type of a reference parameter of `mp def`, as in
`(s : &[T; n])` or `(s : &mut [T; n])`. -/
syntax (name := mpSliceTy) "[" term "; " term "]" : term

/-- `mp program name (root : T) init f step g [invariant I]` declares the reactor whose root has
type `T`, built by `f`, which takes no parameters, and stepped by `g`, which takes one `&mut T`
parameter. `I : T → Prop` is an optional root invariant. -/
syntax (name := mpProgram) (docComment)? mpKw &"program " ident " (" &"root" " : " term ") "
  &"init " ident &"step " ident (&" invariant " term)? : command

/-- `mp prove f.safe := proof` proves the obligations of `f`, the goal `f.SafeGoal`, when `mp def`
could not discharge them automatically. -/
syntax (name := mpProve) (docComment)? mpKw &"prove " ident " := " term : command

/-- The declared cost of a C extern: numerals, word parameters `x`, lengths `s.len` of buffers
the function reads, sums and products. -/
declare_syntax_cat mpCostE
syntax num : mpCostE
syntax ident : mpCostE
syntax:65 mpCostE:65 " + " mpCostE:66 : mpCostE
syntax:70 mpCostE:70 " * " mpCostE:71 : mpCostE
syntax "(" mpCostE ")" : mpCostE

/-- `mp extern [noreturn] [c] "sym" name (p : UInt64) (buf : Bytes) : UInt64` declares an extern
and defines `name : ExtSig`. A parameter is a `UInt64` word, an input buffer `Bytes` or `&[U8]`,
an `OutByte` buffer, or an output buffer `&mut [U8]`. With `c` the extern is a C function, which
may declare its cost with `cost e` and its deepest stack use in bytes with `stack n`. -/
syntax (name := mpExtern) (docComment)? mpKw &"extern " (&"noreturn ")? (&"c ")? str ident
  (ppSpace mpBinder)* " : " term:max (&" cost " mpCostE)? (&" stack " num)? : command

/-- `#mp_cost f` prints the static cost bound `f.exp.cost costModel hb` as a formula in the cost
model `costModel`, and `#mp_cost f with costModel` prints its value under the cost model
`costModel`. The mode `hb` is the one in which a call charges the body: `split` for a function with
`&mut` parameters, which hands them back in place, and `copy` otherwise. -/
syntax (name := mpCost) "#mp_cost " ident (" with " term)? : command

end Millipede.Meta
