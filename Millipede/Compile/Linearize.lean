module

public import Millipede.Compile.Lin
public import Millipede.Compile.Hoist

@[expose] public section

/-!
# The pass from Flat to Lin

`linearize` replaces structured control with labels and jumps. It first hoists the callees of a
Flat program into the table form of `Flat.hoist`, where each distinct callee is one function, and
`linearizeTab` then compiles the table. Function `g` of the table becomes Lin function `g`, with
its declared frame size and the code of its body followed by `ret`. The length `s.len` of the code
of `s` does not depend on where it is placed, so jump targets are computed without looking at
generated code.

`linT s pc` compiles `s` to be placed at position `pc` of the current function, as follows:

- `ite c t e` at `pc` becomes `jz c Le; ⟦t⟧; jmp Lx; Le: ⟦e⟧; Lx:`.
- `while pre c body` at `L` becomes `L: ⟦pre⟧; jz c Lx; ⟦body⟧; jmp L; Lx:`.
- `call g args d` becomes the instruction `call g args d`.

The table lists callees before their callers, so calls go to smaller indices and there is no
recursion. `main` comes last, with frame `fp.frame` and code `⟦fp.main⟧ ++ [jmp self]`, and the
program has the data region `[0, M)`. A Flat program that finishes stutters, and so does its Lin
image, on the self-jump. `Stmt.callBytes frameModel s` is the stack measure at the Flat level, the
maximum over call paths of the declared frames in bytes under `frameModel`, and the Lin static stack
bound equals it exactly.

See doc/design/compiler.md.
-/

namespace Millipede.Lin

open Flat (Stmt)

/-- The number of Lin instructions a Flat statement compiles to. -/
def Stmt.len : Stmt → Nat
  | .skip => 0
  | .seq a b => Stmt.len a + Stmt.len b
  | .ite _ t e => Stmt.len t + Stmt.len e + 2
  | .while pre _ body => Stmt.len pre + Stmt.len body + 2
  | .mov .. | .bin .. | .load .. | .store .. | .call .. | .ext .. | .tick _ | .base _ | .block _ => 1

/-- The number of Lin instructions a statement in table form compiles to. -/
def _root_.Millipede.Flat.Tab.Stmt.len : Flat.Tab.Stmt → Nat
  | .skip => 0
  | .seq a b => a.len + b.len
  | .ite _ t e => t.len + e.len + 2
  | .while pre _ body => pre.len + body.len + 2
  | .mov .. | .bin .. | .load .. | .store .. | .call .. | .ext .. | .tick _ | .base _ | .block _ => 1

/-- Compiles a statement in table form placed at position `pc`. -/
def linT : Flat.Tab.Stmt → Nat → List Instr
  | .skip, _ => []
  | .seq a b, pc => linT a pc ++ linT b (pc + a.len)
  | .mov x a, _ => [.mov x a]
  | .bin op x a b, _ => [.bin op x a b]
  | .load w x a off, _ => [.load w x a off]
  | .store w a off b, _ => [.store w a off b]
  | .ite c t e, pc =>
    [.jz c (pc + t.len + 2)] ++ linT t (pc + 1) ++ [.jmp (pc + t.len + 2 + e.len)] ++
      linT e (pc + t.len + 2)
  | .while pre c body, pc =>
    linT pre pc ++ [.jz c (pc + pre.len + body.len + 2)] ++ linT body (pc + pre.len + 1) ++
      [.jmp pc]
  | .call g args d, _ => [.call g args d]
  | .ext sym nr x args c, _ => [.ext sym nr x args c]
  | .tick t, _ => [.tick t]
  | .base x, _ => [.base x]
  | .block x, _ => [.block x]

/-- The Lin function of a function of the table, whose code is its body followed by `ret`. -/
def linFn (f : Flat.Tab.Fn) : Fn := ⟨f.name, f.frame, linT f.body 0 ++ [.ret], f.ret, f.data⟩

/-- Compiles a program in table form. Function `g` of the table becomes Lin function `g`, and
`main` comes last, with its frame and its code followed by a self-jump. Its memory is the data
region `[0, M)` of `M` bytes. -/
def linearizeTab (tp : Flat.Tab.Prog) (M : Nat) : Prog :=
  { funs := tp.funs.map linFn ++ [⟨"main", tp.frame, linT tp.main 0 ++ [.jmp tp.main.len], [], 0⟩]
    main := tp.funs.length
    mem := M }

/-- The `linearize` pass, which hoists the callees of a Flat program into a table and compiles
the table. For a lowered program `M` is `Program.memBytes`. -/
def linearize (fp : Flat.Prog) (M : Nat) : Prog := linearizeTab (Flat.hoist fp) M

theorem linearizeTab_hoist (fp : Flat.Prog) (M : Nat) :
    linearizeTab (Flat.hoist fp) M = linearize fp M := rfl

/-- The stack measure at the Flat level, in bytes under `frameModel`, of the deepest chain of calls
inside `s`, where each call counts its declared frame and its data block in whole words and a call of a C function `cCallStack` of its
declared stack.
-/
def Stmt.callBytes (frameModel : FrameModel) : Stmt → Nat
  | .seq a b => max (Stmt.callBytes frameModel a) (Stmt.callBytes frameModel b)
  | .ite _ t e => max (Stmt.callBytes frameModel t) (Stmt.callBytes frameModel e)
  | .while pre _ body => max (Stmt.callBytes frameModel pre) (Stmt.callBytes frameModel body)
  | .call _ fr _ body _ _ _ data => frameModel.frame fr + 8 * ((data + 7) / 8) + Stmt.callBytes frameModel body
  | .ext _ _ _ _ c => cCallStack c
  | _ => 0

theorem getElem?_of_prefix {α : Type} {xs ys : List α} {i : Nat} {a : α} (h : xs <+: ys)
    (hi : xs[i]? = some a) : ys[i]? = some a := by
  obtain ⟨r, rfl⟩ := h
  grind

/-- The generated code has exactly `s.len` instructions. -/
theorem linT_length : ∀ (s : Flat.Tab.Stmt) (pc : Nat), (linT s pc).length = s.len
  | .skip, _ => rfl
  | .seq a b, pc => by
    simp only [linT, List.length_append, linT_length a, linT_length b, Flat.Tab.Stmt.len]
  | .ite c t e, pc => by
    simp only [linT, List.length_append, linT_length t, linT_length e, Flat.Tab.Stmt.len,
      List.length_singleton]
    omega
  | .while pre c body, pc => by
    simp only [linT, List.length_append, linT_length pre, linT_length body, Flat.Tab.Stmt.len,
      List.length_singleton]
    omega
  | .mov .., _ | .bin .., _ | .load .., _ | .store .., _ | .call .., _ | .ext .., _ | .tick _, _
  | .base _, _ | .block _, _ => rfl

/-- A hoisted statement compiles to as many instructions as the Flat statement. -/
theorem len_hoistS : ∀ (s : Stmt) (fs : List Flat.Tab.Fn), (Flat.Tab.hoistS s fs).1.len = Stmt.len s
  | .seq a b, fs | .ite _ a b, fs | .while a _ b, fs => by
    simp only [Flat.Tab.hoistS, Flat.Tab.Stmt.len, Stmt.len, len_hoistS a, len_hoistS b]
  | .skip, _ | .mov .., _ | .bin .., _ | .load .., _ | .store .., _ | .call .., _ | .ext .., _
  | .tick _, _ | .base _, _ | .block _, _ => rfl

end Millipede.Lin
