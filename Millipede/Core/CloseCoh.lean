module

public import Millipede.Core.LibProgram
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Closures of a library

`mp def f` emits two terms of `f`. The term `f.lexp` calls each callee by name, as a member of the
callee signatures, and the closure `f.closure` gives one closed body and symbol per callee. The
term `f.exp` is `f.lexp.close f.closure`, so its call sites carry the callees' terms.

`mp program` places the by-name terms of the functions that its `init` and `step` reach in a
library, each after its callees, and proves that the library's closure holds the `exp` terms, by
`FLib.closure_cons_of` and each function's `f.close_eq`. `FLib.distinct_of_closure` gives the
library's functions distinct names when their symbols are distinct.

## Theorem map

`FLib.closure_cons_of` rests on `Exp.close_rename_of`, and `FLib.distinct_of_closure` on
`FnTable.distinct_of_codes`. `LibProgram.closed_eq_of` says that a library program whose closure
holds the `exp` terms closes to the program of those terms.
-/

namespace Millipede

/-- Whether a term calls only by name, with no call that carries a body. -/
def Exp.named {fnSigs : List FSig} : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.named && e₂.named
  | _, _, .ite _ e₁ e₂ => e₁.named && e₂.named
  | _, _, .callB _ _ _ => false
  | _, _, .match_ _ eE eO => eE.named && eO.named
  | _, _, .extMut _ _ k => k.named
  | _, _, .assign _ _ k => k.named
  | _, _, .case _ _ eP eQ => eP.named && eQ.named
  | _, _, .put _ _ _ k => k.named
  | _, _, .take (dflt := _) _ _ k => k.named
  | _, _, .borrowShr _ b k => b.named && k.named
  | _, _, .borrowMut _ b k => b.named && k.named
  | _, _, .borrowMut2 _ b k => b.named && k.named
  | _, _, .callRefB _ _ _ _ _ => false
  | _, _, .callRef _ _ k => k.named
  | _, _, .loop _ _ _ c b k => c.named && b.named && k.named
  | _, _, _ => true

/-- Moving a term to a larger callee list keeps whether it calls only by name. -/
@[simp] theorem Exp.named_rename {fnSigs fnSigs' : List FSig} (fnRen : FRen fnSigs fnSigs') {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : (e.rename fnRen).named = e.named := by
  induction e <;> simp only [Exp.rename, Exp.named, *]

/-- A term moved along a renaming closes, under a closure, as the term closes under the closure
read back along the renaming. -/
theorem Exp.close_rename {fnSigs fnSigs' : List FSig} (fnRen : FRen fnSigs fnSigs') (K : Closure fnSigs') {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) : (e.rename fnRen).close K = e.close (K.pull fnRen) := by
  induction e <;> simp only [Exp.rename, Exp.close, Closure.pull_name, Closure.pull_body, *]

/-- A term that closes to `c` under the closure `Kf`, moved along a renaming under which `Kc` reads
back as `Kf`, closes to `c` under `Kc`. This is how `mp program` closes an `init` that is a
function's by-name term. -/
theorem Exp.close_rename_of {fnSigs fnSigs' : List FSig} {Kc : Closure fnSigs'} (fnRen : FRen fnSigs fnSigs') {Kf : Closure fnSigs}
    (hρ : Kc.pull fnRen = Kf) {varTypes : List Ty} {t : Ty} {e : Exp fnSigs varTypes t} {c : Exp [] varTypes t}
    (hc : e.close Kf = c) : (e.rename fnRen).close Kc = c := by
  rw [Exp.close_rename, hρ, hc]

/-- The table of a closure: each member's symbol, signature and closed body, in the order of the
members. -/
def Closure.table : {fnSigs : List FSig} → Closure fnSigs → FnTable
  | _, .nil => []
  | _, .cons (s := s) n b K => ⟨n, s.params, s.ret, b⟩ :: K.table

/-- Evidence: every body of a library calls only by name. -/
def FLib.Named {importSigs : List FSig} : {fnSigs : List FSig} → FLib importSigs fnSigs → Prop
  | _, .nil => True
  | _, .cons L _ _ _ b => L.Named ∧ b.named = true

/-- Evidence: a library program's library, `init` and `step` call only by name. -/
def LibProgram.Named (p : LibProgram) : Prop :=
  p.lib.Named ∧ p.init.named = true ∧ p.step.named = true

/-- The closure of a library whose names are distinct by their code points has a table of
distinct names, from the closure `Kc` that the library is proved to have. -/
theorem FLib.distinct_of_closure {fnSigs : List FSig} {L : FLib [] fnSigs} {Kc : Closure fnSigs}
    (hK : L.closure = Kc) (cs : List (List Nat))
    (hn : Kc.table.map (·.name) = cs.map String.ofCodes) (hc : codesDistinct cs = true) :
    L.closure.table.Distinct :=
  hK ▸ FnTable.distinct_of_codes _ cs hn hc

/-- Data with evidence: a program over a library that closes to the program `p`, which is what the
frontend lowers with each function of the library lowered once. Its calls are all by name and the
library's names are distinct, so the table of the library's closure is coherent with the closed
program. -/
structure Compile.Lib (p : Program) where
  /-- the program over its library -/
  lp : LibProgram
  /-- the library program closes to `p` -/
  closed : lp.closed = p
  /-- the library, `init` and `step` call only by name -/
  named : lp.Named
  /-- the names of the library are distinct -/
  distinct : lp.lib.closure.table.Distinct

/-- The table of a library's functions, each with its symbol and closed body. -/
def Compile.Lib.T {p : Program} (l : Compile.Lib p) : FnTable := l.lp.lib.closure.table

/-- The closed program of a library program whose library has the closure `Kc` has the closed
forms of `init` and `step` under `Kc`. This is how `mp program` proves that its library program
closes to the program. -/
theorem LibProgram.closed_eq_of {fnSigs : List FSig} {lib : FLib [] fnSigs} {State : Ty}
    {init : Exp fnSigs [] State} {step : Exp fnSigs [State] State} {Kc : Closure fnSigs} (hK : lib.closure = Kc)
    {init' : Exp [] [] State} {step' : Exp [] [State] State} (hi : init.close Kc = init')
    (hs : step.close Kc = step') :
    (LibProgram.mk fnSigs lib State init step).closed = ⟨State, init', step'⟩ := by
  simp only [LibProgram.closed, hK, hi, hs]

/-- The library whose newest entry closes, under the closures of the entries before it, to `c`
has the closure that adds `c` to theirs. `mp program` proves the closure of its library from each
function's `f.close_eq`, with `hρ` by computation on the concrete closures. -/
theorem FLib.closure_cons_of {fnSigs bodySigs : List FSig} {L : FLib [] fnSigs} {Kc : Closure fnSigs}
    (hL : L.closure = Kc) (n : String) (s : FSig) (fnRen : FRen bodySigs fnSigs) {Kf : Closure bodySigs}
    (hρ : Kc.pull fnRen = Kf) {b : Exp bodySigs s.params s.ret} {c : Exp [] s.params s.ret} (hc : b.close Kf = c) :
    (L.cons n s fnRen b).closure = .cons n c Kc := by
  simp only [FLib.closure, hL, hρ, hc]

theorem Exp.denote_of_close {fnSigs : List FSig} {K : Closure fnSigs} {varTypes : List Ty} {t : Ty}
    {e : Exp fnSigs varTypes t} {c : Exp [] varTypes t} (hc : e.close K = c) (oracle : Oracle) (env : Env varTypes)
    (w : World) : e.denote oracle (K.sem oracle) env w = c.denote oracle .nil env w := by
  rw [← hc, Exp.close_denote]

end Millipede
