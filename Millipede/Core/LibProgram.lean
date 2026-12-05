module

public import Millipede.Core.Program
public import Millipede.Core.LibMap

@[expose] public section

/-!
# Programs over a library

A library program calls its functions by name. Its `init` and `step` are typed against the
signatures `fnSigs` of a library `lib : FLib [] fnSigs`, and they run under the library's meaning
`lib.sem oracle .nil`, so a call reads its callee's meaning from the library and never carries the
callee's body.

The closed program `p.closed` replaces each call by name with a call that carries its callee's body.
A `Closure fnSigs` holds one closed body per member of `fnSigs`, and `FLib.closure` builds it from
the library, each body closed under the closures of the bodies before it.

## Theorem map

`Exp.close_denote` relates a closed term to the term under the meaning of the closed bodies, and
`FLib.closure_sem` says that the closed bodies mean what the library means.
-/

namespace Millipede

/-! ## Closures -/

/-- Data: one closed body, with its symbol, for each member of a signature list. -/
inductive Closure : List FSig → Type 1 where
  | nil : Closure []
  | cons {s : FSig} {fnSigs : List FSig} (name : String) (body : Exp [] s.params s.ret) :
      Closure fnSigs → Closure (s :: fnSigs)

namespace Closure

/-- The symbol of the member `m`. -/
def name : {s : FSig} → {fnSigs : List FSig} → Closure fnSigs → FMem s fnSigs → String
  | _, _, .cons n _ _, .here => n
  | _, _, .cons _ _ K, .there m => K.name m

/-- The closed body of the member `m`. -/
def body : {s : FSig} → {fnSigs : List FSig} → Closure fnSigs → FMem s fnSigs → Exp [] s.params s.ret
  | _, _, .cons _ b _, .here => b
  | _, _, .cons _ _ K, .there m => K.body m

/-- The closure read back along a renaming. -/
def pull {fnSigs' : List FSig} (K : Closure fnSigs') : {fnSigs : List FSig} → FRen fnSigs fnSigs' → Closure fnSigs
  | _, .nil => .nil
  | _, .cons m ρ => .cons (K.name m) (K.body m) (K.pull ρ)

@[simp] theorem pull_name {fnSigs fnSigs' : List FSig} (K : Closure fnSigs') (fnRen : FRen fnSigs fnSigs') {s : FSig}
    (m : FMem s fnSigs) : (K.pull fnRen).name m = K.name (fnRen.get m) := by
  induction fnRen with
  | nil => cases m
  | cons m' fnRen ih => cases m <;> simp only [pull, name, FRen.get, ih]

@[simp] theorem pull_body {fnSigs fnSigs' : List FSig} (K : Closure fnSigs') (fnRen : FRen fnSigs fnSigs') {s : FSig}
    (m : FMem s fnSigs) : (K.pull fnRen).body m = K.body (fnRen.get m) := by
  induction fnRen with
  | nil => cases m
  | cons m' fnRen ih => cases m <;> simp only [pull, body, FRen.get, ih]

/-- The meaning of each closed body. -/
def sem (oracle : Oracle) : {fnSigs : List FSig} → Closure fnSigs → FEnv fnSigs
  | _, .nil => .nil
  | _, .cons _ b K => .cons (fun env w => b.denote oracle .nil env w) (K.sem oracle)

@[simp] theorem sem_get (oracle : Oracle) {fnSigs : List FSig} (K : Closure fnSigs) {s : FSig} (m : FMem s fnSigs) :
    (K.sem oracle).get m = fun env w => (K.body m).denote oracle .nil env w := by
  induction K with
  | nil => cases m
  | cons n b K ih => cases m <;> simp only [sem, body, FEnv.get, ih]

theorem sem_pull (oracle : Oracle) {fnSigs fnSigs' : List FSig} (K : Closure fnSigs') (fnRen : FRen fnSigs fnSigs') :
    (K.pull fnRen).sem oracle = (K.sem oracle).pull fnRen := by
  induction fnRen with
  | nil => rfl
  | cons m fnRen ih => simp only [pull, sem, FEnv.pull, ih, sem_get]

/-- Evidence: every closed body meets its obligations when called with its precondition. -/
def Safe (oracle : Oracle) {fnSigs : List FSig} (K : Closure fnSigs) : Prop :=
  ∀ ⦃s : FSig⦄ (m : FMem s fnSigs) (env : Env s.params) (w : World), s.req env → (K.body m).safe oracle .nil env w

theorem Safe.pull {oracle : Oracle} {fnSigs fnSigs' : List FSig} {K : Closure fnSigs'} (hK : K.Safe oracle)
    (fnRen : FRen fnSigs fnSigs') : (K.pull fnRen).Safe oracle := by
  intro s m env w h
  rw [pull_body]
  exact hK (fnRen.get m) env w h

end Closure

/-! ## Closing a term -/

/-- Replaces every call by name with a call that carries the callee's closed body from `K`. -/
def Exp.close {fnSigs : List FSig} (K : Closure fnSigs) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp [] varTypes t
  | _, _, .atom a => .atom a
  | _, _, .let_ e₁ e₂ => .let_ (e₁.close K) (e₂.close K)
  | _, _, .ite c e₁ e₂ => .ite c (e₁.close K) (e₂.close K)
  | _, _, .prim p args => .prim p args
  | _, _, .callB n body args => .callB n (body.close K) args
  | _, _, .call m args => .callB (K.name m) (K.body m) args
  | _, _, .ok a => .ok a
  | _, _, .err a => .err a
  | _, _, .match_ s eE eO => .match_ s (eE.close K) (eO.close K)
  | _, _, .ext sig args => .ext sig args
  | _, _, .extMut sig args k => .extMut sig args (k.close K)
  | _, _, .mk c args => .mk c args
  | _, _, .read p => .read p
  | _, _, .assign p a k => .assign p a (k.close K)
  | _, _, .case s sp eP eQ => .case s sp (eP.close K) (eQ.close K)
  | _, _, .put p i a k => .put p i a (k.close K)
  | _, _, .take (dflt := _) p i k => .take p i (k.close K)
  | _, _, .borrowShr p b k => .borrowShr p (b.close K) (k.close K)
  | _, _, .borrowMut p b k => .borrowMut p (b.close K) (k.close K)
  | _, _, .borrowMut2 p b k => .borrowMut2 p (b.close K) (k.close K)
  | _, _, .callRefB n req b args k => .callRefB n req (b.close K) args (k.close K)
  | _, _, .callRef (req := req) m args k => .callRefB (K.name m) req (K.body m) args (k.close K)
  | _, _, .guard g => .guard g
  | _, _, .loop n cs init c b k => .loop n cs init (c.close K) (b.close K) (k.close K)

section
variable {fnSigs : List FSig} (oracle : Oracle) (K : Closure fnSigs)

/-- A closed term denotes what the term denotes under the meaning of the closed bodies. -/
theorem Exp.close_denote {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.close K).denote oracle .nil env w = e.denote oracle (K.sem oracle) env w := by
  induction e <;> intro env w <;> simp only [Exp.close, Exp.denote, Closure.sem_get, *]

end

/-! ## The closure of a library -/

/-- The closed body of every function of a library without imports, each closed under the
closures of the bodies before it. -/
def FLib.closure : {fnSigs : List FSig} → FLib [] fnSigs → Closure fnSigs
  | _, .nil => .nil
  | _, .cons L n _ ρ b => .cons n (b.close (L.closure.pull ρ)) L.closure

/-- The closed bodies of a library mean what the library means. -/
theorem FLib.closure_sem (oracle : Oracle) {fnSigs : List FSig} (L : FLib [] fnSigs) :
    L.closure.sem oracle = L.sem oracle .nil := by
  induction L with
  | nil => rfl
  | cons L n s ρ b ih =>
    simp only [FLib.closure, Closure.sem, FLib.sem, Exp.close_denote, Closure.sem_pull, ih]

/-! ## Library programs -/

/-- Data: a reactor program whose `init` and `step` call the functions of `lib` by name. -/
structure LibProgram where
  /-- the signatures of the library's functions -/
  fnSigs : List FSig
  /-- the library, without imports -/
  lib : FLib [] fnSigs
  /-- the type of the root -/
  State : Ty
  /-- builds the root -/
  init : Exp fnSigs [] State
  /-- one reactor step with `&mut root` -/
  step : Exp fnSigs [State] State

namespace LibProgram

/-- The program whose calls carry their callees' closed bodies. -/
def closed (p : LibProgram) : Program where
  State := p.State
  init := p.init.close p.lib.closure
  step := p.step.close p.lib.closure

/-- The root and the world after `init` and `n` steps, under oracle `oracle`, with every call read
from the meaning of the library. -/
def run (p : LibProgram) (oracle : Oracle) : Nat → RunState p.State
  | 0 => .ofPair (p.init.denote oracle (p.lib.sem oracle .nil) .nil World.init)
  | n + 1 =>
    let s := p.run oracle n
    .ofPair (p.step.denote oracle (p.lib.sem oracle .nil) (.cons s.root .nil) s.world)

/-- The event trace after `init` and `n` steps. -/
def events (p : LibProgram) (oracle : Oracle) (n : Nat) : List Event := (p.run oracle n).world.events

/-- Evidence: the library's bodies meet their obligations under their preconditions, and `init` and
every step meet theirs, for every oracle. -/
def Safe (p : LibProgram) : Prop :=
  ∀ oracle : Oracle, p.lib.Safe oracle .nil ∧ p.init.safe oracle (p.lib.sem oracle .nil) .nil World.init ∧
    ∀ n, p.step.safe oracle (p.lib.sem oracle .nil) (.cons (p.run oracle n).root .nil) (p.run oracle n).world

end LibProgram

end Millipede
