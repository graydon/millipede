module

public import Millipede.Core.Program
public import Millipede.Core.LibMap

@[expose] public section

/-!
# Programs over a library

A library program calls its functions by name. Its `init` and `step` are typed against the
signatures `Δ` of a library `lib : FLib [] Δ`, and they run under the library's meaning
`lib.sem ω .nil`, so a call reads its callee's meaning from the library and never carries the
callee's body.

The closed program `p.closed` replaces each call by name with a call that carries its callee's
body. A `Closure Δ` holds one closed body per member of `Δ`, and `FLib.closure` builds it from the
library, each body closed under the closures of the bodies before it. The closed program runs as
the library program does, by `LibProgram.closed_run`, and it is `Safe` when the library program
is, by `LibProgram.closed_safe`, so the compiler of closed programs compiles a library program
through `p.closed`.

## Theorem map

`Exp.close_denote` and `Exp.close_safe` relate a closed term to the term under the meaning of the
closed bodies, and `FLib.closure_sem` and `FLib.closure_safe` say that the closed bodies mean what
the library means and meet their obligations. The headline theorems `LibProgram.closed_run`,
`LibProgram.closed_events` and `LibProgram.closed_safe` follow from these four.
-/

namespace Millipede

/-! ## Closures -/

/-- Data: one closed body, with its symbol, for each member of a signature list. -/
inductive Closure : List FSig → Type 1 where
  | nil : Closure []
  | cons {s : FSig} {Δ : List FSig} (name : String) (body : Exp [] s.ps s.r) :
      Closure Δ → Closure (s :: Δ)

namespace Closure

/-- The symbol of the member `m`. -/
def name : {s : FSig} → {Δ : List FSig} → Closure Δ → FMem s Δ → String
  | _, _, .cons n _ _, .here => n
  | _, _, .cons _ _ K, .there m => K.name m

/-- The closed body of the member `m`. -/
def body : {s : FSig} → {Δ : List FSig} → Closure Δ → FMem s Δ → Exp [] s.ps s.r
  | _, _, .cons _ b _, .here => b
  | _, _, .cons _ _ K, .there m => K.body m

/-- The closure read back along a renaming. -/
def pull {Δ' : List FSig} (K : Closure Δ') : {Δ : List FSig} → FRen Δ Δ' → Closure Δ
  | _, .nil => .nil
  | _, .cons m ρ => .cons (K.name m) (K.body m) (K.pull ρ)

@[simp] theorem pull_name {Δ Δ' : List FSig} (K : Closure Δ') (ρ : FRen Δ Δ') {s : FSig}
    (m : FMem s Δ) : (K.pull ρ).name m = K.name (ρ.get m) := by
  induction ρ with
  | nil => cases m
  | cons m' ρ ih => cases m <;> simp only [pull, name, FRen.get, ih]

@[simp] theorem pull_body {Δ Δ' : List FSig} (K : Closure Δ') (ρ : FRen Δ Δ') {s : FSig}
    (m : FMem s Δ) : (K.pull ρ).body m = K.body (ρ.get m) := by
  induction ρ with
  | nil => cases m
  | cons m' ρ ih => cases m <;> simp only [pull, body, FRen.get, ih]

/-- The meaning of each closed body. -/
def sem (ω : Oracle) : {Δ : List FSig} → Closure Δ → FEnv Δ
  | _, .nil => .nil
  | _, .cons _ b K => .cons (fun env w => b.denote ω .nil env w) (K.sem ω)

@[simp] theorem sem_get (ω : Oracle) {Δ : List FSig} (K : Closure Δ) {s : FSig} (m : FMem s Δ) :
    (K.sem ω).get m = fun env w => (K.body m).denote ω .nil env w := by
  induction K with
  | nil => cases m
  | cons n b K ih => cases m <;> simp only [sem, body, FEnv.get, ih]

theorem sem_pull (ω : Oracle) {Δ Δ' : List FSig} (K : Closure Δ') (ρ : FRen Δ Δ') :
    (K.pull ρ).sem ω = (K.sem ω).pull ρ := by
  induction ρ with
  | nil => rfl
  | cons m ρ ih => simp only [pull, sem, FEnv.pull, ih, sem_get]

/-- Evidence: every closed body meets its obligations when called with its precondition. -/
def Safe (ω : Oracle) {Δ : List FSig} (K : Closure Δ) : Prop :=
  ∀ ⦃s : FSig⦄ (m : FMem s Δ) (env : Env s.ps) (w : World), s.req env → (K.body m).safe ω .nil env w

theorem Safe.pull {ω : Oracle} {Δ Δ' : List FSig} {K : Closure Δ'} (hK : K.Safe ω)
    (ρ : FRen Δ Δ') : (K.pull ρ).Safe ω := by
  intro s m env w h
  rw [pull_body]
  exact hK (ρ.get m) env w h

end Closure

/-! ## Closing a term -/

/-- Replaces every call by name with a call that carries the callee's closed body from `K`. -/
def Exp.close {Δ : List FSig} (K : Closure Δ) : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Exp [] Γ t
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
  | _, _, .callRefB n req b args k => .callRefB n req (b.close K) args (k.close K)
  | _, _, .callRef (req := req) m args k => .callRefB (K.name m) req (K.body m) args (k.close K)
  | _, _, .guard g => .guard g
  | _, _, .loop n cs init c b k => .loop n cs init (c.close K) (b.close K) (k.close K)

section
variable {Δ : List FSig} (ω : Oracle) (K : Closure Δ)

/-- A closed term denotes what the term denotes under the meaning of the closed bodies. -/
theorem Exp.close_denote {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (env : Env Γ) (w : World), (e.close K).denote ω .nil env w = e.denote ω (K.sem ω) env w := by
  induction e <;> intro env w <;> simp only [Exp.close, Exp.denote, Closure.sem_get, *]

/-- A term that meets its obligations under the meaning of closed bodies that meet theirs closes
to a term that meets its obligations. -/
theorem Exp.close_safe (hK : K.Safe ω) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (env : Env Γ) (w : World), e.safe ω (K.sem ω) env w → (e.close K).safe ω .nil env w := by
  induction e <;> intro env w h
  case call m args => exact hK m _ w h
  case callRef m args k ih =>
    simp only [Exp.close, Exp.safe, Closure.sem_get] at h ⊢
    exact ⟨h.1, h.2.1, fun env' w' hr => hK m env' w' hr, ih _ _ h.2.2⟩
  all_goals simp only [Exp.close, Exp.safe, Exp.close_denote] at h ⊢
  case loop ihc ihb ihk =>
    exact ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ h => ihc _ _ h) (fun _ _ _ h => ihb _ _ h) _ _ _ _
      h.1, ihk _ _ h.2⟩
  all_goals grind
end

/-! ## The closure of a library -/

/-- The closed body of every function of a library without imports, each closed under the
closures of the bodies before it. -/
def FLib.closure : {Δ : List FSig} → FLib [] Δ → Closure Δ
  | _, .nil => .nil
  | _, .cons L n _ ρ b => .cons n (b.close (L.closure.pull ρ)) L.closure

/-- The closed bodies of a library mean what the library means. -/
theorem FLib.closure_sem (ω : Oracle) {Δ : List FSig} (L : FLib [] Δ) :
    L.closure.sem ω = L.sem ω .nil := by
  induction L with
  | nil => rfl
  | cons L n s ρ b ih =>
    simp only [FLib.closure, Closure.sem, FLib.sem, Exp.close_denote, Closure.sem_pull, ih]

/-- The closed bodies of a library whose bodies meet their obligations meet theirs. -/
theorem FLib.closure_safe (ω : Oracle) {Δ : List FSig} (L : FLib [] Δ) (hL : L.Safe ω .nil) :
    L.closure.Safe ω := by
  induction L with
  | nil => intro s m; cases m
  | cons L n s ρ b ih =>
    have hK := ih hL.1
    intro s' m env w h
    cases m with
    | here =>
      refine Exp.close_safe ω _ (hK.pull ρ) b env w ?_
      rw [Closure.sem_pull, FLib.closure_sem]
      exact hL.2 env w h
    | there m => exact hK m env w h

/-! ## Library programs -/

/-- Data: a reactor program whose `init` and `step` call the functions of `lib` by name. -/
structure LibProgram where
  /-- the signatures of the library's functions -/
  Δ : List FSig
  /-- the library, without imports -/
  lib : FLib [] Δ
  /-- the type of the root -/
  State : Ty
  /-- builds the root -/
  init : Exp Δ [] State
  /-- one reactor step with `&mut root` -/
  step : Exp Δ [State] State

namespace LibProgram

/-- The program whose calls carry their callees' closed bodies. -/
def closed (p : LibProgram) : Program where
  State := p.State
  init := p.init.close p.lib.closure
  step := p.step.close p.lib.closure

/-- The root and the world after `init` and `n` steps, under oracle `ω`, with every call read from
the meaning of the library. -/
def run (p : LibProgram) (ω : Oracle) : Nat → p.State.carrier × World
  | 0 => p.init.denote ω (p.lib.sem ω .nil) .nil World.init
  | n + 1 =>
    let s := p.run ω n
    p.step.denote ω (p.lib.sem ω .nil) (.cons s.1 .nil) s.2

/-- The event trace after `init` and `n` steps. -/
def events (p : LibProgram) (ω : Oracle) (n : Nat) : List Event := (p.run ω n).2.events

/-- Evidence: the library's bodies meet their obligations under their preconditions, and `init` and
every step meet theirs, for every oracle. -/
def Safe (p : LibProgram) : Prop :=
  ∀ ω : Oracle, p.lib.Safe ω .nil ∧ p.init.safe ω (p.lib.sem ω .nil) .nil World.init ∧
    ∀ n, p.step.safe ω (p.lib.sem ω .nil) (.cons (p.run ω n).1 .nil) (p.run ω n).2

/-- The closed program runs as the library program does. -/
theorem closed_run (p : LibProgram) (ω : Oracle) (n : Nat) : p.closed.run ω n = p.run ω n := by
  induction n with
  | zero => simp only [Program.run, closed, run, Exp.close_denote, FLib.closure_sem]
  | succ n ih => simp only [Program.run, closed, run, Exp.close_denote, FLib.closure_sem, ← ih]

/-- The closed program has the library program's event trace. -/
theorem closed_events (p : LibProgram) (ω : Oracle) : p.closed.events ω = p.events ω := by
  funext n; simp only [Program.events, events, closed_run]

/-- The closed program of a safe library program is safe. -/
theorem closed_safe {p : LibProgram} (h : p.Safe) : p.closed.Safe := by
  intro ω
  obtain ⟨hL, hi, hs⟩ := h ω
  have hK := FLib.closure_safe ω p.lib hL
  refine ⟨Exp.close_safe ω _ hK p.init _ _ ?_, fun n => ?_⟩
  · rw [FLib.closure_sem]; exact hi
  · rw [closed_run]
    exact Exp.close_safe ω _ hK p.step _ _ (by rw [FLib.closure_sem]; exact hs n)

end LibProgram

end Millipede
