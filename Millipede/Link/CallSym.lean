module

public import Millipede.Link.OpenLin
public import Millipede.Link.X64Link

@[expose] public section

/-!
# A call by symbol, as a case of the backend's simulation

A module calls a function of another module through the function's symbol, and the callee meets
the x64 contract. In the module's open semantics the call is one step that runs the callee's
meaning. `CallSym.Statement` states the backend's simulation case for that step: from a machine
state related to the Lin state at the call, the call block and the callee run to a state related
to the open semantics' next state, within the call block's instructions plus the callee's bound,
with the stack pointer within the module's open stack bound throughout.

The callee enters the open semantics as `Export.imp`, which takes the contract's meaning, its
instruction bound as the cost and its stack bytes with the return address as the stack. The
statement asks of each callee, in `ImpOk`, what the caller's relation needs to survive the call.
The callee's symbol is the one the call block names, its results fit the result registers and
number the Lin function's returned words, its owned bytes include the module's data region and
lie below the stack region, and its meaning and its bound read only the data region, and its
meaning writes only there. The import's bound is then the same at the machine's entry of the call
and at the Lin state, so the statement charges it at the Lin state, as the open semantics does.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The region base of a call of signature `sg` with argument words `vs`, by a caller whose region
base is `D`: the argument word the signature names, or `D` when the base is in `r15`, which the
caller keeps. -/
def Sig.baseOfArgs (sg : Sig) (D : UInt64) (vs : List UInt64) : UInt64 :=
  match sg.base with
  | .r15 => D
  | .arg i => vs.getD i 0

/-- The import that an export of another module is in a module's open semantics: its meaning,
its contract's bound on instructions as its cost, and its contract's stack bytes together with the
8 bytes of its return address as its stack, which is how a Lin activation's stack is counted. The
meaning and the bound read the region base where the contract does. -/
def Export.imp (e : Export) : Imp :=
  ⟨fun ω D vs => e.mean ω (e.sig.baseOfArgs D vs) vs,
    fun ω D vs => e.sig.cost ω (e.sig.baseOfArgs D vs) vs, e.sig.stack + 8⟩

/-- Meaning `F` reads and writes only the `M` bytes from `D`: two memories that agree there give
the same result words, the same world and the same bytes there. -/
def Meaning.OnData (F : Meaning) (D : UInt64) (M : Nat) : Prop :=
  ∀ ω b vs (h h' : Flat.Heap) w, (∀ y, Lin.inDataN D M y 1 = true → h y = h' y) →
    (F ω b vs h w).rets = (F ω b vs h' w).rets ∧ (F ω b vs h w).world = (F ω b vs h' w).world ∧
    ∀ y, Lin.inDataN D M y 1 = true → (F ω b vs h w).bytes y = (F ω b vs h' w).bytes y

/-- Cost `c` reads only the `M` bytes from `D`: two memories that agree there give the same
bound. -/
def Cost.OnData (c : Cost) (D : UInt64) (M : Nat) : Prop :=
  ∀ ω b vs (h h' : Flat.Heap) w, (∀ y, Lin.inDataN D M y 1 = true → h y = h' y) →
    c ω b vs h w = c ω b vs h' w

/-- Export `e` can stand for function `g` of the selected module `P`, whose data region is at `D`
and whose stack region starts at `lo`, under the symbol assignment `σ`, in memories that satisfy
`Ctx`. -/
structure ImpOk (P : Lin.Prog) (σ : String → Option UInt64) (Ctx : Memory → Prop) (D : UInt64)
    (lo g : Nat) (e : Export) : Prop where
  holds : Holds σ Ctx e
  /-- the call block of `g` calls `e`'s address -/
  sym : σ (Sel.fnSym g) = σ e.name
  fits : e.sig.Fits
  /-- the callee reads the region base from its last argument word -/
  base : e.sig.base = .arg (e.sig.args - 1)
  rets : ∃ gf, P.funs[g]? = some gf ∧ gf.ret.length = e.sig.rets
  data : ∀ vs y, Lin.inDataN D P.mem y 1 = true → e.sig.Owned D vs y
  below : ∀ vs y, e.sig.Owned D vs y → y.toNat < lo
  onData : e.mean.OnData D P.mem
  costOnData : e.sig.cost.OnData D P.mem

/-- The simulation case of a call by symbol on x64 under the standard convention. For a selected
module `P` whose first functions are the imports `es`, each of which can stand for its function,
there is a bound `cb` on the call block's instructions such that the following holds. From a
machine state related to a Lin state at a call of an import, whose last argument word is the
data region's address and whose open stack, the stack of the import included, is within the
module's open bound, the machine runs within `cb` and the import's bound to a state related to
the open semantics' next Lin state up to dead locations, or both have halted with one world. The
import's bound is the one its signature gives for the call's argument words, memory and world.
Every machine state of the run has its stack pointer within the open bound below the stack top. -/
def CallSym.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (AP : Asm.Prog Millipede.X64.arch)
    (σ : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (es : List Export),
    mb.abi = true → Millipede.X64.KC k c → Stable Ctx →
    let C := Millipede.X64.conv k c mb
    let D := C.base σ
    let I := es.map Export.imp
    (∀ g e, es[g]? = some e → ImpOk P σ Ctx D lo g e) → ∃ cb : Nat,
    ∀ (ω : Oracle) (κ : CostModel) (s s' : Lin.State) (m : MState Regs) (t : Nat) (fn : Lin.Fn)
      (f : Asm.Fn Millipede.X64.arch) (a : UInt64) (j g : Nat) (args : List Flat.Operand) (d : Nat)
      (e : Export),
      C.oracleOk ω → Ctx m.mem → Sel.MatchAt C P AP σ lo N s m fn f a j →
      fn.code[s.pc]? = some (.call g args d) → es[g]? = some e →
      (args.map (Flat.Operand.eval s.frame))[e.sig.args - 1]? = some D →
      odepth C.φ P I s ≤ (needsOpen C.φ I P).getD P.main 0 →
      ostep κ D P I ω s = some s' →
      ∃ n m', (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run ω (m, t) n = some (m', t + n) ∧
        n ≤ cb + e.imp.cost ω D (args.map (Flat.Operand.eval s.frame)) s.mem s.world ∧
        ((∃ s'', (RegAlloc.Live.flex P).R s' s'' ∧
            ∃ fn' f' a' j', Sel.MatchAt C P AP σ lo N s'' m' fn' f' a' j') ∨
          (s'.world.halted = true ∧ m'.world = s'.world)) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux ω (fun x : MState Regs => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
          (needsOpen C.φ I P).getD P.main 0 + C.win) (m, t) n

end Millipede.Comp.X64
