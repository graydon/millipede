module

public import Millipede.Link.X64Abi

@[expose] public section

/-!
# The contract of an entry stub

C calls a function of a module through its entry stub `X64.cStub`, because the function takes its
region base as a hidden argument word after its word parameters. The stub puts the address `D` of
the data region in that argument's register and jumps to the function. Its contract is the
function's with one argument word fewer: the region base is `D`, so the stub owns the bytes of the
function's memory need from `D` as data it may write, and its meaning and bound are the function's
at the arguments followed by `D`, plus the stub's two instructions.
-/

namespace Millipede.Comp.X64

/-- The signature of the stub of a function with signature `sg`, whose region base is the last of
its argument words, when the data region is at `D`. -/
def Sig.stub (sg : Sig) (D : UInt64) : Sig :=
  { args := sg.args - 1, rets := sg.rets, stack := sg.stack, memNeed := 0,
    data := fun vs => (D, sg.memNeed) :: sg.data (vs ++ [D]),
    cost := fun ω _ vs h w => sg.cost ω D (vs ++ [D]) h w + 2 }

/-- The meaning of the stub of a function with meaning `F` when the data region is at `D`. -/
def stubMeaning (F : Meaning) (D : UInt64) : Meaning :=
  fun ω _ vs h w => F ω D (vs ++ [D]) h w

/-- The register in which the module compile's stub of a function with `q` word parameters puts
the region base is the register of argument word `q`. -/
theorem stub_reg {q : Nat} (hq : q < 6) :
    Millipede.X64.creg (Compile.x64Args.getD q 0) = argReg q := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- The stub of a function that meets the contract with signature `sg` and meaning `F`, whose
region base is its last argument word, meets the contract with `sg.stub D` and `stubMeaning F D`
when it is loaded at `m`, the function at `b` and the data region at `D`. -/
def StubSpec.Statement : Prop :=
  ∀ (Ctx : Memory → Prop) (sg : Sig) (F : Meaning) (name body : String)
    (σ : String → Option UInt64) (m b D : UInt64),
    0 < sg.args → sg.args ≤ 6 → sg.base = .arg (sg.args - 1) →
    σ name = some m → σ body = some b → σ Sel.memSym = some D →
    (∀ mem, Ctx mem →
      ({ funs := [Millipede.X64.cStub name body (argReg (sg.args - 1))], data := [], main := 0,
         bss := [] } : Asm.Prog Millipede.X64.arch).Loaded σ mem) →
    Spec Ctx sg b F → Spec Ctx (sg.stub D) m (stubMeaning F D)

end Millipede.Comp.X64
