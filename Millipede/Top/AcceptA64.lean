module

public import Millipede.Top.Accept
public import Millipede.Top.SoundA64Uses
import all Init.Data.Repr
import all Init.Data.Array.Basic
import all Init.Data.Range.Basic
import all Millipede.Top.Examples

@[expose] public section

/-!
# Acceptance on arm64 checked by the kernel

The kernel evaluates `compile` for arm64 Linux on `exit42` and `hello`, so the bytes exist, and
with `compile_sound_arm64` they load and the machine does what the specification says.
-/

namespace Millipede.Examples

set_option maxRecDepth 100000 in
theorem exit42_compiles_arm64 : (compile exit42 arm64Linux).toBool = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hello_compiles_arm64 : (compile hello arm64Linux).toBool = true := by
  decide +kernel

/-- `hello_runs` on arm64 Linux. -/
theorem hello_runs_arm64 :
    ∃ b s₀, compile hello arm64Linux = .ok b ∧ arm64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run arm64Linux s₀ oracle
        m.NeverStuck ∧ (∀ n, m.trace n <+: Hello.spec oracle) ∧ ∃ n, m.trace n = Hello.spec oracle := by
  obtain ⟨b, hb⟩ := Except.exists_of_toBool hello_compiles_arm64
  obtain ⟨s₀, hl, h⟩ := hello_behaviour sound_compile_arm64 b hb
  exact ⟨b, s₀, hb, hl, h⟩

end Millipede.Examples
