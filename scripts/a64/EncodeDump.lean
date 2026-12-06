import Millipede.Tests.A64Samples

/-! Print, for `scripts/test-a64.sh`, one line per sample instruction: its word in hexadecimal as
the encoder gives it, or `NONE`, and the text the GNU assembler reads for it, separated by a tab. -/

open Millipede.A64 Millipede.Tests.A64Samples

def main : IO Unit := do
  for instr in samples do
    match encode instr with
    | some word =>
      let hex := String.ofList (Nat.toDigits 16 (2 ^ 32 + word.toNat) |>.drop 1)
      IO.println s!"{hex}\t{gnu instr}"
    | none => IO.println s!"NONE\t{gnu instr}"
