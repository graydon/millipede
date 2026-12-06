import Millipede.Tests.RV64Samples

/-! Print, for `scripts/test-rv64.sh`, one line per sample instruction: its word in hexadecimal as
the encoder gives it, or `NONE`, and the text an assembler reads for it, separated by a tab. -/

open Millipede.RV64 Millipede.Tests.RV64Samples

def main : IO Unit := do
  for instr in samples do
    match encode instr with
    | some word =>
      let hex := String.ofList (Nat.toDigits 16 (2 ^ 32 + word.toNat) |>.drop 1)
      IO.println s!"{hex}\t{asmText instr}"
    | none => IO.println s!"NONE\t{asmText instr}"
