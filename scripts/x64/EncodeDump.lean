import Millipede.Tests.X64Samples

/-! Print, for `scripts/test-x64-encode.sh`, one line per sample instruction: its address, its
bytes in hexadecimal, and the lines `objdump` prints for it, separated by `|`. The samples are
laid out from address `0x100000000`, so no jump target is negative. -/

open Millipede.X64

def main : IO Unit := do
  let mut addr : Nat := 0x100000000
  for instr in Tests.samples do
    match encode instr with
    | some bytes =>
      let hexBytes := " ".intercalate (bytes.map fun byte =>
        String.ofList (Nat.toDigits 16 (256 + byte.toNat) |>.drop 1))
      IO.println (s!"{addr}\t{hexBytes}\t" ++ "|".intercalate (instr.intel addr))
      addr := addr + bytes.length
    | none => IO.println s!"{addr}\tNONE\t{repr instr}"

