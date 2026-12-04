import Millipede.Lib.ByteBuf
import Millipede.Meta.Report
import Millipede.Meta.EmitMods
import Millipede.Meta.Emit

/-! Audit program 1: `tr a-z A-Z` over stdin -> stdout, with a partial-write retry loop. -/

namespace Audit.Upper
open Millipede Millipede.Lib Std.WP
set_option experimental.vcgen true

mp extern "read" uRead (fd : UInt64) (buf : &mut [U8]) : UInt64
mp extern "write" uWrite (fd : UInt64) (buf : &[U8]) : UInt64
mp extern noreturn "exit" uExit (code : UInt64) : UInt64

structure St where
  buf : Arr UInt8 64
  len : UInt64
deriving Data

def StInv (s : St) : Prop := s.len.toNat ≤ 64

/-- Uppercase the first `n` bytes of a slice in place. -/
mp def upcase (s : &mut [UInt8; 64]) : Unit := do
  for i in 0...<s.len do
    let c := s[i]
    if c >= 97 && c <= 122 then
      s[i] := c - 32

mp def uInit ensures StInv result : St := { buf := Vector.replicate 64 0, len := 0 }

/-- Write `buf[0...<n]` fully, retrying on partial writes; 1 on error. -/
mp def writeAll (s : &St) (n : UInt64) requires n.toNat ≤ 64 : UInt64 := do
  let mut off : UInt64 := 0
  let mut bad : UInt64 := 0
  for k in 0...<64 do
    if off >= n then break
    let w := uWrite 1 (&s.buf[off.toUsize...<n.toUsize])
    if w == 0 || w > n - off then
      bad := 1
      break
    off := off + w
  bad

mp def uStep (s : &mut St) requires StInv s ensures StInv s' : Unit := do
  let r := uRead 0 (&mut s.buf[0...<64])
  if r == 0 then
    let _x := uExit 0
    ()
  else if r <= 64 then
    s.len := r
    let n := s.len
    let _ := upcase (&mut s.buf[0...<n.toUsize])
    let bad := writeAll (&s) n
    if bad != 0 then
      let _x := uExit 2
      ()
  else
    let _x := uExit 1
    ()

mp prove uStep.spec := by
  intro ω s; vcgen [uStep, upcase, writeAll] invariants
  · fun _ _ _ _ => True
  all_goals (try have := range_split ‹List.range _ = _ ++ _ :: _›); grind [StInv]

mp program upper (root : St) init uInit step uStep invariant StInv





#mp_emit upper ".lake/bench/upper.mpu"

-- the program as one build unit, which `mpc --build` compiles for x64 Linux
set_option mp.emit.oneModule true in
#mp_emit_mods upper ".lake/bench/upper-units"
end Audit.Upper
