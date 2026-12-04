import Millipede.Meta.Report
import Millipede.Meta.EmitMods
import Millipede.Meta.Emit

/-! Audit program 3: a framed-protocol parser. Frames on stdin are `len:u8, payload[len], sum:u8`
where `sum` is the byte sum of the payload mod 256. A good frame's payload is written to stdout;
a bad checksum writes `!`. Exit 0 at end of input, 3 if input ends inside a frame. -/

namespace Audit.Frame
open Millipede Std.WP
set_option experimental.vcgen true

mp extern "read" fRead (fd : UInt64) (buf : &mut [U8]) : UInt64
mp extern "write" fWrite (fd : UInt64) (buf : &[U8]) : UInt64
mp extern "write" fWriteS (fd : UInt64) (buf : Bytes) : UInt64
mp extern noreturn "exit" fExit (code : UInt64) : UInt64

inductive Ph where
  | hdr
  | body
  | sum
deriving Data

structure P where
  ph : Ph
  len : UInt64
  pos : UInt64
  acc : UInt8
  pay : Arr UInt8 256
  inb : Arr UInt8 64
deriving Data

def PInv (p : P) : Prop := p.pos.toNat ≤ p.len.toNat ∧ p.len.toNat ≤ 255

mp def pInit ensures PInv result : P :=
  { ph := Ph.hdr, len := 0, pos := 0, acc := 0, pay := Vector.replicate 256 0,
    inb := Vector.replicate 64 0 }

/-- Feed one byte to the state machine. -/
mp def feed (p : &mut P) (c : UInt8) requires PInv p ensures PInv p' : Unit := do
  match p.ph with
  | .hdr =>
    p.len := c.toUInt64
    p.pos := 0
    p.acc := 0
    if c == 0 then p.ph := Ph.sum else p.ph := Ph.body
  | .body =>
    if p.pos < p.len then
      p.pay[p.pos.toUsize] := c
      p.acc := p.acc +% c
      p.pos := p.pos + 1
    if p.pos >= p.len then p.ph := Ph.sum
  | .sum =>
    p.ph := Ph.hdr
    if c == p.acc then
      let n := p.len
      let _w := fWrite 1 (&p.pay[0...<n.toUsize])
      ()
    else
      let _w := fWriteS 1 "!"
      ()

mp def pStep (p : &mut P) requires PInv p ensures PInv p' : Unit := do
  let r := fRead 0 (&mut p.inb[0...<64])
  if r == 0 || r > 64 then
    match p.ph with
    | .hdr =>
      let _x := fExit 0
      ()
    | .body =>
      let _x := fExit 3
      ()
    | .sum =>
      let _x := fExit 3
      ()
  else
    for i in 0...<min r 64 do
      let c := p.inb[i]
      feed (&mut p) c


mp program frame (root : P) init pInit step pStep invariant PInv





#mp_emit frame ".lake/bench/frame.mpu"

-- the program as one build unit, which `mpc --build` compiles for x64 Linux
set_option mp.emit.oneModule true in
#mp_emit_mods frame ".lake/bench/frame-units"
end Audit.Frame
