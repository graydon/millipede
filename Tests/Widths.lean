module

public import Millipede.Meta.EmitMods
public import Millipede.Meta.Report
meta import Millipede.Meta.EmitMods
meta import Millipede.Meta.Report

@[expose] public section

/-!
# Tests for the widths of a size

The largest size `Word.max` is `2^32 - 1` or `2^64 - 1`, and a program is proved safe for the
targets of each width whose value its proof can use. This suite declares a program whose `step`
needs 64-bit sizes and a program that needs neither. The first gets only `p.safe64`, the message
at `mp program` names its chain of `requires`, its unit records the width 64 and survives the unit
file, and the backend refuses it for a target with 32-bit sizes. The second gets `p.safe` and
compiles for both. `#mp_report` lists the functions that need 64-bit sizes. With the seeded bug
`width-both`, the entry of the first program records both widths, and the kernel refuses it.
-/

namespace Millipede.Tests.Widths

open Millipede

structure WR where
  n : usize
  out : UInt64
deriving Data, Inhabited

mp def wInit : WR := { n := 0, out := 0 }

/-- A product that reaches `2^32`, which fits only in a 64-bit size. -/
mp def big (x : usize) requires x < 65537 ∧ Word.max = 2 ^ 64 - 1 : usize := x * 65536

/-- A step that calls `big`, so it needs 64-bit sizes too. -/
mp def wideStep (r : &mut WR) requires Word.max = 2 ^ 64 - 1 : Unit := do
  r.n := big (r.n % 65537)
  ()

/-- A step whose sizes fit 32 bits. -/
mp def narrowStep (r : &mut WR) : Unit := do
  r.n := r.n % 65536
  ()

/-- info: `wideProg` is proved safe only for 64-bit sizes, as `Millipede.Tests.Widths.wideProg.safe64`, and is compiled only for such targets: `Millipede.Tests.Widths.wideStep` requires `Word.max = 2^64 - 1`, through `Millipede.Tests.Widths.wideStep` → `Millipede.Tests.Widths.big` -/
#guard_msgs in
mp program wideProg (root : WR) init wInit step wideStep

mp program narrowProg (root : WR) init wInit step narrowStep

example : Word.max = 2 ^ 64 - 1 → wideProg.Safe := wideProg.safe64
example : narrowProg.Safe := narrowProg.safe

/-- A step that requires 32-bit sizes. -/
mp def thinStep (r : &mut WR) requires Word.max = 2 ^ 32 - 1 : Unit := do
  r.n := r.n % 65536
  ()

/-- info: `thinProg` is proved safe only for 32-bit sizes, as `Millipede.Tests.Widths.thinProg.safe32`, and is compiled only for such targets: `Millipede.Tests.Widths.thinStep` requires `Word.max = 2^32 - 1` -/
#guard_msgs in
mp program thinProg (root : WR) init wInit step thinStep

/-! ## Build units

x64 Linux has 64-bit sizes, so `#mp_emit_mods` writes the units of a program proved safe for
64-bit sizes and refuses one proved safe only for 32-bit sizes. -/

#guard_msgs (drop info) in
#mp_emit_mods wideProg ".lake/test-widths-wide"

/-- error: refused: `Millipede.Tests.Widths.thinProg` is proved safe only for 32-bit sizes, as `Millipede.Tests.Widths.thinProg.safe32`, and x64-linux has 64-bit sizes -/
#guard_msgs in
#mp_emit_mods thinProg ".lake/test-widths-thin"

/-! ## The entry, the unit and its file -/

/-- A target with 32-bit sizes, for the refusal; it shares x64's backend name, so the refusal
comes from its width alone. -/
def narrowTest : Target := { x64Linux with wordBits := 32 }

def wideEntry : Entry := mp_entry% "wide" "a step that needs 64-bit sizes" wideProg
def narrowEntry : Entry := mp_entry% "narrow" "a step whose sizes fit 32 bits" narrowProg

#guard wideEntry.widths == [64]
#guard narrowEntry.widths == [32, 64]
#guard narrowEntry.narrow == ""

/-- The unit of the wide program for x64, without Core passes. -/
def wideUnit : CompUnit := (wideEntry.unitOf { opt := Opt.Config.none } [x64Linux]).force

-- the widths and the chain survive the unit file
#guard UnitFile.read (UnitFile.write wideUnit) == .ok wideUnit
#guard wideUnit.widths == [64]

-- compiled for a 64-bit target, refused for a 32-bit one with the chain of `requires`
#guard (wideUnit.compile id { opt := Opt.Config.none } x64Linux).toBool

/-- info: "compile: the unit wide is proved safe only for 64-bit sizes, and the target x64-linux has 32-bit sizes: `Millipede.Tests.Widths.wideStep` requires `Word.max = 2^64 - 1`, through `Millipede.Tests.Widths.wideStep` → `Millipede.Tests.Widths.big`" -/
#guard_msgs in
#eval match wideUnit.compile id { opt := Opt.Config.none } narrowTest with
  | .error e => e
  | .ok _ => "accepted"

-- the refusal depends on the recorded widths: a unit that claims both is compiled
#guard ({ wideUnit with widths := [32, 64] }.compile id { opt := Opt.Config.none } narrowTest).toBool

-- the portable program compiles for both widths
#guard ((narrowEntry.unitOf { opt := Opt.Config.none } [narrowTest]).force.compile id
  { opt := Opt.Config.none } narrowTest).toBool

/-! ## The report -/

/-- safe for sizes of bits: 64 only (`safe64`); `Millipede.Tests.Widths.wideStep` requires `Word.max = 2^64 - 1`, through `Millipede.Tests.Widths.wideStep` → `Millipede.Tests.Widths.big` -/
#guard_msgs (substring := true) in
#mp_report wideProg

/-- 64-bit only (requires `Word.max = 2^64 - 1`): Millipede.Tests.Widths.big, Millipede.Tests.Widths.wideStep -/
#guard_msgs (substring := true) in
#mp_report wideProg

/-- safe for sizes of bits: 32 and 64 (`safe`) -/
#guard_msgs (substring := true) in
#mp_report narrowProg

/-! ## The seeded bug `width-both`

With the seeded bug, the entry of `wideProg` records the widths 32 and 64 while its proof
`wideProg.safe64` covers 64 alone, and the kernel's check of the entry refuses it. -/

/-- error: refused: `Millipede.Tests.Widths.wideProg.safe64` is not a proof of `Millipede.Tests.Widths.wideProg.Safe` at the widths of the entry -/
#guard_msgs in
set_option mp.selftest.doMutant "width-both" in
def wideBug : Entry := mp_entry% "wide" "" wideProg

end Millipede.Tests.Widths
