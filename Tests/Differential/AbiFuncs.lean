module

public import Tests.Differential.Funcs
public import Millipede.Top.BuildOne
public import Tests.Differential.Harness
meta import Tests.Differential.Funcs
meta import Millipede.Top.BuildOne
meta import Tests.Differential.Harness

@[expose] public section

/-!
# Differential tests of calls that pass six words

A call passes each word parameter, and the address of the caller's result when the result is not
one word, in a C argument register, and x64 has six of them. `abi6` takes six word parameters, and
`abi5` calls `abi5Res`, which takes five word parameters and returns a three-word struct through a
result pointer. Both run through the whole pipeline under qemu and are compared with references in
plain Lean over `Nat`, whose weights show that each parameter arrives in its place. Each callee
repeats its update a dozen times or more, so that the Core passes keep the call instead of inlining
it. A call that
passes seven words is refused with a message that names the limit, which the checks below show for
`abi7` with seven word parameters and for `abi6Res` with six and a result pointer.
-/

namespace Millipede.Tests.Differential

open Millipede

set_option mp.autoSafe false

/-- A three-word result, which a callee returns through a result pointer, since a call returns at
most two words in registers. -/
structure AbiRes where
  lo : UInt64
  mid : UInt64
  hi : UInt64
deriving Data

mp def abi6 (a b c d e f : UInt64) : UInt64 := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
  acc

mp def abi5Res (a b c d e : UInt64) : AbiRes := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
  { lo := acc, mid := d *% 7, hi := e *% 11 }

mp def abi5 (a b c d e : UInt64) : UInt64 :=
  let p := abi5Res a b c d e
  p.lo +% (p.mid +% p.hi) *% 17

mp def abi7 (a b c d e f g : UInt64) : UInt64 := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13 +% g *% 17
  acc

mp def abi6Res (a b c d e f : UInt64) : AbiRes := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5
  { lo := acc, mid := d *% 7 +% e *% 11, hi := f *% 13 }

mp def abi6P (a b c d e f : UInt64) : UInt64 :=
  let p := abi6Res a b c d e f
  p.lo +% (p.mid +% p.hi) *% 17

/-- The factor of a loop of `n` updates `acc := acc * 1000 + s` from 0, whose result is `s` times it. -/
def geo (n : Nat) : Nat := ((List.range n).map (1000 ^ ·)).sum

/-- The reference of a weighted sum, modulo 2^64. -/
def refWeighted (ws : List Nat) (xs : List UInt64) : UInt64 :=
  UInt64.ofNat ((xs.zip ws).foldl (fun acc (x, w) => acc + x.toNat * w) 0)

def refAbi6 (xs : List UInt64) : UInt64 := refWeighted ([1, 3, 5, 7, 11, 13].map (· * geo 24)) xs
def refAbi5 (xs : List UInt64) : UInt64 := refWeighted ([1, 3, 5].map (· * geo 40) ++ [7 * 17, 11 * 17]) xs

/-- The functions whose calls pass six words. -/
def abiFuncs : List TestFn :=
  [{ name := "abi6", arity := 6, exp := abi6.exp, ref := refAbi6,
     fn := fun a => (abi6 a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!).run },
   { name := "abi5", arity := 5, exp := abi5.exp, ref := refAbi5,
     fn := fun a => (abi5 a[0]! a[1]! a[2]! a[3]! a[4]! ).run }]

/-- The functions whose calls pass seven words, which the pipeline refuses. -/
def refusedAbiFuncs : List TestFn :=
  [{ name := "abi7", arity := 7, exp := abi7.exp, ref := refWeighted ([1, 3, 5, 7, 11, 13, 17].map (· * geo 24)),
     fn := fun a => (abi7 a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]!).run },
   { name := "abi6P", arity := 6, exp := abi6P.exp, ref := refWeighted ([1, 3, 5].map (· * geo 40) ++ [7 * 17, 11 * 17, 13 * 17]),
     fn := fun a => (abi6P a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!).run }]

/-- The x64 compile of the harness of `f`. -/
def abiCompile (f : TestFn) : Except String ByteArray :=
  Mod.buildOne {} (harnessProgram (wordHarness f.name f.arity f.exp)) x64Linux

/-- The refusal of a call that passes more than six words. -/
def sevenWords : String := "a call that passes more than six words: its parameters and a result pointer"

-- the `mp def`s agree with their references
#guard (abiFuncs ++ refusedAbiFuncs).all fun f =>
  let xs := (List.range f.arity).map fun i => UInt64.ofNat (1000003 * i + 7) * 0x9E3779B97F4A7C15
  f.fn xs == f.ref xs
-- the Core passes inline none of the callees, so each call passes its words
#guard (abiFuncs.zip ["abi6", "abi5Res"]).all fun (f, callee) =>
  match Compile.lowerAt (Opt.Config.all.optimize x64Linux.costModel x64Linux.frameModel
      (harnessProgram (wordHarness f.name f.arity f.exp))) with
  | .ok l => l.tab.funs.any fun g => g.name == callee || g.name.endsWith ("." ++ callee)
  | .error _ => false
-- six words compile, seven are refused with the message that names the limit
#guard abiFuncs.all fun f => (abiCompile f).toBool
#guard refusedAbiFuncs.all fun f => match abiCompile f with
  | .error e => (e.splitOn sevenWords).length == 2
  | .ok _ => false

end Millipede.Tests.Differential
