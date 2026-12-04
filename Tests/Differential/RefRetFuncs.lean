module

public import Tests.Differential.Funcs
public import Millipede.Top.BuildOne
public import Tests.Differential.Harness
meta import Tests.Differential.Funcs
meta import Millipede.Top.BuildOne
meta import Tests.Differential.Harness

@[expose] public section

/-!
# Differential tests of reference calls that return words

A call with reference parameters returns a result of one or two words that fits in frame slots in
registers, as C does, so it needs no result pointer and leaves every argument register to its
parameters. `rrW` calls `refW`, which takes a `&mut` and a `&` word and returns one word, `rrW2`
calls `refW2`, which returns a two-word struct, and `rr6` calls `ref6`, which takes six `&`
parameters and returns a word in a call of six argument words. Each callee repeats its update a
dozen times, so that the Core passes keep the call instead of inlining it, and each harness reads
the `&mut` lender after the call. The functions run through the whole pipeline under qemu and are
compared with references in plain Lean over `Nat`. The mutant `ref-ret-slot` of `Mutants.lean`
makes the caller read the result from the wrong scratch slot, and all three must fail under it.
-/

namespace Millipede.Tests.Differential

open Millipede

set_option mp.autoSafe false

/-- A two-word result, which a reference call returns in two registers. -/
structure RefPair where
  lo : UInt64
  hi : UInt64
deriving Data

mp def refW (x : &mut UInt64) (y : &UInt64) : UInt64 := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
  x := x +% 7
  acc

mp def refW2 (x : &mut UInt64) (y : &UInt64) : RefPair := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
    acc := acc *% 1000 +% x +% y *% 3
  x := x +% 7
  { lo := acc, hi := y *% 5 }

mp def ref6 (a b c d e f : &UInt64) : UInt64 := do
  let mut acc : UInt64 := 0
  for _i in (0 : UInt64)...<2 do
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
    acc := acc *% 1000 +% a +% b *% 3 +% c *% 5 +% d *% 7 +% e *% 11 +% f *% 13
  acc

mp def rrW (a b : UInt64) : UInt64 := do
  let mut x := a
  let y := b
  let r := refW (&mut x) (&y)
  r +% x *% 17

mp def rrW2 (a b : UInt64) : UInt64 := do
  let mut x := a
  let y := b
  let p := refW2 (&mut x) (&y)
  p.lo +% p.hi *% 19 +% x *% 17

mp def rr6 (a b c d e f : UInt64) : UInt64 := do
  let a' := a
  let b' := b
  let c' := c
  let d' := d
  let e' := e
  let f' := f
  ref6 (&a') (&b') (&c') (&d') (&e') (&f')

/-- The factor of a loop of `n` updates `acc := acc * 1000 + s` from 0, whose result is `s` times it. -/
def geoR (n : Nat) : Nat := ((List.range n).map (1000 ^ ·)).sum

def refRrW (xs : List UInt64) : UInt64 :=
  let a := xs[0]!.toNat
  let b := xs[1]!.toNat
  UInt64.ofNat ((a + 3 * b) * geoR 12 + (a + 7) * 17)

def refRrW2 (xs : List UInt64) : UInt64 :=
  let a := xs[0]!.toNat
  let b := xs[1]!.toNat
  UInt64.ofNat ((a + 3 * b) * geoR 12 + (b * 5 % 2 ^ 64) * 19 + (a + 7) * 17)

def refRr6 (xs : List UInt64) : UInt64 :=
  UInt64.ofNat ((xs.zip [1, 3, 5, 7, 11, 13]).foldl (fun acc (x, w) => acc + x.toNat * w * geoR 12) 0)

/-- The harnesses whose reference calls return words. -/
def refRetFuncs : List TestFn :=
  [{ name := "rrW", arity := 2, exp := rrW.exp, ref := refRrW,
     fn := fun a => (rrW a[0]! a[1]!).run },
   { name := "rrW2", arity := 2, exp := rrW2.exp, ref := refRrW2,
     fn := fun a => (rrW2 a[0]! a[1]!).run },
   { name := "rr6", arity := 6, exp := rr6.exp, ref := refRr6,
     fn := fun a => (rr6 a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!).run }]

-- the `mp def`s agree with their references
#guard refRetFuncs.all fun f =>
  let xs := (List.range f.arity).map fun i => UInt64.ofNat (1000003 * i + 7) * 0x9E3779B97F4A7C15
  f.fn xs == f.ref xs
-- the Core passes inline none of the callees, so each harness makes its reference call
#guard (refRetFuncs.zip ["refW", "refW2", "ref6"]).all fun (f, callee) =>
  match Compile.lowerAt (Opt.Config.all.optimize x64Linux.costModel x64Linux.frameModel
      (harnessProgram (wordHarness f.name f.arity f.exp))) with
  | .ok l => l.tab.funs.any fun g => g.name == callee || g.name.endsWith ("." ++ callee)
  | .error _ => false
-- all three compile, `rr6` with its six argument words and no result pointer
#guard refRetFuncs.all fun f =>
  (Mod.buildOne {} (harnessProgram (wordHarness f.name f.arity f.exp)) x64Linux).toBool

end Millipede.Tests.Differential
