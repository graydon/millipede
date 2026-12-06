module

public import Millipede.Examples.Basic
public import Millipede.Lib
public import Millipede.Compile.Driver
public import Millipede.Object.Emit
public import Millipede.Target.Target

/-!
# The `millipede-examples` command

`millipede-examples OUT CORPUS [--seed]` compiles the module `Millipede.Examples.Basic` and the
arena modules of `Millipede.Lib` for x86-64 Linux with the driver and writes their objects to
`OUT/basic.o`, `OUT/bump.o` and `OUT/pool.o`. For each example function `f` it
then reads the calls in `CORPUS/f.in`, one call per line as decimal numbers, in which an array
parameter takes the rest of the line as its first elements and zeros after them. It runs the
function's normal form on each, and writes the results to `OUT/f.expect`, one per line, so the
results of the compiled code are compared with the meaning that the function's proofs are about.
`scripts/test-examples.sh` runs the command, links the object with a C harness and compares.

With `--seed` the object holds a seeded bug: `kindOf` is compiled from `kindOfSeeded`, whose table
holds 92 where `kindOf`'s holds 91, while the expected results still come from `kindOf`, so the
test must fail on the corpus line `91`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

-- `kindOf` with a wrong entry in its table, which the test must catch
mp def kindOfSeeded (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 92, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3

mp prove kindOfSeeded by
  intro c
  vcgen [kindOfSeeded, kindOfSeeded.Pre, kindOfSeeded.Post] invariants
    · fun _ _ (s : Option UInt64 × PUnit) => ∀ v, s.1 = some v → v.toNat ≤ 3
  <;> grind [kindOfSeeded.Pre, kindOfSeeded.Post, Range.bounds_of_split, sizeMax]

/-- The array of `n` words whose first elements are `xs` and whose other elements are zero. The
harness fills a buffer from a corpus line the same way. -/
def wordsOf (n : Nat) (xs : List Nat) : Arr UInt64 n :=
  Vector.ofFn fun (i : Fin n) => (xs.getD i.val 0).toUInt64

/-- The array of `n` bytes whose first elements are `xs`, read modulo 256, and whose other
elements are zero. -/
def bytesOf (n : Nat) (xs : List Nat) : Arr UInt8 n :=
  Vector.ofFn fun (i : Fin n) => (xs.getD i.val 0).toUInt8

/-- One example function as the test calls it: its name, which is also the name of its corpus,
and its normal form over arguments read as natural numbers. This is data. -/
structure Example where
  /-- the function's name in the harness and the corpus -/
  name : String
  /-- the normal form applied to the numbers of one corpus line, giving the line the harness must
  print, or `none` when an operation fails -/
  run : List Nat → Option String

/-- How the harness prints a `Result` of an arena: the value of `ok`, or `E` for `err`. -/
def showResult {α : Type} [ToString α] : Result Unit α → String
  | ok a => toString a
  | err _ => "E"

/-- Run a line of bump-arena operations from an empty `Bump8`. The line is a list of pairs: `1 v`
allocates `v`, `2 i` reads index `i` with `getChecked`, and `3 0` resets the arena. The output
is what each operation returns, separated by spaces, with `R` for a reset. -/
def runBump : List Nat → Lib.Bump8 → List String → Option String
  | 1 :: v :: rest, b, out => do
    let (r, b') ← Lib.Bump8.alloc b v.toUInt64
    runBump rest b' (out ++ [showResult r])
  | 2 :: i :: rest, b, out => do
    let r ← Lib.Bump8.getChecked b i
    runBump rest b (out ++ [showResult r])
  | 3 :: _ :: rest, b, out => do
    let ((), b') ← Lib.Bump8.reset b
    runBump rest b' (out ++ ["R"])
  | [], _, out => some (" ".intercalate out)
  | _, _, _ => none

/-- Run a line of pool-arena operations from an empty `Pool8`: `1 v` allocates `v`, `2 k` reads
key `k` and `3 k` frees it, where the corpus uses only keys that the pool holds. -/
def runPool : List Nat → Lib.Pool8 → List String → Option String
  | 1 :: v :: rest, p, out => do
    let (r, p') ← Lib.Pool8.alloc p v.toUInt64
    runPool rest p' (out ++ [showResult r])
  | 2 :: k :: rest, p, out => do
    let w ← Lib.Pool8.get p k
    runPool rest p (out ++ [toString w])
  | 3 :: k :: rest, p, out => do
    let (w, p') ← Lib.Pool8.free p k
    runPool rest p' (out ++ [toString w])
  | [], _, out => some (" ".intercalate out)
  | _, _, _ => none

/-- The example functions of `Basic` and the arenas of `Lib` that the test calls. -/
def examples : List Example := [
  { name := "kindOf", run := fun | [c] => (kindOf c.toUInt64).map toString | _ => none },
  { name := "capped", run := fun | [n] => (capped n.toUInt64).map toString | _ => none },
  { name := "checksum", run := fun words => (checksum (wordsOf 16 words)).map toString },
  { name := "isqrt", run := fun | [x] => (isqrt x.toUInt64).map toString | _ => none },
  { name := "countAbove",
    run := fun | t :: bytes => (countAbove (bytesOf 64 bytes) t.toUInt8).map toString
               | [] => none },
  { name := "bump", run := fun ops => runBump ops ⟨wordsOf 8 [], 0⟩ [] },
  { name := "pool",
    run := fun ops => runPool ops ⟨wordsOf 8 [], Vector.replicate 8 false⟩ [] }]

/-- The module that the test compiles: `basic`, or with `seed` the same module with `kindOf`
compiled from `kindOfSeeded` under `kindOf`'s symbol. -/
def testedModule (seed : Bool) : Core.Module :=
  if seed then
    { basic with fns := basic.fns.map fun fn =>
        if fn.name == kindOf.core.name then { kindOfSeeded.core with name := fn.name } else fn }
  else basic

/-- The expected output of one corpus: the result of each call, one per line. -/
def expectedOutput (ex : Example) (corpus : String) : String :=
  let calls : List String := (corpus.splitOn "\n").filter (·.any (!·.isWhitespace))
  let results : List String := calls.map fun (line : String) =>
    let args : List Nat := ((line.splitOn " ").filter (!·.isEmpty)).map String.toNat!
    (ex.run args).elim "none\n" fun r => s!"{r}\n"
  String.join results

end Millipede.Examples

open Millipede in
/-- Run `millipede-examples`. -/
public def main (argv : List String) : IO UInt32 := do
  let some (out, corpus, seed) := (match argv with
      | [out, corpus] => some (out, corpus, false)
      | [out, corpus, "--seed"] => some (out, corpus, true)
      | _ => none : Option (String × String × Bool))
    | IO.eprintln "usage: millipede-examples OUT CORPUS [--seed]"; return 2
  IO.FS.createDirAll out
  match Driver.compileModule X64.linuxToolchain [] (Examples.testedModule seed) with
  | .error message =>
    IO.eprintln s!"millipede-examples: the module is refused: {message}"
    return 1
  | .ok obj => Emit.writeObjectFile (System.FilePath.mk out / "basic.o") obj
  for (name, m) in [("bump", Lib.bump), ("pool", Lib.pool)] do
    match Driver.compileModule X64.linuxToolchain [] m with
    | .error message =>
      IO.eprintln s!"millipede-examples: the module {name} is refused: {message}"
      return 1
    | .ok obj => Emit.writeObjectFile (System.FilePath.mk out / s!"{name}.o") obj
  for ex in Examples.examples do
    let calls ← IO.FS.readFile (System.FilePath.mk corpus / s!"{ex.name}.in")
    IO.FS.writeFile (System.FilePath.mk out / s!"{ex.name}.expect") (Examples.expectedOutput ex calls)
  return 0
