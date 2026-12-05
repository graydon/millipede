module

public import Millipede.Meta.Emit
public import Tests.ModFront
meta import Millipede.Meta.Emit
meta import Tests.ModFront

@[expose] public section

/-!
# The declaration a module records for a function

A module records, for each function it exports or imports, the declaration the function was built
from, whose hash covers the function's type, `requires` and `ensures` and, for a function declared
`inline`, its body. This file declares `mix` in five versions and compares their hashes. A body
edit that keeps the contract keeps the hash, so the modules that import `mix` still link against
the module rebuilt from the edit, while an edit of the contract changes it, and the link refuses an
importer built against the old contract. The body of an `inline` function is part of the hash.
-/

namespace Millipede.Tests.DeclHash

namespace V1
/-- The first body. -/
mp def mix (x : UInt64) ensures result = x *% 3 +% 7 : UInt64 := x *% 3 +% 7
end V1

namespace V2
/-- The body of `V1.mix` rewritten, with the same contract. -/
mp def mix (x : UInt64) ensures result = x *% 3 +% 7 : UInt64 := 7 +% x *% 3
end V2

namespace V3
/-- A body with another contract. -/
mp def mix (x : UInt64) ensures result = x *% 3 +% 8 : UInt64 := x *% 3 +% 8
end V3

namespace V4
/-- `V1.mix` declared `inline`. -/
mp def inline mix (x : UInt64) ensures result = x *% 3 +% 7 : UInt64 := x *% 3 +% 7
end V4

namespace V5
/-- `V2.mix` declared `inline`. -/
mp def inline mix (x : UInt64) ensures result = x *% 3 +% 7 : UInt64 := 7 +% x *% 3
end V5

open Lean Elab Command in
/-- The hash that a module records for the version `v` of `mix`. -/
meta def hashOf (v : String) : CommandElabM UInt64 := do
  let some d := Meta.declRefOf (← getEnv) s!"Millipede.Tests.DeclHash.{v}.mix"
    | throwError "no declaration {v}.mix"
  pure d.hash

-- A body edit keeps the hash, a contract edit changes it, and an `inline` body is in it.
open Lean Elab Command in
/-- info: [true, false, false] -/
#guard_msgs in
run_cmd do
  let h1 ← hashOf "V1"; let h2 ← hashOf "V2"; let h3 ← hashOf "V3"
  let h4 ← hashOf "V4"; let h5 ← hashOf "V5"
  logInfo m!"{[h1 == h2, h1 == h3, h4 == h5]}"

-- The modules of `Tests/ModFront.lean`, with the declaration of `f` recorded by `A` from one
-- version and by the importer from another: the importer built against `V1` links with `A` rebuilt
-- from `V2` and is refused with `A` rebuilt from `V3`.
open Lean Elab Command in
/-- info: [true, false] -/
#guard_msgs in
run_cmd do
  let decl (v : String) : CommandElabM Mod.Decl := return ⟨"A.f", ← hashOf v⟩
  let d1 ← decl "V1"; let d2 ← decl "V2"; let d3 ← decl "V3"
  logInfo m!"{[(ModFront.linkDecls d2 d1).toBool, (ModFront.linkDecls d3 d1).toBool]}"

end Millipede.Tests.DeclHash
