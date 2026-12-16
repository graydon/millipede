module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program

/-!
# Tests of effect sets and capabilities

`putByte` is an extern of the class `stdio.out` and `getByte` one of `stdio.in`, so a function
calls `putByte` only when it holds a token whose class covers `stdio.out`. `say` holds one and
states a trace contract, which `mp def` proves with the token erased: its Core signature takes
only the byte. `greet` derives a `stdio.out` token from a `stdio` token with `stdoutOf`, an
ordinary function that calls `Cap.narrow`, and drops it when done. A caller that declares the
effect set `[stdio]` may call `greet`, and one that declares `[net]` is refused.

Each refusal below is a seeded breach: calling a gated extern without a token, calling a callee
outside the declared effect set, building a token, narrowing to a class the token does not cover,
keeping one in a structure, and dropping, copying or reusing a token. Deleting the check in
`Meta/Capability.lean` that refuses each of the first five makes its `#guard_msgs` fail, and
deleting the instance `Linear (Cap cls)` makes the last three fail. The last test applies
`Core.Fn.meaning_appendsOnly` to a Core function that calls an extern, and fails when the lemma
says nothing of the extern's events.
-/

set_option experimental.vcgen true

namespace Millipede.TestCaps

mp extern c "mp_writebyte" putByte (fd : UInt64) (b : UInt64) effects [stdio.out] : UInt64
mp extern c "mp_readbyte" getByte (fd : UInt64) effects [stdio.in] : UInt64

mp def say (out : &Cap "stdio.out") (b : UInt64)
    ensures Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events : Unit := do
  let _ := putByte 1 b

mp def stdoutOf (io : &Cap "stdio") : Cap "stdio.out" := Cap.narrow io

public mp def greet (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  say (&out) 104
  say (&out) 105
  let ⟨_⟩ := out

mp def echo (io : &Cap "stdio") effects [stdio] : Unit := do
  let c := getByte 0
  greet (&io)

-- the tokens are erased: the Core signatures take only data
example : say.sig = { params := [.u64], result := .unit } := rfl
example : stdoutOf.sig = { params := [], result := .unit } := rfl
#check (say.contract : say.Contract)

/--
error: `Millipede.TestCaps.sneaky` calls `Millipede.TestCaps.putByte`, an extern of class `stdio.out`, without a capability of that class; a function holds the capabilities it takes as parameters `Cap c` or `&Cap c`
-/
#guard_msgs in
public mp def sneaky (b : UInt64) : Unit := do
  let _ := putByte 1 b

/--
error: `Millipede.TestCaps.reader` calls `Millipede.TestCaps.getByte`, an extern of class `stdio.in`, without a capability of that class; a function holds the capabilities it takes as parameters `Cap c` or `&Cap c`
-/
#guard_msgs in
public mp def reader (out : &Cap "stdio.out") : UInt64 := getByte 0

/--
error: `Millipede.TestCaps.quiet` calls `Millipede.TestCaps.greet`, of effect `stdio.out`, which is outside the effect set [net] that `Millipede.TestCaps.quiet` declares
-/
#guard_msgs in
public mp def quiet (io : &Cap "stdio") effects [net] : Unit := greet (&io)

/-- error: a capability is never built; `mp program` grants it and `Cap.narrow` derives it -/
#guard_msgs in
mp def forge (b : UInt64) : Unit := do
  let out : Cap "stdio.out" := ⟨()⟩
  say (&out) b
  let ⟨_⟩ := out

/--
error: a capability of class `stdio.out` does not cover the class `stdio`, so `Cap.narrow` cannot derive it
-/
#guard_msgs in
mp def widen (out : &Cap "stdio.out") : Cap "stdio" := Cap.narrow out

/--
error: the linear value of `out`, of type Cap "stdio.out", is never used
-/
#guard_msgs in
mp def leak (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  say (&out) 104

/-- error: `out` is used after it was moved -/
#guard_msgs in
mp def twice (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  let copy := out
  let ⟨_⟩ := copy
  let ⟨_⟩ := out

/-- error: `out` is used after it was taken apart -/
#guard_msgs in
mp def afterDrop (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  let ⟨_⟩ := out
  say (&out) 104

/-- A structure that would keep a token. It has no layout, because a token has none, so it is
refused before the check of where tokens may be kept. -/
public structure Holder where
  /-- the token -/
  out : Cap "stdio.out"

/--
error: `Millipede.TestCaps.Holder` has no `Data` instance; its module derives one with `deriving Data`
-/
#guard_msgs in
mp def keep (h : &Holder) : Unit := ()

/-! ## What an effect set means -/

/-- A Core function that calls the extern `mp_writebyte` once. -/
def writeOnce : Core.Fn :=
  { name := "writeOnce", sig := { params := [], result := .u64 },
    body := .call (.externC "mp_writebyte") { params := [.u64, .u64], result := .u64 }
      [.lit .u64 1, .lit .u64 65] }

/-- `writeOnce` appends only calls of `mp_writebyte`, so no event of any other class. -/
example (ctx : Core.Ctx) (world : World) (r : Core.CallResult)
    (called : writeOnce.meaning ctx [] world = some r) :
    ∃ events, r.world = world ++ events ∧ Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events :=
  Core.Fn.meaning_appendsOnly (allowed := (· = .cfn "mp_writebyte"))
    (fun _ member => by simp [writeOnce, Core.Exp.callees] at member)
    (fun _ member => by simpa [writeOnce, Core.Exp.externs] using member) called

end Millipede.TestCaps
