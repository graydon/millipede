module

public import Millipede.Meta.Label
public import Millipede.Meta.Report
meta import Millipede.Meta.Label
meta import Millipede.Meta.Report

@[expose] public section

/-!
# Tests of endorsements

An endorsement lets the results of one function have a lower label than its arguments. Under the
integrity policy `pol`, `clampLen` turns an untrusted count into a trusted length of at most 64,
which `pol` declares with its reason and its contract `clampLen.spec`. `useLen` writes that many
bytes of a trusted buffer, and its check passes under `pol` and fails under the policy `base`
without the endorsement. The program `echo` reads untrusted bytes and writes as many trusted bytes
as `clampLen` allows for the first byte read; its check under `pol` passes, and its theorem names
`clampLen`. Under the confidentiality policy `cpol`, `same` reveals only whether a guess matches a
secret, which is a declassification by the same rule.

The tests reject a declaration without a reason or with an empty one, one that lowers no label,
one of a function that is not an `mp def`, one that cites a definition or a theorem about another
function, and a second endorsement of one function. They reject a policy that lists an endorsement
nobody declared, for a function and for a program, and a call of an endorser whose argument lies
above the bound of its endorsement, which under the product of integrity and confidentiality is an
integrity endorser given a secret.

With `mp.flow.seedBug 3` the checker treats as an endorser every function that any policy
declares one, and builds a derivation of `useLen` under `base`, which the kernel rejects.
`#mp_endorsements` lists every endorsement of a policy with where it is used, or that it is
unused, and the flow part of `#mp_report` lists exactly the endorsements a check used.
-/

namespace Millipede.Tests.LabelsEndorse

open Millipede Millipede.Flow

set_option mp.autoSafe false

mp extern "read" eRead (fd : UInt64) (buf : &mut [U8]) : UInt64
mp extern "write" eWrite (fd : UInt64) (buf : &[U8]) : UInt64

/-- The labels of the externs: `read` returns a trusted count and untrusted bytes, and every extern
is a trusted sink. There is no endorsement. -/
def base : Policy Integ where
  ext s := match s with
    | "read" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩

/-- A length of at most 64: `n` when it is at most 64, and 0 otherwise. -/
mp def clampLen (n : UInt64) ensures result ≤ 64 : UInt64 := if n <= 64 then n else 0

/-- Write the first `clampLen n` bytes of `buf`. -/
mp def useLen (buf : &Arr UInt8 64) (n : UInt64) : Unit := do
  let k := clampLen n
  let _ := eWrite 1 (&buf[0...<k.toUsize])

/-- The policy `base` with one endorsement. -/
mp policy pol := base
  endorse clampLen from .untrusted to .trusted
    because "its result is a length of at most 64, which every buffer it is used with holds"
    by clampLen.spec

mp flow useLen under pol (buf : .trusted) (n : .untrusted)

-- The statement of the flow theorem names the endorser.
open Lean in
run_cmd do
  let ty := (← getConstInfo ``useLen.flow_sound).type
  unless ty.find? (· == mkStrLit "Millipede.Tests.LabelsEndorse.clampLen") |>.isSome do
    throwError "`useLen.flow_sound` does not name its endorser"
  if ty.find? (·.isConstOf ``Policy.endorsers) |>.isSome then
    throwError "`useLen.flow_sound` names its endorsers through the policy"

/-- error: the extern "write" receives data labelled Integ.untrusted at its sink, which is labelled Integ.trusted; the data comes from parameter `n` -/
#guard_msgs in
mp flow useLen under base (buf : .trusted) (n : .untrusted)

/-! ## Declarations that are refused -/

/-- error: the endorsement of `Millipede.Tests.LabelsEndorse.clampLen` gives no reason; write `because "…"` to say why its results may be labelled Integ.trusted whatever its arguments are -/
#guard_msgs in
mp policy noReason := base
  endorse clampLen from .untrusted to .trusted by clampLen.spec

/-- error: the endorsement of `Millipede.Tests.LabelsEndorse.clampLen` gives no reason; write `because "…"` to say why its results may be labelled Integ.trusted whatever its arguments are -/
#guard_msgs in
mp policy emptyReason := base
  endorse clampLen from .untrusted to .trusted because "  "

/-- error: the endorsement of `Millipede.Tests.LabelsEndorse.clampLen` from Integ.trusted to Integ.untrusted lowers no label, since Integ.untrusted is at least Integ.trusted -/
#guard_msgs in
mp policy raises := base
  endorse clampLen from .trusted to .untrusted because "it raises"

/-- A Lean function that is not an `mp def`. -/
def leanLen (n : UInt64) : UInt64 := n

/-- error: `Millipede.Tests.LabelsEndorse.leanLen` is not an `mp def`, so it cannot be an endorser -/
#guard_msgs in
mp policy notMp := base
  endorse leanLen from .untrusted to .trusted because "it is not Millipede code"

/-- error: `Millipede.Tests.LabelsEndorse.base` is not a theorem, so it cannot justify the endorsement of `Millipede.Tests.LabelsEndorse.clampLen` -/
#guard_msgs in
mp policy citesDef := base
  endorse clampLen from .untrusted to .trusted because "see `base`" by base

/-- error: `Nat.le_refl` is not about `Millipede.Tests.LabelsEndorse.clampLen`: its statement mentions neither `Millipede.Tests.LabelsEndorse.clampLen` nor a function that `Millipede.Tests.LabelsEndorse.clampLen` calls -/
#guard_msgs in
mp policy citesOther := base
  endorse clampLen from .untrusted to .trusted because "a theorem" by Nat.le_refl

/-- error: `Millipede.Tests.LabelsEndorse.clampLen` is already an endorser of this policy -/
#guard_msgs in
mp policy twice := pol
  endorse clampLen from .untrusted to .trusted because "again"

/-- Write the first `clampLen n` bytes of `buf`, as `useLen` does. -/
mp def useLenU (buf : &Arr UInt8 64) (n : UInt64) : Unit := do
  let k := clampLen n
  let _ := eWrite 1 (&buf[0...<k.toUsize])

/-- error: the policy lists `Millipede.Tests.LabelsEndorse.clampLen` as an endorser from Integ.trusted to Integ.trusted, but no `mp policy … endorse … because` declares that endorsement -/
#guard_msgs in
mp flow useLenU under { base with endorse := [⟨"Millipede.Tests.LabelsEndorse.clampLen", .trusted, .trusted⟩] }
  (buf : .trusted) (n : .untrusted)

/-- error: the policy lists `Millipede.Tests.LabelsEndorse.useLen` as an endorser from Integ.untrusted to Integ.trusted, but no `mp policy … endorse … because` declares that endorsement -/
#guard_msgs in
mp policy inherits := { base with endorse := [⟨"Millipede.Tests.LabelsEndorse.useLen", .untrusted, .trusted⟩] }
  endorse clampLen from .untrusted to .trusted because "a length of at most 64"

/-! ## The seeded hole -/

/-- error: the kernel rejects the flow derivation that the checker built for `useLenU` -/
#guard_msgs in
set_option mp.flow.seedBug 3 in
mp flow useLenU under base (buf : .trusted) (n : .untrusted)

/-! ## A program -/

/-- The root of `echo`: an input buffer, the length of the output and the output buffer. -/
structure R where
  inb : Arr UInt8 64
  n : UInt64
  out : Arr UInt8 64
deriving Data

/-- The initial root. -/
mp def rInit : R := { inb := Vector.replicate 64 0, n := 0, out := Vector.replicate 64 0 }

/-- Read into `inb`, and write as many bytes of `out` as `clampLen` allows for the first byte
read. -/
mp def rStep (r : &mut R) : Unit := do
  let _ := eRead 0 (&mut r.inb[0...<64])
  r.n := clampLen r.inb[0].toUInt64
  let n := r.n
  let _ := eWrite 1 (&r.out[0...<n.toUsize])

mp program echo (root : R) init rInit step rStep

mp flow program echo under pol {r : inb := .untrusted, n := .trusted, out := .trusted}

/-- error: the policy lists `Millipede.Tests.LabelsEndorse.rStep` as an endorser from Integ.untrusted to Integ.trusted, but no `mp policy … endorse … because` declares that endorsement -/
#guard_msgs in
mp flow program echo under
  { base with endorse := [⟨"Millipede.Tests.LabelsEndorse.rStep", .untrusted, .trusted⟩] }
  {r : inb := .untrusted, n := .trusted, out := .trusted}

/-! ## Arguments above the declared bound -/

/-- The labels of the externs for integrity and confidentiality together: every extern is a
trusted, public sink. -/
def base2 : Policy (Integ × Conf) where
  ext _ := ⟨(.trusted, .pub), (.trusted, .pub), (.trusted, .pub)⟩

/-- An integrity endorsement of `clampLen`, which declassifies nothing. -/
mp policy pol2 := base2
  endorse clampLen from (.untrusted, .pub) to (.trusted, .pub)
    because "its result is a length of at most 64, which every buffer it is used with holds"
    by clampLen.spec

/-- error: the endorser `LabelsEndorse.clampLen` is declared for arguments labelled (Integ.untrusted,
  Conf.pub), and the argument for parameter `n` has label (Integ.untrusted,
  Conf.secret); the data comes from parameter `n` -/
#guard_msgs in
mp flow useLenU under pol2 (buf : (.trusted, .pub)) (n : (.untrusted, .secret))

/-- Write the first `clampLen n` bytes of `buf`, as `useLen` does. -/
mp def useLenP (buf : &Arr UInt8 64) (n : UInt64) : Unit := do
  let k := clampLen n
  let _ := eWrite 1 (&buf[0...<k.toUsize])

mp flow useLenP under pol2 (buf : (.trusted, .pub)) (n : (.untrusted, .pub))

/-! ## Declassification -/

/-- Labels for confidentiality: every extern is a public sink. -/
def cbase : Policy Conf where
  ext _ := ⟨.pub, .pub, .pub⟩

/-- Whether the guess is the secret. -/
mp def same (secret guess : UInt64) ensures result = (secret == guess) : Bool := secret == guess

/-- The answer to a guess. -/
mp def login (secret guess : UInt64) : Bool := same secret guess

/-- A confidentiality policy that declassifies the comparison of a guess with a secret. -/
mp policy cpol := cbase
  endorse same from .secret to .pub
    because "it reveals one bit, whether the guess is the secret, which the protocol answers"
    by same.spec

mp flow login under cpol (secret : .secret) (guess : .pub) returns .pub

/-- error: the result of `login` has label Conf.secret when the function returns, above its declared label Conf.pub; the data comes from parameter `secret` -/
#guard_msgs in
mp flow login under cbase (secret : .secret) (guess : .pub) returns .pub

/-! ## Listing the endorsements -/

/-- A policy with an endorsement that no check uses. -/
mp policy polUnused := pol
  endorse same from .untrusted to .trusted because "an equality test on untrusted data"

/-- info: policy `pol`: 1 endorsement(s)
endorse LabelsEndorse.clampLen from Integ.untrusted to Integ.trusted
  because "its result is a length of at most 64, which every buffer it is used with holds"
  by clampLen.spec
  declared in `Millipede.Tests.LabelsEndorse.pol` at Tests.LabelsEndorse:61
  used by the checks of `LabelsEndorse.useLen`, `LabelsEndorse.echo` -/
#guard_msgs in
#mp_endorsements pol

/-- info: policy `polUnused`: 2 endorsement(s)
endorse LabelsEndorse.clampLen from Integ.untrusted to Integ.trusted
  because "its result is a length of at most 64, which every buffer it is used with holds"
  by clampLen.spec
  declared in `Millipede.Tests.LabelsEndorse.pol` at Tests.LabelsEndorse:61
  unused: no flow check under this policy calls it
endorse LabelsEndorse.same from Integ.untrusted to Integ.trusted
  because "an equality test on untrusted data"
  cites no theorem
  declared in `Millipede.Tests.LabelsEndorse.polUnused` at Tests.LabelsEndorse:226
  unused: no flow check under this policy calls it -/
#guard_msgs in
#mp_endorsements polUnused

-- The flow part of `#mp_report` for the program and for `login`: the endorsements used, each with
-- where it is called, and those of the policy that the check does not use.
open Lean Elab Command in
run_cmd do
  let expect (d : Name) (ls : List String) : CommandElabM Unit := do
    let got ← liftTermElabM (Meta.Endorse.reportLines (← getEnv) d)
    unless got == ls do throwError "report of {d}:\n{String.intercalate "\n" got}"
  expect ``echo [
    "information flow under `pol`: 1 endorsement(s) used",
    "  endorse LabelsEndorse.clampLen from Integ.untrusted to Integ.trusted",
    "    because \"its result is a length of at most 64, which every buffer it is used with holds\"",
    "    by clampLen.spec",
    "    declared in `Millipede.Tests.LabelsEndorse.pol` at Tests.LabelsEndorse:61",
    "    called in `LabelsEndorse.rStep`"]
  expect ``login [
    "information flow under `cpol`: 1 endorsement(s) used",
    "  endorse LabelsEndorse.same from Conf.secret to Conf.pub",
    "    because \"it reveals one bit, whether the guess is the secret, which the protocol answers\"",
    "    by same.spec",
    "    declared in `Millipede.Tests.LabelsEndorse.cpol` at Tests.LabelsEndorse:212",
    "    called in `LabelsEndorse.login`"]

end Millipede.Tests.LabelsEndorse
