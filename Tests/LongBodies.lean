module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Tests for the cost of long function bodies

`mp def` proves the equation between the meaning of a function's term and its normal form with a
rewrite for each construct of the term that has a continuation, such as a `let`, so the kernel
checks a proof whose size grows with the term and does not evaluate the meaning of the
continuation at each step. The function below has thirty-two statements in a loop, of which
twenty-four jump with `continue`, `break` or `return`. It is elaborated under a heartbeat limit of
a quarter of Lean's default, which bounds the work of `simp`, and a check after it finds the
rewrites in the proof. A proof that leaves the kernel to evaluate the continuation at each step
makes this module take minutes and over 10 GB, and the check fails.
-/

namespace Millipede.Tests.LongBodies

open Millipede

set_option mp.autoSafe false

set_option maxHeartbeats 50000 in
/-- Thirty-two statements in a loop, which repeat four kinds: a two-way update that otherwise
ends the iteration with `continue`, a `break`, a `return` and an update. -/
mp def jumps32 (x : UInt64) : UInt64 := do
  let mut s := 0
  let mut t := 0
  for i in (0 : UInt64)...<4 do
    if (x >>> 0) % 3 == 0 then s := s +% 0 else if (x >>> 0) % 3 == 1 then t := t +% 0 else continue
    if (x >>> 1) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s +% t *% 3
    if (x >>> 4) % 3 == 0 then s := s +% 4 else if (x >>> 4) % 3 == 1 then t := t +% 4 else continue
    if (x >>> 5) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s +% t *% 7
    if (x >>> 8) % 3 == 0 then s := s +% 8 else if (x >>> 8) % 3 == 1 then t := t +% 8 else continue
    if (x >>> 9) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s +% t *% 11
    if (x >>> 12) % 3 == 0 then s := s +% 12 else if (x >>> 12) % 3 == 1 then t := t +% 12 else continue
    if (x >>> 13) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s +% t *% 15
    if (x >>> 16) % 3 == 0 then s := s +% 16 else if (x >>> 16) % 3 == 1 then t := t +% 16 else continue
    if (x >>> 17) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s +% t *% 19
    if (x >>> 20) % 3 == 0 then s := s +% 20 else if (x >>> 20) % 3 == 1 then t := t +% 20 else continue
    if (x >>> 21) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s +% t *% 23
    if (x >>> 24) % 3 == 0 then s := s +% 24 else if (x >>> 24) % 3 == 1 then t := t +% 24 else continue
    if (x >>> 25) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s +% t *% 27
    if (x >>> 28) % 3 == 0 then s := s +% 28 else if (x >>> 28) % 3 == 1 then t := t +% 28 else continue
    if (x >>> 29) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s +% t *% 31
    s := s +% i
  s *% 1000 +% t

/-- The reference for `jumps32`, the same body in Lean's own `do` notation. -/
def jumps32Ref (x : UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  let mut t : UInt64 := 0
  for i in List.range 4 do
    if (x >>> 0) % 3 == 0 then s := s + 0 else if (x >>> 0) % 3 == 1 then t := t + 0 else continue
    if (x >>> 1) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s + t * 3
    if (x >>> 4) % 3 == 0 then s := s + 4 else if (x >>> 4) % 3 == 1 then t := t + 4 else continue
    if (x >>> 5) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s + t * 7
    if (x >>> 8) % 3 == 0 then s := s + 8 else if (x >>> 8) % 3 == 1 then t := t + 8 else continue
    if (x >>> 9) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s + t * 11
    if (x >>> 12) % 3 == 0 then s := s + 12 else if (x >>> 12) % 3 == 1 then t := t + 12 else continue
    if (x >>> 13) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s + t * 15
    if (x >>> 16) % 3 == 0 then s := s + 16 else if (x >>> 16) % 3 == 1 then t := t + 16 else continue
    if (x >>> 17) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s + t * 19
    if (x >>> 20) % 3 == 0 then s := s + 20 else if (x >>> 20) % 3 == 1 then t := t + 20 else continue
    if (x >>> 21) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s + t * 23
    if (x >>> 24) % 3 == 0 then s := s + 24 else if (x >>> 24) % 3 == 1 then t := t + 24 else continue
    if (x >>> 25) % 5 == 4 then break
    if (s >>> 2) % 7 == 6 then return t
    s := s + t * 27
    if (x >>> 28) % 3 == 0 then s := s + 28 else if (x >>> 28) % 3 == 1 then t := t + 28 else continue
    if (x >>> 29) % 5 == 4 then break
    if (s >>> 6) % 7 == 6 then return t
    s := s + t * 31
    s := s + UInt64.ofNat i
  return s * 1000 + t

example : [0, 1, 5, 0x5555, 0xffffff, 123456789, 0xfedcba9876543210].all fun x =>
    (jumps32 x).run == jumps32Ref x := by decide

-- The proof of `jumps32.lexp_run` rewrites the `let`s of the term with `Exp.run_let`, at least
-- as many times as there are distinct ones.
open Lean in
run_cmd do
  let count (n c : Name) : Elab.Command.CommandElabM Nat := do
    let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true))
      | throwError "no {n}"
    let r ← IO.mkRef 0
    v.forEach fun s => if s.isAppOf c then r.modify (· + 1) else pure ()
    r.get
  let lets ← count ``jumps32.lexp ``Exp.let_
  let rws ← count ``jumps32.lexp_run ``Exp.run_let
  unless lets ≤ rws do
    throwError "`jumps32.lexp_run` rewrites with `Exp.run_let` {rws} times, for {lets} `let`s"

end Millipede.Tests.LongBodies
