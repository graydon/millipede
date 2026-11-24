module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Tests that the automatic proofs scale with the size of a function

`chain40` passes a value through forty functions with contracts, and each call's `requires` holds
only by the contracts of the calls before it. `steps16` has sixteen statements that branch, and
its `ensures` holds on every path. The obligations of `chain40` are proved by `mp_auto_calls`,
those of the same chain in `chain40auto` and the contracts of `chain40` and `steps16` by
`mp def`'s own attempt. Each proof fits the default heartbeat limits, and that of `steps16` a
smaller one set in this file. The attempts take each callee's contract at its call in order, give
each goal only the facts that matter to it, prove a goal that recurs once, and drop the branches
that the facts so far rule out. The test has teeth: without these steps plain `mp_auto` runs out
of the limit on the obligations of `chain40`, `mp def` does not prove those of `chain40auto`, and
the contract of `steps16` is not proved within its limit.

A wrong program is not proved within the same limits. `chainBad`, whose last callee requires more
than its argument meets, keeps its obligations open under `mp_auto_calls`, and so does a branching
function with a false `ensures`.
-/

namespace Millipede.Tests.AutoScale

open Millipede Std.WP

set_option experimental.vcgen true

mp def inc1 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 1
mp def inc2 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 2 -% 1
mp def inc3 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 3 -% 2
mp def inc4 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 4 -% 3
mp def inc5 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 5 -% 4
mp def inc6 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 6 -% 5
mp def inc7 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 7 -% 6
mp def inc8 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 8 -% 7
mp def inc9 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 9 -% 8
mp def inc10 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 10 -% 9
mp def inc11 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 11 -% 10
mp def inc12 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 12 -% 11
mp def inc13 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 13 -% 12
mp def inc14 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 14 -% 13
mp def inc15 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 15 -% 14
mp def inc16 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 16 -% 15
mp def inc17 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 17 -% 16
mp def inc18 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 18 -% 17
mp def inc19 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 19 -% 18
mp def inc20 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 20 -% 19
mp def inc21 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 21 -% 20
mp def inc22 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 22 -% 21
mp def inc23 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 23 -% 22
mp def inc24 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 24 -% 23
mp def inc25 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 25 -% 24
mp def inc26 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 26 -% 25
mp def inc27 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 27 -% 26
mp def inc28 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 28 -% 27
mp def inc29 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 29 -% 28
mp def inc30 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 30 -% 29
mp def inc31 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 31 -% 30
mp def inc32 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 32 -% 31
mp def inc33 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 33 -% 32
mp def inc34 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 34 -% 33
mp def inc35 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 35 -% 34
mp def inc36 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 36 -% 35
mp def inc37 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 37 -% 36
mp def inc38 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 38 -% 37
mp def inc39 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 39 -% 38
mp def inc40 (x : UInt64) requires x < 100000 ensures result = x + 1 : UInt64 := x +% 40 -% 39

set_option mp.autoSafe false in
mp def chain40 (v0 : UInt64) requires v0 < 1000 ensures result = v0 + 40 : UInt64 := do
  let v1 := inc1 v0
  let v2 := inc2 v1
  let v3 := inc3 v2
  let v4 := inc4 v3
  let v5 := inc5 v4
  let v6 := inc6 v5
  let v7 := inc7 v6
  let v8 := inc8 v7
  let v9 := inc9 v8
  let v10 := inc10 v9
  let v11 := inc11 v10
  let v12 := inc12 v11
  let v13 := inc13 v12
  let v14 := inc14 v13
  let v15 := inc15 v14
  let v16 := inc16 v15
  let v17 := inc17 v16
  let v18 := inc18 v17
  let v19 := inc19 v18
  let v20 := inc20 v19
  let v21 := inc21 v20
  let v22 := inc22 v21
  let v23 := inc23 v22
  let v24 := inc24 v23
  let v25 := inc25 v24
  let v26 := inc26 v25
  let v27 := inc27 v26
  let v28 := inc28 v27
  let v29 := inc29 v28
  let v30 := inc30 v29
  let v31 := inc31 v30
  let v32 := inc32 v31
  let v33 := inc33 v32
  let v34 := inc34 v33
  let v35 := inc35 v34
  let v36 := inc36 v35
  let v37 := inc37 v36
  let v38 := inc38 v37
  let v39 := inc39 v38
  let v40 := inc40 v39
  v40

mp prove chain40.safe := by mp_auto_calls

example := @chain40.spec

-- The same chain with the obligations left to `mp def`'s own attempt.
mp def chain40auto (v0 : UInt64) requires v0 < 1000 : UInt64 := do
  let v1 := inc1 v0
  let v2 := inc2 v1
  let v3 := inc3 v2
  let v4 := inc4 v3
  let v5 := inc5 v4
  let v6 := inc6 v5
  let v7 := inc7 v6
  let v8 := inc8 v7
  let v9 := inc9 v8
  let v10 := inc10 v9
  let v11 := inc11 v10
  let v12 := inc12 v11
  let v13 := inc13 v12
  let v14 := inc14 v13
  let v15 := inc15 v14
  let v16 := inc16 v15
  let v17 := inc17 v16
  let v18 := inc18 v17
  let v19 := inc19 v18
  let v20 := inc20 v19
  let v21 := inc21 v20
  let v22 := inc22 v21
  let v23 := inc23 v22
  let v24 := inc24 v23
  let v25 := inc25 v24
  let v26 := inc26 v25
  let v27 := inc27 v26
  let v28 := inc28 v27
  let v29 := inc29 v28
  let v30 := inc30 v29
  let v31 := inc31 v30
  let v32 := inc32 v31
  let v33 := inc33 v32
  let v34 := inc34 v33
  let v35 := inc35 v34
  let v36 := inc36 v35
  let v37 := inc37 v36
  let v38 := inc38 v37
  let v39 := inc39 v38
  let v40 := inc40 v39
  v40

example := @chain40auto.safe

set_option mp.autoSafe.maxHeartbeats 100000 in
mp def steps16 (v0 : UInt64) requires v0 < 1000 ensures result ≤ v0 + 16 : UInt64 := do
  let v1 := if v0 < 5 then v0 +% 1 else v0
  let v2 := if v1 < 5 then v1 +% 1 else v1
  let v3 := if v2 < 5 then v2 +% 1 else v2
  let v4 := if v3 < 5 then v3 +% 1 else v3
  let v5 := if v4 < 5 then v4 +% 1 else v4
  let v6 := if v5 < 5 then v5 +% 1 else v5
  let v7 := if v6 < 5 then v6 +% 1 else v6
  let v8 := if v7 < 5 then v7 +% 1 else v7
  let v9 := if v8 < 5 then v8 +% 1 else v8
  let v10 := if v9 < 5 then v9 +% 1 else v9
  let v11 := if v10 < 5 then v10 +% 1 else v10
  let v12 := if v11 < 5 then v11 +% 1 else v11
  let v13 := if v12 < 5 then v12 +% 1 else v12
  let v14 := if v13 < 5 then v13 +% 1 else v13
  let v15 := if v14 < 5 then v14 +% 1 else v14
  let v16 := if v15 < 5 then v15 +% 1 else v15
  v16

example := @steps16.spec

/-! ## Wrong programs are not proved -/

/-- A callee whose `requires` is too strong for the chain below. -/
mp def incTight (x : UInt64) requires x < 1003 ensures result = x + 1 : UInt64 := x +% 1

-- The last call requires `x < 1003`, and its argument is `v0 + 8`, which can be `1007`.
#guard_msgs (drop info) in
set_option mp.autoSafe false in
mp def chainBad (v0 : UInt64) requires v0 < 1000 ensures result = v0 + 9 : UInt64 := do
  let v1 := inc1 v0
  let v2 := inc2 v1
  let v3 := inc3 v2
  let v4 := inc4 v3
  let v5 := inc5 v4
  let v6 := inc6 v5
  let v7 := inc7 v6
  let v8 := inc8 v7
  incTight v8

example : True := by
  fail_if_success (have : chainBad.SafeGoal := by mp_auto_calls)
  trivial

-- From `v0 = 0` the statements add five, which `ensures` says they do not.
#guard_msgs (drop info) in
set_option mp.autoSafe.maxHeartbeats 100000 in
mp def stepsBad (v0 : UInt64) requires v0 < 1000 ensures result ≤ v0 + 4 : UInt64 := do
  let v1 := if v0 < 5 then v0 +% 1 else v0
  let v2 := if v1 < 5 then v1 +% 1 else v1
  let v3 := if v2 < 5 then v2 +% 1 else v2
  let v4 := if v3 < 5 then v3 +% 1 else v3
  let v5 := if v4 < 5 then v4 +% 1 else v4
  let v6 := if v5 < 5 then v5 +% 1 else v5
  let v7 := if v6 < 5 then v6 +% 1 else v6
  let v8 := if v7 < 5 then v7 +% 1 else v7
  let v9 := if v8 < 5 then v8 +% 1 else v8
  let v10 := if v9 < 5 then v9 +% 1 else v9
  let v11 := if v10 < 5 then v10 +% 1 else v10
  let v12 := if v11 < 5 then v11 +% 1 else v11
  let v13 := if v12 < 5 then v12 +% 1 else v12
  let v14 := if v13 < 5 then v13 +% 1 else v13
  let v15 := if v14 < 5 then v14 +% 1 else v14
  let v16 := if v15 < 5 then v15 +% 1 else v15
  v16

/-- error: Unknown constant `Millipede.Tests.AutoScale.stepsBad.spec` -/
#guard_msgs in
#check @stepsBad.spec

end Millipede.Tests.AutoScale
