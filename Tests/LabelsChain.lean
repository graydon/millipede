module

public import Millipede.Meta.Label
meta import Millipede.Meta.Label

@[expose] public section

/-!
# The cost of checking labels along a chain of calls

A chain of 41 functions with labelled signatures, each calling the one before it, is checked
under a policy as it is defined. A call cites the callee's derivation, so each check costs the
same whatever the depth, and every definition after the first passes under a heartbeat limit
that does not grow along the chain. The derivation of the last function cites that of the one
before it and no other. With the citation turned off in the checker, so that each call checks
the callee's body again, the definitions fail the limit from the third one on; this was tried
once by hand and reverted.
-/

namespace Millipede.Tests.LabelsChain

open Millipede Millipede.Flow

set_option mp.autoSafe false
set_option mp.autoSpec false
set_option mp.normalForm false
set_option Elab.async false

mp extern "send" cSend (x : UInt64) : UInt64

/-- A confidentiality policy in which every extern is a public sink. -/
def cpol : Policy Conf where
  ext _ := ⟨.pub, .pub, .pub⟩
  endorse := []

mp policy cpol

/-- The bottom of the chain: a secret result from a secret and a public parameter, after sending
the public one. -/

mp def c0 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := x +% 1
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c1 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c0 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c2 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c1 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c3 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c2 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c4 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c3 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c5 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c4 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c6 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c5 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c7 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c6 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c8 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c7 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c9 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c8 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c10 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c9 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c11 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c10 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c12 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c11 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c13 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c12 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c14 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c13 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c15 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c14 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c16 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c15 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c17 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c16 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c18 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c17 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c19 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c18 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c20 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c19 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c21 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c20 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c22 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c21 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c23 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c22 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c24 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c23 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c25 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c24 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c26 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c25 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c27 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c26 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c28 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c27 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c29 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c28 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c30 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c29 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c31 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c30 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c32 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c31 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c33 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c32 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c34 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c33 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c35 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c34 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c36 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c35 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c37 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c36 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c38 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c37 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c39 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c38 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

set_option maxHeartbeats 1000 in
mp def c40 (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := do
  let a := x +% y
  let b := c39 a y
  let _ := cSend y
  let c := b ^^^ a
  c +% 7

open Lean in
run_cmd do
  let some v := ((← getEnv).find? ``c40.flows).bind (·.value? (allowOpaque := true))
    | throwError "no c40.flows"
  let cs := v.getUsedConstants
  unless cs.contains ``c39.flows do throwError "`c40.flows` does not cite `c39.flows`"
  if cs.contains ``c38.flows || cs.contains ``c38.exp then
    throwError "`c40.flows` reaches below its callee"

end Millipede.Tests.LabelsChain
