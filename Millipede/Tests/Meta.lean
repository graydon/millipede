module

public import Millipede.Meta.Command
open Millipede

set_option experimental.vcgen true

mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3

mp prove kindOf by
  intro c
  vcgen [kindOf, kindOf.Pre, kindOf.Post] invariants
    · fun _ _ (s : Option UInt64 × PUnit) => ∀ v, s.1 = some v → v.toNat ≤ 3
  <;> grind [kindOf.Pre, kindOf.Post, Millipede.Range.bounds_of_split, Millipede.sizeMax]

#check kindOf.spec
#check kindOf.safe

mp def capped (n : UInt64) : UInt64 := do
  let mut n := n
  let mut c := 0
  for i in 0...<min n 5 do
    n := n +% 1
    c := c +% 1
  c *% 100 +% n

#check capped.contract
example : capped 7 = some 512 := by decide
example : kindOf 91 = some 1 := by decide

open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ kindOf.core [.u64 91] [] =
    some ⟨.u64 1, [], []⟩ := by decide
open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ capped.core [.u64 7] [] =
    some ⟨.u64 512, [], []⟩ := by decide
#print capped.DenoteEq
#print capped.Agrees
