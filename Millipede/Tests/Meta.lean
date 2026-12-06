module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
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

/-! A statement `if` keeps its `else` block in the normal form and in the Core term. -/

namespace MetaTestNs

mp def ab3 (c : Bool) : UInt64 := do
  let mut a : UInt64 := 0
  if c then a := 1 else a := 3
  a

mp def chain (x : UInt64) : UInt64 := do
  if x == 0 then return 10
  else if x == 1 then return 11
  else return 12

end MetaTestNs

-- the definitions of a namespaced `mp def` are in that namespace, once
#check MetaTestNs.ab3.core
#check MetaTestNs.ab3.safe
example : MetaTestNs.ab3 false = some 3 := by decide
example : MetaTestNs.ab3 true = some 1 := by decide
example : MetaTestNs.chain 0 = some 10 := by decide
example : MetaTestNs.chain 1 = some 11 := by decide
example : MetaTestNs.chain 7 = some 12 := by decide
open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ MetaTestNs.ab3.core
    [.bool false] [] = some ⟨.u64 3, [], []⟩ := by decide
open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ MetaTestNs.ab3.core
    [.bool true] [] = some ⟨.u64 1, [], []⟩ := by decide
open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ MetaTestNs.chain.core
    [.u64 1] [] = some ⟨.u64 11, [], []⟩ := by decide
open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ MetaTestNs.chain.core
    [.u64 9] [] = some ⟨.u64 12, [], []⟩ := by decide

/-! The run-time bound of a loop is read once, before the loop, even when the body assigns the
variable it is read from. -/

example : capped 1 = some 102 := by decide
open Millipede.Core in
example : Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ capped.core [.u64 1] [] =
    some ⟨.u64 102, [], []⟩ := by decide
#mp_open
