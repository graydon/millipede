module

public import Millipede.Meta.MpDef
public import Millipede.Compile.RefEntryStatement
meta import Millipede.Meta.MpDef
meta import Millipede.Compile.RefEntryStatement

@[expose] public section

/-!
# A function with a `&mut` parameter whose result goes through the result pointer

`tri` takes a word by `&mut` and returns a struct of three words, which is too large for registers,
so its callee code, as `refRootCode` gives it, saves the result pointer from slot `FR`, moves the
parameter's word down from slot `FR + 1`, runs the body and copies the result through the pointer.
The tests read the callee from the call in `useTri` and check the code's shape, the parameter frame
`RefDef.argFrame` and the ranges `RefDef.lentRanges` that an entry lends it: the referent of the
`&mut` parameter at the address in slot `FR + 1` and the result's 24 bytes at the address in slot
`FR`, both writable. Dropping the result-pointer branch of `refRootCode` fails the second guard,
and reading the parameter from the entry frame instead of `argFrame` fails the last.
-/

namespace Millipede.Tests.Sep.RefEntryPtr

open Millipede Millipede.Flat

/-- A result of three words. -/
structure Tri where
  a : UInt64
  b : UInt64
  c : UInt64
deriving Data

set_option mp.autoSafe false in
/-- Three words from a word, which is incremented in place. -/
mp def tri (x : &mut UInt64) : Tri := do
  x := x +% 1
  { a := x, b := x *% 2, c := x *% 3 }

set_option mp.autoSafe false in
/-- A call of `tri`. -/
mp def useTri (v : UInt64) : UInt64 := do
  let mut x := v
  let t := tri (&mut x)
  t.a +% t.b +% t.c +% x

/-- The reference callees of `useTri`. -/
def callees : List RefDef := useTri.exp.refCalls

/-- An entry frame with the result pointer `0x1000` in slot `FR` and the parameter's address
`0x2000` in slot `FR + 1`. -/
def entry : Frame := fun i => if i = FR then 0x1000 else if i = FR + 1 then 0x2000 else 0

#guard callees.length = 1 && callees.all fun d => d.ret.size = 24 && resPtr d.ret
-- the callee code saves the pointer, moves the parameter's word down and copies the result
#guard callees.all fun d => match refRootCode d with
  | .seq (.block _) (.seq (.store .w64 (.slot _) _ (.slot s)) (.seq (.seq (.mov t (.slot u)) _) _)) =>
    s == FR && t == FR && u == FR + 1
  | _ => false
#guard callees.all fun d => d.argFrame entry FR = 0x2000
-- the entry lends the parameter's referent and the result range, both writable
#guard callees.all fun d => d.lentRanges entry (fun _ => none) = [(0x2000, 8, true), (0x1000, 24, true)]

end Millipede.Tests.Sep.RefEntryPtr
