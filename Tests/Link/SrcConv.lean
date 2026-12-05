module

public import Millipede.Link.SrcConv
meta import Millipede.Link.SrcConv

@[expose] public section

/-!
Checks of the export convention on a function with one `&mut u64` and one `&u64` parameter, whose
words are the addresses `0x1000` and `0x2000`. The `&mut` parameter lends a writable range, the `&`
parameter a read-only one, and only the `&mut` parameter is handed back in place. A slice reads its
length from the word of the parameter before it.
-/

namespace Tests.Link.SrcConv

open Millipede Millipede.Comp.X64

/-- The lent ranges, in parameter order, each with whether it is writable. -/
example : refRanges [Ty.u64, Ty.u64] [.ref true, .ref false] [0x1000, 0x2000] 0 =
    [(0x1000, 8, true), (0x2000, 8, false)] := by decide

/-- Only the `&mut` parameter's final value is written back, from its own word. -/
example : (mutParams [Ty.u64, Ty.u64] [.ref true, .ref false] [0x1000, 0x2000] 0).map
    (fun m => (m.2.1, m.2.2)) = [(.ref true, [0x1000])] := by decide

/-- A word parameter lends nothing and is not handed back. -/
example : refRanges [Ty.u64] [.word] [7] 0 = [] ∧ mutParams [Ty.u64] [.word] [7] 0 = [] := by decide

/-- A `&mut` slice of at most eight `u64` cells after its hidden length 3 lends the bytes of three
cells and is handed back from its address and the length word. -/
example : refRanges [Ty.u64, Ty.slots Ty.u64 8] [.word, .slice true] [3, 0x1000] 0 =
      [(0x1000, 24, true)] ∧
    ((mutParams [Ty.u64, Ty.slots Ty.u64 8] [.word, .slice true] [3, 0x1000] 0).map
      (fun m => (m.2.1, m.2.2))) = [(.slice true, [0x1000, 3])] := by decide

end Tests.Link.SrcConv
