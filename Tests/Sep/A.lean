module

public import Millipede.Meta.EmitUnit
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# Module compilation: the lowest module

The program of `Tests/Sep/C.lean` calls into this module directly and through `Tests/Sep/B.lean`,
and `scripts/check/modules-check.sh` compiles each of the three to its own object. The script edits a copy
of `mix` to show that a change of its body that keeps its signature leaves the other modules'
objects alone, and that a larger change makes the modules that call it compile again. `addN` has an
instance for each size, called from B and from C, and the program does not call `extra`. `sum2` has
a reference parameter, and the script edits C to pass it a slice in another way, which leaves this
module's object alone because the parameter's calling convention follows from `sum2` alone. `big` is
`inline` but too large for the inliner, so a client calls its own private copy. `keep` is declared
`inline`, so its body is part of the module's interface and the program's step may hold it inlined,
while `mix`, called from B and C, stays called. `twist`, which B calls, is `inline` as well, so B's
compile puts its body, two calls of `mix`, in place of the call. An edit of `mix` within the slack leaves this
module's public part unchanged, so Lake would not rebuild B and C, and so does an edit of the body
of `sum2`, whose contract has binders that the body's command introduces.
-/

namespace Millipede.Tests.Sep.A

/-- A step of a mixing function. -/
mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7

/-- `mix` unfolded, which makes Lean generate its equation lemmas; their statements hold the body,
and the script checks that they stay out of the module's public part. -/
private theorem mix_unfolds (x : UInt64) : (mix x).run = (mix x).run + 0 := by
  simp [mix]

/-- Two mixed words, combined. -/
mp def inline twist (x y : UInt64) : UInt64 := mix x +% mix y *% 5

/-- A word unchanged, an `inline` function whose body the Core inliner may put into a caller of
another module. -/
mp def inline keep (x : UInt64) : UInt64 := x *% 1

/-- A word unchanged, an `inline` function whose body has more nodes than `INL_NODES` and many
locals, so the Core inliner declines it and a client holds a private copy. -/
mp def inline big (x : UInt64) : UInt64 := do
  let a0 := x +% 1
  let a1 := x *% 3 +% a0
  let a2 := a1 *% 5 +% a0 ^^^ 2
  let a3 := a2 *% 7 +% a1 ^^^ 3
  let a4 := a3 *% 9 +% a2 ^^^ 4
  let a5 := a4 *% 11 +% a3 ^^^ 5
  let a6 := a5 *% 13 +% a4 ^^^ 6
  let a7 := a6 *% 15 +% a5 ^^^ 7
  let a8 := a7 *% 17 +% a6 ^^^ 8
  let a9 := a8 *% 19 +% a7 ^^^ 9
  let a10 := a9 *% 21 +% a8 ^^^ 10
  let a11 := a10 *% 23 +% a9 ^^^ 11
  let a12 := a11 *% 25 +% a10 ^^^ 12
  let a13 := a12 *% 27 +% a11 ^^^ 13
  let a14 := a13 *% 29 +% a12 ^^^ 14
  let a15 := a14 *% 31 +% a13 ^^^ 15
  let a16 := a15 *% 33 +% a14 ^^^ 16
  let a17 := a16 *% 35 +% a15 ^^^ 17
  let a18 := a17 *% 37 +% a16 ^^^ 18
  let a19 := a18 *% 39 +% a17 ^^^ 19
  let a20 := a19 *% 41 +% a18 ^^^ 20
  let a21 := a20 *% 43 +% a19 ^^^ 21
  let a22 := a21 *% 45 +% a20 ^^^ 22
  let a23 := a22 *% 47 +% a21 ^^^ 23
  let a24 := a23 *% 49 +% a22 ^^^ 24
  let a25 := a24 *% 51 +% a23 ^^^ 25
  let a26 := a25 *% 53 +% a24 ^^^ 26
  let a27 := a26 *% 55 +% a25 ^^^ 27
  let a28 := a27 *% 57 +% a26 ^^^ 28
  let a29 := a28 *% 59 +% a27 ^^^ 29
  let a30 := a29 *% 61 +% a28 ^^^ 30
  let a31 := a30 *% 63 +% a29 ^^^ 31
  let a32 := a31 *% 65 +% a30 ^^^ 32
  let a33 := a32 *% 67 +% a31 ^^^ 33
  let a34 := a33 *% 69 +% a32 ^^^ 34
  let a35 := a34 *% 71 +% a33 ^^^ 35
  let a36 := a35 *% 73 +% a34 ^^^ 36
  let a37 := a36 *% 75 +% a35 ^^^ 37
  let a38 := a37 *% 77 +% a36 ^^^ 38
  let a39 := a38 *% 79 +% a37 ^^^ 39
  let a40 := a39 *% 81 +% a38 ^^^ 40
  let a41 := a40 *% 83 +% a39 ^^^ 41
  let a42 := a41 *% 85 +% a40 ^^^ 42
  let a43 := a42 *% 87 +% a41 ^^^ 43
  let a44 := a43 *% 89 +% a42 ^^^ 44
  let a45 := a44 *% 91 +% a43 ^^^ 45
  let a46 := a45 *% 93 +% a44 ^^^ 46
  let a47 := a46 *% 95 +% a45 ^^^ 47
  let a48 := a47 *% 97 +% a46 ^^^ 48
  let a49 := a48 *% 99 +% a47 ^^^ 49
  let a50 := a49 *% 101 +% a48 ^^^ 50
  let a51 := a50 *% 103 +% a49 ^^^ 51
  let a52 := a51 *% 105 +% a50 ^^^ 52
  let a53 := a52 *% 107 +% a51 ^^^ 53
  let a54 := a53 *% 109 +% a52 ^^^ 54
  let a55 := a54 *% 111 +% a53 ^^^ 55
  let a56 := a55 *% 113 +% a54 ^^^ 56
  let a57 := a56 *% 115 +% a55 ^^^ 57
  let a58 := a57 *% 117 +% a56 ^^^ 58
  let a59 := a58 *% 119 +% a57 ^^^ 59
  let a60 := a59 *% 121 +% a58 ^^^ 60
  let a61 := a60 *% 123 +% a59 ^^^ 61
  let a62 := a61 *% 125 +% a60 ^^^ 62
  let a63 := a62 *% 127 +% a61 ^^^ 63
  let a64 := a63 *% 129 +% a62 ^^^ 64
  let a65 := a64 *% 131 +% a63 ^^^ 65
  let a66 := a65 *% 133 +% a64 ^^^ 66
  let a67 := a66 *% 135 +% a65 ^^^ 67
  let a68 := a67 *% 137 +% a66 ^^^ 68
  let a69 := a68 *% 139 +% a67 ^^^ 69
  let a70 := a69 *% 141 +% a68 ^^^ 70
  let a71 := a70 *% 143 +% a69 ^^^ 71
  let a72 := a71 *% 145 +% a70 ^^^ 72
  let a73 := a72 *% 147 +% a71 ^^^ 73
  let a74 := a73 *% 149 +% a72 ^^^ 74
  let a75 := a74 *% 151 +% a73 ^^^ 75
  let a76 := a75 *% 153 +% a74 ^^^ 76
  let a77 := a76 *% 155 +% a75 ^^^ 77
  let a78 := a77 *% 157 +% a76 ^^^ 78
  let a79 := a78 *% 159 +% a77 ^^^ 79
  let a80 := a79 *% 161 +% a78 ^^^ 80
  let a81 := a80 *% 163 +% a79 ^^^ 81
  let a82 := a81 *% 165 +% a80 ^^^ 82
  let a83 := a82 *% 167 +% a81 ^^^ 83
  let a84 := a83 *% 169 +% a82 ^^^ 84
  let a85 := a84 *% 171 +% a83 ^^^ 85
  let a86 := a85 *% 173 +% a84 ^^^ 86
  let a87 := a86 *% 175 +% a85 ^^^ 87
  let a88 := a87 *% 177 +% a86 ^^^ 88
  let a89 := a88 *% 179 +% a87 ^^^ 89
  let a90 := a89 *% 181 +% a88 ^^^ 90
  let a91 := a90 *% 183 +% a89 ^^^ 91
  let a92 := a91 *% 185 +% a90 ^^^ 92
  let a93 := a92 *% 187 +% a91 ^^^ 93
  let a94 := a93 *% 189 +% a92 ^^^ 94
  let a95 := a94 *% 191 +% a93 ^^^ 95
  let a96 := a95 *% 193 +% a94 ^^^ 96
  let a97 := a96 *% 195 +% a95 ^^^ 97
  let a98 := a97 *% 197 +% a96 ^^^ 98
  let a99 := a98 *% 199 +% a97 ^^^ 99
  let a100 := a99 *% 201 +% a98 ^^^ 100
  let a101 := a100 *% 203 +% a99 ^^^ 101
  let a102 := a101 *% 205 +% a100 ^^^ 102
  let a103 := a102 *% 207 +% a101 ^^^ 103
  let a104 := a103 *% 209 +% a102 ^^^ 104
  let a105 := a104 *% 211 +% a103 ^^^ 105
  let a106 := a105 *% 213 +% a104 ^^^ 106
  let a107 := a106 *% 215 +% a105 ^^^ 107
  let a108 := a107 *% 217 +% a106 ^^^ 108
  let a109 := a108 *% 219 +% a107 ^^^ 109
  let a110 := a109 *% 221 +% a108 ^^^ 110
  let a111 := a110 *% 223 +% a109 ^^^ 111
  let a112 := a111 *% 225 +% a110 ^^^ 112
  let a113 := a112 *% 227 +% a111 ^^^ 113
  let a114 := a113 *% 229 +% a112 ^^^ 114
  let a115 := a114 *% 231 +% a113 ^^^ 115
  let a116 := a115 *% 233 +% a114 ^^^ 116
  let a117 := a116 *% 235 +% a115 ^^^ 117
  let a118 := a117 *% 237 +% a116 ^^^ 118
  let a119 := a118 *% 239 +% a117 ^^^ 119
  x +% ((a119 *% 2) &&& 1)

/-- A function the program does not call, which the module's unit holds all the same. -/
mp def extra (x : UInt64) : UInt64 := x +% 100

/-- The first element of a slice plus twice the second, a function with a reference parameter. -/
mp def sum2 (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 :=
  s[0] +% s[1] *% 2

section
variable (n : Nat)

/-- Adds the size `n`, a generic function whose instances share one name. -/
mp def addN (x : UInt64) : UInt64 := do
  let mut c := x
  for _ in 0...<n do
    c := c +% 1
  c
end

end Millipede.Tests.Sep.A
