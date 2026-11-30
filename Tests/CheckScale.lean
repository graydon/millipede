module

public import Millipede.Meta.MpDef
public import Millipede.Lib.Pool
public import Tests.Core
meta import Millipede.Meta.MpDef
meta import Millipede.Lib.Pool
meta import Tests.Core

@[expose] public section

/-!
# Tests for the cost of the checks on long bodies and deep calls

`mp def` proves that a function passes the borrow and linearity checker by kernel evaluation of
the fast checker `Exp.chk` on the function's own body, and it proves purity, the absence of
partial operations, the extern symbols and `Program.wf` at a call from the callee's theorems, so
no callee body is evaluated again. This suite elaborates a body of 300 statements and a chain of
40 functions, each called by the next, under heartbeat limits that a check evaluated over the
whole state at each statement, or over the whole tree of callees, exceeds. A program whose `step`
is at the end of the chain passes too, which a whole-program check failed at a depth of 19 by
exhausting the recursion bound. The normal form is turned off, so that the limits measure the
checks, and the kernel checks each declaration before the next command, so that the limits count
its work.

The fast checker gives the checker's answer on the Core terms of `Tests.Core`, accepted and
rejected, and `mp def` still rejects a use after a move, a borrow whose lender is used while it
is live, a callee that breaks linearity and a use after `free`, near the start and at the far end
of a long body.
-/

namespace Millipede.Tests.CheckScale

open Millipede Millipede.Lib

set_option mp.autoSafe false
set_option mp.normalForm false
set_option Elab.async false

set_option maxHeartbeats 150000 in
/-- A straight-line body of 300 statements, each binding a new variable from the last one and
the parameter. -/
mp def line (x : UInt64) : UInt64 := do
  let a0 := x +% 1
  let a1 := a0 +% x *% 2
  let a2 := a1 +% x *% 3
  let a3 := a2 +% x *% 4
  let a4 := a3 +% x *% 5
  let a5 := a4 +% x *% 6
  let a6 := a5 +% x *% 7
  let a7 := a6 +% x *% 1
  let a8 := a7 +% x *% 2
  let a9 := a8 +% x *% 3
  let a10 := a9 +% x *% 4
  let a11 := a10 +% x *% 5
  let a12 := a11 +% x *% 6
  let a13 := a12 +% x *% 7
  let a14 := a13 +% x *% 1
  let a15 := a14 +% x *% 2
  let a16 := a15 +% x *% 3
  let a17 := a16 +% x *% 4
  let a18 := a17 +% x *% 5
  let a19 := a18 +% x *% 6
  let a20 := a19 +% x *% 7
  let a21 := a20 +% x *% 1
  let a22 := a21 +% x *% 2
  let a23 := a22 +% x *% 3
  let a24 := a23 +% x *% 4
  let a25 := a24 +% x *% 5
  let a26 := a25 +% x *% 6
  let a27 := a26 +% x *% 7
  let a28 := a27 +% x *% 1
  let a29 := a28 +% x *% 2
  let a30 := a29 +% x *% 3
  let a31 := a30 +% x *% 4
  let a32 := a31 +% x *% 5
  let a33 := a32 +% x *% 6
  let a34 := a33 +% x *% 7
  let a35 := a34 +% x *% 1
  let a36 := a35 +% x *% 2
  let a37 := a36 +% x *% 3
  let a38 := a37 +% x *% 4
  let a39 := a38 +% x *% 5
  let a40 := a39 +% x *% 6
  let a41 := a40 +% x *% 7
  let a42 := a41 +% x *% 1
  let a43 := a42 +% x *% 2
  let a44 := a43 +% x *% 3
  let a45 := a44 +% x *% 4
  let a46 := a45 +% x *% 5
  let a47 := a46 +% x *% 6
  let a48 := a47 +% x *% 7
  let a49 := a48 +% x *% 1
  let a50 := a49 +% x *% 2
  let a51 := a50 +% x *% 3
  let a52 := a51 +% x *% 4
  let a53 := a52 +% x *% 5
  let a54 := a53 +% x *% 6
  let a55 := a54 +% x *% 7
  let a56 := a55 +% x *% 1
  let a57 := a56 +% x *% 2
  let a58 := a57 +% x *% 3
  let a59 := a58 +% x *% 4
  let a60 := a59 +% x *% 5
  let a61 := a60 +% x *% 6
  let a62 := a61 +% x *% 7
  let a63 := a62 +% x *% 1
  let a64 := a63 +% x *% 2
  let a65 := a64 +% x *% 3
  let a66 := a65 +% x *% 4
  let a67 := a66 +% x *% 5
  let a68 := a67 +% x *% 6
  let a69 := a68 +% x *% 7
  let a70 := a69 +% x *% 1
  let a71 := a70 +% x *% 2
  let a72 := a71 +% x *% 3
  let a73 := a72 +% x *% 4
  let a74 := a73 +% x *% 5
  let a75 := a74 +% x *% 6
  let a76 := a75 +% x *% 7
  let a77 := a76 +% x *% 1
  let a78 := a77 +% x *% 2
  let a79 := a78 +% x *% 3
  let a80 := a79 +% x *% 4
  let a81 := a80 +% x *% 5
  let a82 := a81 +% x *% 6
  let a83 := a82 +% x *% 7
  let a84 := a83 +% x *% 1
  let a85 := a84 +% x *% 2
  let a86 := a85 +% x *% 3
  let a87 := a86 +% x *% 4
  let a88 := a87 +% x *% 5
  let a89 := a88 +% x *% 6
  let a90 := a89 +% x *% 7
  let a91 := a90 +% x *% 1
  let a92 := a91 +% x *% 2
  let a93 := a92 +% x *% 3
  let a94 := a93 +% x *% 4
  let a95 := a94 +% x *% 5
  let a96 := a95 +% x *% 6
  let a97 := a96 +% x *% 7
  let a98 := a97 +% x *% 1
  let a99 := a98 +% x *% 2
  let a100 := a99 +% x *% 3
  let a101 := a100 +% x *% 4
  let a102 := a101 +% x *% 5
  let a103 := a102 +% x *% 6
  let a104 := a103 +% x *% 7
  let a105 := a104 +% x *% 1
  let a106 := a105 +% x *% 2
  let a107 := a106 +% x *% 3
  let a108 := a107 +% x *% 4
  let a109 := a108 +% x *% 5
  let a110 := a109 +% x *% 6
  let a111 := a110 +% x *% 7
  let a112 := a111 +% x *% 1
  let a113 := a112 +% x *% 2
  let a114 := a113 +% x *% 3
  let a115 := a114 +% x *% 4
  let a116 := a115 +% x *% 5
  let a117 := a116 +% x *% 6
  let a118 := a117 +% x *% 7
  let a119 := a118 +% x *% 1
  let a120 := a119 +% x *% 2
  let a121 := a120 +% x *% 3
  let a122 := a121 +% x *% 4
  let a123 := a122 +% x *% 5
  let a124 := a123 +% x *% 6
  let a125 := a124 +% x *% 7
  let a126 := a125 +% x *% 1
  let a127 := a126 +% x *% 2
  let a128 := a127 +% x *% 3
  let a129 := a128 +% x *% 4
  let a130 := a129 +% x *% 5
  let a131 := a130 +% x *% 6
  let a132 := a131 +% x *% 7
  let a133 := a132 +% x *% 1
  let a134 := a133 +% x *% 2
  let a135 := a134 +% x *% 3
  let a136 := a135 +% x *% 4
  let a137 := a136 +% x *% 5
  let a138 := a137 +% x *% 6
  let a139 := a138 +% x *% 7
  let a140 := a139 +% x *% 1
  let a141 := a140 +% x *% 2
  let a142 := a141 +% x *% 3
  let a143 := a142 +% x *% 4
  let a144 := a143 +% x *% 5
  let a145 := a144 +% x *% 6
  let a146 := a145 +% x *% 7
  let a147 := a146 +% x *% 1
  let a148 := a147 +% x *% 2
  let a149 := a148 +% x *% 3
  let a150 := a149 +% x *% 4
  let a151 := a150 +% x *% 5
  let a152 := a151 +% x *% 6
  let a153 := a152 +% x *% 7
  let a154 := a153 +% x *% 1
  let a155 := a154 +% x *% 2
  let a156 := a155 +% x *% 3
  let a157 := a156 +% x *% 4
  let a158 := a157 +% x *% 5
  let a159 := a158 +% x *% 6
  let a160 := a159 +% x *% 7
  let a161 := a160 +% x *% 1
  let a162 := a161 +% x *% 2
  let a163 := a162 +% x *% 3
  let a164 := a163 +% x *% 4
  let a165 := a164 +% x *% 5
  let a166 := a165 +% x *% 6
  let a167 := a166 +% x *% 7
  let a168 := a167 +% x *% 1
  let a169 := a168 +% x *% 2
  let a170 := a169 +% x *% 3
  let a171 := a170 +% x *% 4
  let a172 := a171 +% x *% 5
  let a173 := a172 +% x *% 6
  let a174 := a173 +% x *% 7
  let a175 := a174 +% x *% 1
  let a176 := a175 +% x *% 2
  let a177 := a176 +% x *% 3
  let a178 := a177 +% x *% 4
  let a179 := a178 +% x *% 5
  let a180 := a179 +% x *% 6
  let a181 := a180 +% x *% 7
  let a182 := a181 +% x *% 1
  let a183 := a182 +% x *% 2
  let a184 := a183 +% x *% 3
  let a185 := a184 +% x *% 4
  let a186 := a185 +% x *% 5
  let a187 := a186 +% x *% 6
  let a188 := a187 +% x *% 7
  let a189 := a188 +% x *% 1
  let a190 := a189 +% x *% 2
  let a191 := a190 +% x *% 3
  let a192 := a191 +% x *% 4
  let a193 := a192 +% x *% 5
  let a194 := a193 +% x *% 6
  let a195 := a194 +% x *% 7
  let a196 := a195 +% x *% 1
  let a197 := a196 +% x *% 2
  let a198 := a197 +% x *% 3
  let a199 := a198 +% x *% 4
  let a200 := a199 +% x *% 5
  let a201 := a200 +% x *% 6
  let a202 := a201 +% x *% 7
  let a203 := a202 +% x *% 1
  let a204 := a203 +% x *% 2
  let a205 := a204 +% x *% 3
  let a206 := a205 +% x *% 4
  let a207 := a206 +% x *% 5
  let a208 := a207 +% x *% 6
  let a209 := a208 +% x *% 7
  let a210 := a209 +% x *% 1
  let a211 := a210 +% x *% 2
  let a212 := a211 +% x *% 3
  let a213 := a212 +% x *% 4
  let a214 := a213 +% x *% 5
  let a215 := a214 +% x *% 6
  let a216 := a215 +% x *% 7
  let a217 := a216 +% x *% 1
  let a218 := a217 +% x *% 2
  let a219 := a218 +% x *% 3
  let a220 := a219 +% x *% 4
  let a221 := a220 +% x *% 5
  let a222 := a221 +% x *% 6
  let a223 := a222 +% x *% 7
  let a224 := a223 +% x *% 1
  let a225 := a224 +% x *% 2
  let a226 := a225 +% x *% 3
  let a227 := a226 +% x *% 4
  let a228 := a227 +% x *% 5
  let a229 := a228 +% x *% 6
  let a230 := a229 +% x *% 7
  let a231 := a230 +% x *% 1
  let a232 := a231 +% x *% 2
  let a233 := a232 +% x *% 3
  let a234 := a233 +% x *% 4
  let a235 := a234 +% x *% 5
  let a236 := a235 +% x *% 6
  let a237 := a236 +% x *% 7
  let a238 := a237 +% x *% 1
  let a239 := a238 +% x *% 2
  let a240 := a239 +% x *% 3
  let a241 := a240 +% x *% 4
  let a242 := a241 +% x *% 5
  let a243 := a242 +% x *% 6
  let a244 := a243 +% x *% 7
  let a245 := a244 +% x *% 1
  let a246 := a245 +% x *% 2
  let a247 := a246 +% x *% 3
  let a248 := a247 +% x *% 4
  let a249 := a248 +% x *% 5
  let a250 := a249 +% x *% 6
  let a251 := a250 +% x *% 7
  let a252 := a251 +% x *% 1
  let a253 := a252 +% x *% 2
  let a254 := a253 +% x *% 3
  let a255 := a254 +% x *% 4
  let a256 := a255 +% x *% 5
  let a257 := a256 +% x *% 6
  let a258 := a257 +% x *% 7
  let a259 := a258 +% x *% 1
  let a260 := a259 +% x *% 2
  let a261 := a260 +% x *% 3
  let a262 := a261 +% x *% 4
  let a263 := a262 +% x *% 5
  let a264 := a263 +% x *% 6
  let a265 := a264 +% x *% 7
  let a266 := a265 +% x *% 1
  let a267 := a266 +% x *% 2
  let a268 := a267 +% x *% 3
  let a269 := a268 +% x *% 4
  let a270 := a269 +% x *% 5
  let a271 := a270 +% x *% 6
  let a272 := a271 +% x *% 7
  let a273 := a272 +% x *% 1
  let a274 := a273 +% x *% 2
  let a275 := a274 +% x *% 3
  let a276 := a275 +% x *% 4
  let a277 := a276 +% x *% 5
  let a278 := a277 +% x *% 6
  let a279 := a278 +% x *% 7
  let a280 := a279 +% x *% 1
  let a281 := a280 +% x *% 2
  let a282 := a281 +% x *% 3
  let a283 := a282 +% x *% 4
  let a284 := a283 +% x *% 5
  let a285 := a284 +% x *% 6
  let a286 := a285 +% x *% 7
  let a287 := a286 +% x *% 1
  let a288 := a287 +% x *% 2
  let a289 := a288 +% x *% 3
  let a290 := a289 +% x *% 4
  let a291 := a290 +% x *% 5
  let a292 := a291 +% x *% 6
  let a293 := a292 +% x *% 7
  let a294 := a293 +% x *% 1
  let a295 := a294 +% x *% 2
  let a296 := a295 +% x *% 3
  let a297 := a296 +% x *% 4
  let a298 := a297 +% x *% 5
  let a299 := a298 +% x *% 6
  a299

/-- The bottom of a chain of 40 functions, each calling the one before it. -/
mp def c0 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := a *% 3
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c1 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c0 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c2 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c1 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c3 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c2 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c4 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c3 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c5 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c4 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c6 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c5 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c7 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c6 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c8 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c7 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c9 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c8 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c10 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c9 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c11 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c10 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c12 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c11 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c13 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c12 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c14 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c13 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c15 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c14 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c16 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c15 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c17 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c16 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c18 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c17 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c19 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c18 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c20 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c19 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c21 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c20 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c22 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c21 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c23 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c22 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c24 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c23 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c25 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c24 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c26 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c25 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c27 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c26 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c28 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c27 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c29 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c28 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c30 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c29 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c31 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c30 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c32 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c31 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c33 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c32 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c34 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c33 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c35 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c34 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c36 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c35 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c37 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c36 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c38 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c37 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c39 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c38 a
  let c := b ^^^ a
  c +% 7
set_option maxHeartbeats 1000 in
mp def c40 (x : UInt64) : UInt64 := do
  let a := x +% 1
  let b := c39 a
  let c := b ^^^ a
  c +% 7

/-- The same chain through `&mut` parameters, each function under a limit of 1200 heartbeats. -/
mp def r0 (p : &mut UInt64) (x : UInt64) : Unit := do
  p := p +% x
set_option maxHeartbeats 1200 in
mp def r1 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r0 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r2 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r1 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r3 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r2 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r4 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r3 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r5 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r4 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r6 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r5 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r7 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r6 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r8 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r7 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r9 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r8 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r10 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r9 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r11 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r10 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r12 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r11 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r13 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r12 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r14 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r13 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r15 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r14 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r16 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r15 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r17 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r16 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r18 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r17 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r19 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r18 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r20 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r19 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r21 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r20 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r22 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r21 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r23 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r22 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r24 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r23 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r25 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r24 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r26 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r25 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r27 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r26 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r28 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r27 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r29 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r28 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r30 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r29 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r31 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r30 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r32 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r31 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r33 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r32 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r34 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r33 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r35 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r34 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r36 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r35 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r37 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r36 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r38 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r37 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r39 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r38 (&mut p) a
  p := p ^^^ a
set_option maxHeartbeats 1200 in
mp def r40 (p : &mut UInt64) (x : UInt64) : Unit := do
  let a := x +% 1
  r39 (&mut p) a
  p := p ^^^ a

mp def pinit : UInt64 := 0
mp def pstep (s : &mut UInt64) : Unit := do
  r40 (&mut s) 1
-- The program's library of 41 functions is built and compiled for the frontend within the limit.
set_option maxHeartbeats 1500 in
/-- A program whose `step` calls the end of the chain. -/
mp program chainProg (root : UInt64) init pinit step pstep

/-- A struct with a linear field. -/
structure Holder where
  r : Except UInt64 UInt64
  n : UInt64
deriving Data

-- A use after a move at the end of a body of 300 statements.
/-- error: use of `h` after it was moved (a linear value is used once) -/
#guard_msgs in
mp def farMoved (x : UInt64) (h : Holder) : Holder := do
  let a0 := x +% 1
  let a1 := a0 +% x *% 2
  let a2 := a1 +% x *% 3
  let a3 := a2 +% x *% 4
  let a4 := a3 +% x *% 5
  let a5 := a4 +% x *% 6
  let a6 := a5 +% x *% 7
  let a7 := a6 +% x *% 1
  let a8 := a7 +% x *% 2
  let a9 := a8 +% x *% 3
  let a10 := a9 +% x *% 4
  let a11 := a10 +% x *% 5
  let a12 := a11 +% x *% 6
  let a13 := a12 +% x *% 7
  let a14 := a13 +% x *% 1
  let a15 := a14 +% x *% 2
  let a16 := a15 +% x *% 3
  let a17 := a16 +% x *% 4
  let a18 := a17 +% x *% 5
  let a19 := a18 +% x *% 6
  let a20 := a19 +% x *% 7
  let a21 := a20 +% x *% 1
  let a22 := a21 +% x *% 2
  let a23 := a22 +% x *% 3
  let a24 := a23 +% x *% 4
  let a25 := a24 +% x *% 5
  let a26 := a25 +% x *% 6
  let a27 := a26 +% x *% 7
  let a28 := a27 +% x *% 1
  let a29 := a28 +% x *% 2
  let a30 := a29 +% x *% 3
  let a31 := a30 +% x *% 4
  let a32 := a31 +% x *% 5
  let a33 := a32 +% x *% 6
  let a34 := a33 +% x *% 7
  let a35 := a34 +% x *% 1
  let a36 := a35 +% x *% 2
  let a37 := a36 +% x *% 3
  let a38 := a37 +% x *% 4
  let a39 := a38 +% x *% 5
  let a40 := a39 +% x *% 6
  let a41 := a40 +% x *% 7
  let a42 := a41 +% x *% 1
  let a43 := a42 +% x *% 2
  let a44 := a43 +% x *% 3
  let a45 := a44 +% x *% 4
  let a46 := a45 +% x *% 5
  let a47 := a46 +% x *% 6
  let a48 := a47 +% x *% 7
  let a49 := a48 +% x *% 1
  let a50 := a49 +% x *% 2
  let a51 := a50 +% x *% 3
  let a52 := a51 +% x *% 4
  let a53 := a52 +% x *% 5
  let a54 := a53 +% x *% 6
  let a55 := a54 +% x *% 7
  let a56 := a55 +% x *% 1
  let a57 := a56 +% x *% 2
  let a58 := a57 +% x *% 3
  let a59 := a58 +% x *% 4
  let a60 := a59 +% x *% 5
  let a61 := a60 +% x *% 6
  let a62 := a61 +% x *% 7
  let a63 := a62 +% x *% 1
  let a64 := a63 +% x *% 2
  let a65 := a64 +% x *% 3
  let a66 := a65 +% x *% 4
  let a67 := a66 +% x *% 5
  let a68 := a67 +% x *% 6
  let a69 := a68 +% x *% 7
  let a70 := a69 +% x *% 1
  let a71 := a70 +% x *% 2
  let a72 := a71 +% x *% 3
  let a73 := a72 +% x *% 4
  let a74 := a73 +% x *% 5
  let a75 := a74 +% x *% 6
  let a76 := a75 +% x *% 7
  let a77 := a76 +% x *% 1
  let a78 := a77 +% x *% 2
  let a79 := a78 +% x *% 3
  let a80 := a79 +% x *% 4
  let a81 := a80 +% x *% 5
  let a82 := a81 +% x *% 6
  let a83 := a82 +% x *% 7
  let a84 := a83 +% x *% 1
  let a85 := a84 +% x *% 2
  let a86 := a85 +% x *% 3
  let a87 := a86 +% x *% 4
  let a88 := a87 +% x *% 5
  let a89 := a88 +% x *% 6
  let a90 := a89 +% x *% 7
  let a91 := a90 +% x *% 1
  let a92 := a91 +% x *% 2
  let a93 := a92 +% x *% 3
  let a94 := a93 +% x *% 4
  let a95 := a94 +% x *% 5
  let a96 := a95 +% x *% 6
  let a97 := a96 +% x *% 7
  let a98 := a97 +% x *% 1
  let a99 := a98 +% x *% 2
  let a100 := a99 +% x *% 3
  let a101 := a100 +% x *% 4
  let a102 := a101 +% x *% 5
  let a103 := a102 +% x *% 6
  let a104 := a103 +% x *% 7
  let a105 := a104 +% x *% 1
  let a106 := a105 +% x *% 2
  let a107 := a106 +% x *% 3
  let a108 := a107 +% x *% 4
  let a109 := a108 +% x *% 5
  let a110 := a109 +% x *% 6
  let a111 := a110 +% x *% 7
  let a112 := a111 +% x *% 1
  let a113 := a112 +% x *% 2
  let a114 := a113 +% x *% 3
  let a115 := a114 +% x *% 4
  let a116 := a115 +% x *% 5
  let a117 := a116 +% x *% 6
  let a118 := a117 +% x *% 7
  let a119 := a118 +% x *% 1
  let a120 := a119 +% x *% 2
  let a121 := a120 +% x *% 3
  let a122 := a121 +% x *% 4
  let a123 := a122 +% x *% 5
  let a124 := a123 +% x *% 6
  let a125 := a124 +% x *% 7
  let a126 := a125 +% x *% 1
  let a127 := a126 +% x *% 2
  let a128 := a127 +% x *% 3
  let a129 := a128 +% x *% 4
  let a130 := a129 +% x *% 5
  let a131 := a130 +% x *% 6
  let a132 := a131 +% x *% 7
  let a133 := a132 +% x *% 1
  let a134 := a133 +% x *% 2
  let a135 := a134 +% x *% 3
  let a136 := a135 +% x *% 4
  let a137 := a136 +% x *% 5
  let a138 := a137 +% x *% 6
  let a139 := a138 +% x *% 7
  let a140 := a139 +% x *% 1
  let a141 := a140 +% x *% 2
  let a142 := a141 +% x *% 3
  let a143 := a142 +% x *% 4
  let a144 := a143 +% x *% 5
  let a145 := a144 +% x *% 6
  let a146 := a145 +% x *% 7
  let a147 := a146 +% x *% 1
  let a148 := a147 +% x *% 2
  let a149 := a148 +% x *% 3
  let a150 := a149 +% x *% 4
  let a151 := a150 +% x *% 5
  let a152 := a151 +% x *% 6
  let a153 := a152 +% x *% 7
  let a154 := a153 +% x *% 1
  let a155 := a154 +% x *% 2
  let a156 := a155 +% x *% 3
  let a157 := a156 +% x *% 4
  let a158 := a157 +% x *% 5
  let a159 := a158 +% x *% 6
  let a160 := a159 +% x *% 7
  let a161 := a160 +% x *% 1
  let a162 := a161 +% x *% 2
  let a163 := a162 +% x *% 3
  let a164 := a163 +% x *% 4
  let a165 := a164 +% x *% 5
  let a166 := a165 +% x *% 6
  let a167 := a166 +% x *% 7
  let a168 := a167 +% x *% 1
  let a169 := a168 +% x *% 2
  let a170 := a169 +% x *% 3
  let a171 := a170 +% x *% 4
  let a172 := a171 +% x *% 5
  let a173 := a172 +% x *% 6
  let a174 := a173 +% x *% 7
  let a175 := a174 +% x *% 1
  let a176 := a175 +% x *% 2
  let a177 := a176 +% x *% 3
  let a178 := a177 +% x *% 4
  let a179 := a178 +% x *% 5
  let a180 := a179 +% x *% 6
  let a181 := a180 +% x *% 7
  let a182 := a181 +% x *% 1
  let a183 := a182 +% x *% 2
  let a184 := a183 +% x *% 3
  let a185 := a184 +% x *% 4
  let a186 := a185 +% x *% 5
  let a187 := a186 +% x *% 6
  let a188 := a187 +% x *% 7
  let a189 := a188 +% x *% 1
  let a190 := a189 +% x *% 2
  let a191 := a190 +% x *% 3
  let a192 := a191 +% x *% 4
  let a193 := a192 +% x *% 5
  let a194 := a193 +% x *% 6
  let a195 := a194 +% x *% 7
  let a196 := a195 +% x *% 1
  let a197 := a196 +% x *% 2
  let a198 := a197 +% x *% 3
  let a199 := a198 +% x *% 4
  let a200 := a199 +% x *% 5
  let a201 := a200 +% x *% 6
  let a202 := a201 +% x *% 7
  let a203 := a202 +% x *% 1
  let a204 := a203 +% x *% 2
  let a205 := a204 +% x *% 3
  let a206 := a205 +% x *% 4
  let a207 := a206 +% x *% 5
  let a208 := a207 +% x *% 6
  let a209 := a208 +% x *% 7
  let a210 := a209 +% x *% 1
  let a211 := a210 +% x *% 2
  let a212 := a211 +% x *% 3
  let a213 := a212 +% x *% 4
  let a214 := a213 +% x *% 5
  let a215 := a214 +% x *% 6
  let a216 := a215 +% x *% 7
  let a217 := a216 +% x *% 1
  let a218 := a217 +% x *% 2
  let a219 := a218 +% x *% 3
  let a220 := a219 +% x *% 4
  let a221 := a220 +% x *% 5
  let a222 := a221 +% x *% 6
  let a223 := a222 +% x *% 7
  let a224 := a223 +% x *% 1
  let a225 := a224 +% x *% 2
  let a226 := a225 +% x *% 3
  let a227 := a226 +% x *% 4
  let a228 := a227 +% x *% 5
  let a229 := a228 +% x *% 6
  let a230 := a229 +% x *% 7
  let a231 := a230 +% x *% 1
  let a232 := a231 +% x *% 2
  let a233 := a232 +% x *% 3
  let a234 := a233 +% x *% 4
  let a235 := a234 +% x *% 5
  let a236 := a235 +% x *% 6
  let a237 := a236 +% x *% 7
  let a238 := a237 +% x *% 1
  let a239 := a238 +% x *% 2
  let a240 := a239 +% x *% 3
  let a241 := a240 +% x *% 4
  let a242 := a241 +% x *% 5
  let a243 := a242 +% x *% 6
  let a244 := a243 +% x *% 7
  let a245 := a244 +% x *% 1
  let a246 := a245 +% x *% 2
  let a247 := a246 +% x *% 3
  let a248 := a247 +% x *% 4
  let a249 := a248 +% x *% 5
  let a250 := a249 +% x *% 6
  let a251 := a250 +% x *% 7
  let a252 := a251 +% x *% 1
  let a253 := a252 +% x *% 2
  let a254 := a253 +% x *% 3
  let a255 := a254 +% x *% 4
  let a256 := a255 +% x *% 5
  let a257 := a256 +% x *% 6
  let a258 := a257 +% x *% 7
  let a259 := a258 +% x *% 1
  let a260 := a259 +% x *% 2
  let a261 := a260 +% x *% 3
  let a262 := a261 +% x *% 4
  let a263 := a262 +% x *% 5
  let a264 := a263 +% x *% 6
  let a265 := a264 +% x *% 7
  let a266 := a265 +% x *% 1
  let a267 := a266 +% x *% 2
  let a268 := a267 +% x *% 3
  let a269 := a268 +% x *% 4
  let a270 := a269 +% x *% 5
  let a271 := a270 +% x *% 6
  let a272 := a271 +% x *% 7
  let a273 := a272 +% x *% 1
  let a274 := a273 +% x *% 2
  let a275 := a274 +% x *% 3
  let a276 := a275 +% x *% 4
  let a277 := a276 +% x *% 5
  let a278 := a277 +% x *% 6
  let a279 := a278 +% x *% 7
  let a280 := a279 +% x *% 1
  let a281 := a280 +% x *% 2
  let a282 := a281 +% x *% 3
  let a283 := a282 +% x *% 4
  let a284 := a283 +% x *% 5
  let a285 := a284 +% x *% 6
  let a286 := a285 +% x *% 7
  let a287 := a286 +% x *% 1
  let a288 := a287 +% x *% 2
  let a289 := a288 +% x *% 3
  let a290 := a289 +% x *% 4
  let a291 := a290 +% x *% 5
  let a292 := a291 +% x *% 6
  let a293 := a292 +% x *% 7
  let a294 := a293 +% x *% 1
  let a295 := a294 +% x *% 2
  let a296 := a295 +% x *% 3
  let a297 := a296 +% x *% 4
  let a298 := a297 +% x *% 5
  let a299 := a298 +% x *% 6
  let g := h
  let n := h.n +% a299
  g

-- A lender used while its borrow is live, at the end of a body of 300 statements.
/-- error: `a` is used here while an overlapping place is borrowed with `&mut` by `r`; while `r` is live, no overlapping place may be used except through `r` -/
#guard_msgs in
mp def farLender (x : UInt64) (a0 : Arr UInt64 4) : Arr UInt64 4 := do
  let mut a := a0
  let b0 := x +% 1
  let b1 := b0 +% x *% 2
  let b2 := b1 +% x *% 3
  let b3 := b2 +% x *% 4
  let b4 := b3 +% x *% 5
  let b5 := b4 +% x *% 6
  let b6 := b5 +% x *% 7
  let b7 := b6 +% x *% 1
  let b8 := b7 +% x *% 2
  let b9 := b8 +% x *% 3
  let b10 := b9 +% x *% 4
  let b11 := b10 +% x *% 5
  let b12 := b11 +% x *% 6
  let b13 := b12 +% x *% 7
  let b14 := b13 +% x *% 1
  let b15 := b14 +% x *% 2
  let b16 := b15 +% x *% 3
  let b17 := b16 +% x *% 4
  let b18 := b17 +% x *% 5
  let b19 := b18 +% x *% 6
  let b20 := b19 +% x *% 7
  let b21 := b20 +% x *% 1
  let b22 := b21 +% x *% 2
  let b23 := b22 +% x *% 3
  let b24 := b23 +% x *% 4
  let b25 := b24 +% x *% 5
  let b26 := b25 +% x *% 6
  let b27 := b26 +% x *% 7
  let b28 := b27 +% x *% 1
  let b29 := b28 +% x *% 2
  let b30 := b29 +% x *% 3
  let b31 := b30 +% x *% 4
  let b32 := b31 +% x *% 5
  let b33 := b32 +% x *% 6
  let b34 := b33 +% x *% 7
  let b35 := b34 +% x *% 1
  let b36 := b35 +% x *% 2
  let b37 := b36 +% x *% 3
  let b38 := b37 +% x *% 4
  let b39 := b38 +% x *% 5
  let b40 := b39 +% x *% 6
  let b41 := b40 +% x *% 7
  let b42 := b41 +% x *% 1
  let b43 := b42 +% x *% 2
  let b44 := b43 +% x *% 3
  let b45 := b44 +% x *% 4
  let b46 := b45 +% x *% 5
  let b47 := b46 +% x *% 6
  let b48 := b47 +% x *% 7
  let b49 := b48 +% x *% 1
  let b50 := b49 +% x *% 2
  let b51 := b50 +% x *% 3
  let b52 := b51 +% x *% 4
  let b53 := b52 +% x *% 5
  let b54 := b53 +% x *% 6
  let b55 := b54 +% x *% 7
  let b56 := b55 +% x *% 1
  let b57 := b56 +% x *% 2
  let b58 := b57 +% x *% 3
  let b59 := b58 +% x *% 4
  let b60 := b59 +% x *% 5
  let b61 := b60 +% x *% 6
  let b62 := b61 +% x *% 7
  let b63 := b62 +% x *% 1
  let b64 := b63 +% x *% 2
  let b65 := b64 +% x *% 3
  let b66 := b65 +% x *% 4
  let b67 := b66 +% x *% 5
  let b68 := b67 +% x *% 6
  let b69 := b68 +% x *% 7
  let b70 := b69 +% x *% 1
  let b71 := b70 +% x *% 2
  let b72 := b71 +% x *% 3
  let b73 := b72 +% x *% 4
  let b74 := b73 +% x *% 5
  let b75 := b74 +% x *% 6
  let b76 := b75 +% x *% 7
  let b77 := b76 +% x *% 1
  let b78 := b77 +% x *% 2
  let b79 := b78 +% x *% 3
  let b80 := b79 +% x *% 4
  let b81 := b80 +% x *% 5
  let b82 := b81 +% x *% 6
  let b83 := b82 +% x *% 7
  let b84 := b83 +% x *% 1
  let b85 := b84 +% x *% 2
  let b86 := b85 +% x *% 3
  let b87 := b86 +% x *% 4
  let b88 := b87 +% x *% 5
  let b89 := b88 +% x *% 6
  let b90 := b89 +% x *% 7
  let b91 := b90 +% x *% 1
  let b92 := b91 +% x *% 2
  let b93 := b92 +% x *% 3
  let b94 := b93 +% x *% 4
  let b95 := b94 +% x *% 5
  let b96 := b95 +% x *% 6
  let b97 := b96 +% x *% 7
  let b98 := b97 +% x *% 1
  let b99 := b98 +% x *% 2
  let b100 := b99 +% x *% 3
  let b101 := b100 +% x *% 4
  let b102 := b101 +% x *% 5
  let b103 := b102 +% x *% 6
  let b104 := b103 +% x *% 7
  let b105 := b104 +% x *% 1
  let b106 := b105 +% x *% 2
  let b107 := b106 +% x *% 3
  let b108 := b107 +% x *% 4
  let b109 := b108 +% x *% 5
  let b110 := b109 +% x *% 6
  let b111 := b110 +% x *% 7
  let b112 := b111 +% x *% 1
  let b113 := b112 +% x *% 2
  let b114 := b113 +% x *% 3
  let b115 := b114 +% x *% 4
  let b116 := b115 +% x *% 5
  let b117 := b116 +% x *% 6
  let b118 := b117 +% x *% 7
  let b119 := b118 +% x *% 1
  let b120 := b119 +% x *% 2
  let b121 := b120 +% x *% 3
  let b122 := b121 +% x *% 4
  let b123 := b122 +% x *% 5
  let b124 := b123 +% x *% 6
  let b125 := b124 +% x *% 7
  let b126 := b125 +% x *% 1
  let b127 := b126 +% x *% 2
  let b128 := b127 +% x *% 3
  let b129 := b128 +% x *% 4
  let b130 := b129 +% x *% 5
  let b131 := b130 +% x *% 6
  let b132 := b131 +% x *% 7
  let b133 := b132 +% x *% 1
  let b134 := b133 +% x *% 2
  let b135 := b134 +% x *% 3
  let b136 := b135 +% x *% 4
  let b137 := b136 +% x *% 5
  let b138 := b137 +% x *% 6
  let b139 := b138 +% x *% 7
  let b140 := b139 +% x *% 1
  let b141 := b140 +% x *% 2
  let b142 := b141 +% x *% 3
  let b143 := b142 +% x *% 4
  let b144 := b143 +% x *% 5
  let b145 := b144 +% x *% 6
  let b146 := b145 +% x *% 7
  let b147 := b146 +% x *% 1
  let b148 := b147 +% x *% 2
  let b149 := b148 +% x *% 3
  let b150 := b149 +% x *% 4
  let b151 := b150 +% x *% 5
  let b152 := b151 +% x *% 6
  let b153 := b152 +% x *% 7
  let b154 := b153 +% x *% 1
  let b155 := b154 +% x *% 2
  let b156 := b155 +% x *% 3
  let b157 := b156 +% x *% 4
  let b158 := b157 +% x *% 5
  let b159 := b158 +% x *% 6
  let b160 := b159 +% x *% 7
  let b161 := b160 +% x *% 1
  let b162 := b161 +% x *% 2
  let b163 := b162 +% x *% 3
  let b164 := b163 +% x *% 4
  let b165 := b164 +% x *% 5
  let b166 := b165 +% x *% 6
  let b167 := b166 +% x *% 7
  let b168 := b167 +% x *% 1
  let b169 := b168 +% x *% 2
  let b170 := b169 +% x *% 3
  let b171 := b170 +% x *% 4
  let b172 := b171 +% x *% 5
  let b173 := b172 +% x *% 6
  let b174 := b173 +% x *% 7
  let b175 := b174 +% x *% 1
  let b176 := b175 +% x *% 2
  let b177 := b176 +% x *% 3
  let b178 := b177 +% x *% 4
  let b179 := b178 +% x *% 5
  let b180 := b179 +% x *% 6
  let b181 := b180 +% x *% 7
  let b182 := b181 +% x *% 1
  let b183 := b182 +% x *% 2
  let b184 := b183 +% x *% 3
  let b185 := b184 +% x *% 4
  let b186 := b185 +% x *% 5
  let b187 := b186 +% x *% 6
  let b188 := b187 +% x *% 7
  let b189 := b188 +% x *% 1
  let b190 := b189 +% x *% 2
  let b191 := b190 +% x *% 3
  let b192 := b191 +% x *% 4
  let b193 := b192 +% x *% 5
  let b194 := b193 +% x *% 6
  let b195 := b194 +% x *% 7
  let b196 := b195 +% x *% 1
  let b197 := b196 +% x *% 2
  let b198 := b197 +% x *% 3
  let b199 := b198 +% x *% 4
  let b200 := b199 +% x *% 5
  let b201 := b200 +% x *% 6
  let b202 := b201 +% x *% 7
  let b203 := b202 +% x *% 1
  let b204 := b203 +% x *% 2
  let b205 := b204 +% x *% 3
  let b206 := b205 +% x *% 4
  let b207 := b206 +% x *% 5
  let b208 := b207 +% x *% 6
  let b209 := b208 +% x *% 7
  let b210 := b209 +% x *% 1
  let b211 := b210 +% x *% 2
  let b212 := b211 +% x *% 3
  let b213 := b212 +% x *% 4
  let b214 := b213 +% x *% 5
  let b215 := b214 +% x *% 6
  let b216 := b215 +% x *% 7
  let b217 := b216 +% x *% 1
  let b218 := b217 +% x *% 2
  let b219 := b218 +% x *% 3
  let b220 := b219 +% x *% 4
  let b221 := b220 +% x *% 5
  let b222 := b221 +% x *% 6
  let b223 := b222 +% x *% 7
  let b224 := b223 +% x *% 1
  let b225 := b224 +% x *% 2
  let b226 := b225 +% x *% 3
  let b227 := b226 +% x *% 4
  let b228 := b227 +% x *% 5
  let b229 := b228 +% x *% 6
  let b230 := b229 +% x *% 7
  let b231 := b230 +% x *% 1
  let b232 := b231 +% x *% 2
  let b233 := b232 +% x *% 3
  let b234 := b233 +% x *% 4
  let b235 := b234 +% x *% 5
  let b236 := b235 +% x *% 6
  let b237 := b236 +% x *% 7
  let b238 := b237 +% x *% 1
  let b239 := b238 +% x *% 2
  let b240 := b239 +% x *% 3
  let b241 := b240 +% x *% 4
  let b242 := b241 +% x *% 5
  let b243 := b242 +% x *% 6
  let b244 := b243 +% x *% 7
  let b245 := b244 +% x *% 1
  let b246 := b245 +% x *% 2
  let b247 := b246 +% x *% 3
  let b248 := b247 +% x *% 4
  let b249 := b248 +% x *% 5
  let b250 := b249 +% x *% 6
  let b251 := b250 +% x *% 7
  let b252 := b251 +% x *% 1
  let b253 := b252 +% x *% 2
  let b254 := b253 +% x *% 3
  let b255 := b254 +% x *% 4
  let b256 := b255 +% x *% 5
  let b257 := b256 +% x *% 6
  let b258 := b257 +% x *% 7
  let b259 := b258 +% x *% 1
  let b260 := b259 +% x *% 2
  let b261 := b260 +% x *% 3
  let b262 := b261 +% x *% 4
  let b263 := b262 +% x *% 5
  let b264 := b263 +% x *% 6
  let b265 := b264 +% x *% 7
  let b266 := b265 +% x *% 1
  let b267 := b266 +% x *% 2
  let b268 := b267 +% x *% 3
  let b269 := b268 +% x *% 4
  let b270 := b269 +% x *% 5
  let b271 := b270 +% x *% 6
  let b272 := b271 +% x *% 7
  let b273 := b272 +% x *% 1
  let b274 := b273 +% x *% 2
  let b275 := b274 +% x *% 3
  let b276 := b275 +% x *% 4
  let b277 := b276 +% x *% 5
  let b278 := b277 +% x *% 6
  let b279 := b278 +% x *% 7
  let b280 := b279 +% x *% 1
  let b281 := b280 +% x *% 2
  let b282 := b281 +% x *% 3
  let b283 := b282 +% x *% 4
  let b284 := b283 +% x *% 5
  let b285 := b284 +% x *% 6
  let b286 := b285 +% x *% 7
  let b287 := b286 +% x *% 1
  let b288 := b287 +% x *% 2
  let b289 := b288 +% x *% 3
  let b290 := b289 +% x *% 4
  let b291 := b290 +% x *% 5
  let b292 := b291 +% x *% 6
  let b293 := b292 +% x *% 7
  let b294 := b293 +% x *% 1
  let b295 := b294 +% x *% 2
  let b296 := b295 +% x *% 3
  let b297 := b296 +% x *% 4
  let b298 := b297 +% x *% 5
  let b299 := b298 +% x *% 6
  let r := &mut a[1...<3]
  r[0] := b299
  a


-- The proofs at a call cite the callee's theorems instead of evaluating its body.
open Lean in
run_cmd do
  let uses (n c : Name) : Elab.Command.CommandElabM Bool := do
    let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true))
      | throwError "no {n}"
    return v.getUsedConstants.contains c
  for (n, c) in [(``c40.wf, ``c39.wf), (``c40.total, ``c39.total),
      (``c40.syms, ``c39.syms), (``r40.wf, ``r39.wf), (``chainProg.wf_eq, ``pstep.wf)] do
    unless ← uses n c do throwError "`{n}` does not cite `{c}`"

/-! ## The fast checker on hand-written Core terms

Each term of `Tests.Core` is accepted or rejected by the fast checker as by the checker. -/

section
open Millipede.Tests.Core

example : checkedDiv.fn.body.chkBody (St.ofCtx [.u64, .u64]) = true := by decide
example : useDiv.chkWf = true := by decide
example : dropResult.chkWf = false := by decide
example : dupResult.chkWf = false := by decide
example : branchResult.chkWf = false := by decide
example : branchResultOk.chkWf = true := by decide
example : loopResult.chkWf = false := by decide
example : dropParam.body.chkBody (St.ofCtx [R]) = false := by decide
example : useBump.chkWf = true := by decide
example : bumpX.body.chkBody (fRef [PT] [.mut] [false]) = true := by decide
example : (sumArr 4).chkWf = true := by decide
example : slotsDemo.chkWf = true := by decide
example : takeDrop.chkWf = false := by decide
example : takeUse.chkWf = true := by decide
example : sliceDemo.chkWf = true := by decide
example : sliceOut.chkWf = true := by decide
example : slicePut.chkWf = false := by decide
example : sliceAssignOk.chkWf = true := by decide
example : sliceAssign.chkWf = false := by decide
example : slotsAssign.chkWf = true := by decide
example : useFill0.chkWf = true := by decide
example : twoSlices.chkWf = false := by decide
example : twoArrays.chkWf = true := by decide
example : runCmd.chkWf = true := by decide
example : swapFields.chkWf = true := by decide
example : swapSame.chkWf = false := by decide
example : addFields.chkWf = true := by decide
example : addSame.chkWf = false := by decide
example : mutAndShr.chkWf = false := by decide
example : swapElems.chkWf = false := by decide
example : swapPair2.chkWf = true := by decide
example : mutThenRead.chkWf = false := by decide
example : mutThenReadRef.chkWf = true := by decide
example : shrShr.chkWf = true := by decide
example : shrWrite.chkWf = false := by decide
example : moveBorrowed.chkWf = false := by decide
example : readLinear.chkWf = false := by decide
example : moveLinear.chkWf = true := by decide
example : assignInBlock.chkWf = false := by decide
example : assignStmt.chkWf = true := by decide

-- An accepted term passes the checker, by `Exp.wf_of_chk` and the callee at its one site.
example : useDiv.wf = true :=
  useDiv.wf_of_chk (by decide) ⟨(by decide : checkedDiv.fn.wf = true), trivial⟩

end

/-! ## Rejections

`mp def` rejects a use after a move, a lender used while its borrow is live, a callee that breaks
linearity and a use after `free`, at the start of a body, inside a callee and at the far end of a
long body. -/

/-- error: use of `h` after it was moved (a linear value is used once) -/
#guard_msgs in
mp def moved (h : Holder) : Holder :=
  let g := h
  let n := h.n
  g

/-- error: `a` is used here while an overlapping place is borrowed with `&mut` by `r`; while `r` is live, no overlapping place may be used except through `r` -/
#guard_msgs in
mp def lenderUsed (a0 : Arr UInt64 4) : Arr UInt64 4 := do
  let mut a := a0
  let r := &mut a[1...<3]
  r[0] := 9
  a

/-- Consumes a `Result`. -/
mp def consume (r : Result UInt64 UInt64) : UInt64 :=
  match r with
  | ok v => v
  | err e => e

/-- error: use of `r` after it was moved (a linear value is used once) -/
#guard_msgs in
mp def dupCallee (r : Result UInt64 UInt64) : UInt64 := consume r +% consume r

/-- error: `dupCallee` was not defined because of the error above (at its `mp def`) -/
#guard_msgs in
mp def callsDup (r : Result UInt64 UInt64) : UInt64 := dupCallee r

/-- error: use of `k` after it was moved (a linear value is used once) -/
#guard_msgs in
mp def useAfterFree (p : &mut Pool8) (k : Pool8.Key) requires p.Inv : UInt64 :=
  let a := Pool8.free (&mut p) k
  Pool8.get (&p) (&k)

end Millipede.Tests.CheckScale
