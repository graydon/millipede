module

public import Millipede.Compile.SlotBind
public import Millipede.Compile.Hoist
public import Millipede.Core.Iface

@[expose] public section

/-!
# Functions of a module entered by their convention

A module calls a function of another module knowing only its signature, so the lowering
(`lowerM`) lowers such a call to `callSigCode`, a call of the callee's symbol under its
calling convention whose code never depends on the callee's body. The callee of such a call has
an empty body. In an open run the call runs as the callee's hook, and in the linked program the
call reaches the callee's symbol, so the empty body is never run. `importFn` is that callee as the
function the table form holds for it.

A function of the module that other code calls by signature is entered and returns as its
convention says, which the types give, and adapts inside its own code when its body would choose
otherwise (`Mod.addFn`). A word parameter that the body addresses arrives in a slot and is stored to
the function's own memory at entry (`paramEntry`). A result that the convention returns in words
but the body cannot compute into slots is computed in memory and loaded into the returned slots,
and a result that the convention returns through memory is computed in memory and copied to the
caller's address. A call by signature of a function that the module itself compiles names an empty
callee of the same symbol, and `resolveOwn` sends it to the compiled function instead, so the
table names each function once.
-/

namespace Millipede

namespace Flat

/-- The function of the table form that a call of `tg` with parameters `ps` and result `r` names.
Its body is empty, because an open run runs the call as its hook and the linked program reaches
the callee's symbol. It has the number of its argument words and an own block of no bytes, since the callee owns its frame. -/
def importFn (tg : CallTarget) (ps : List Ty) (r : Ty) : Tab.Fn :=
  ⟨tg.sym, sigFrame tg.conv ps r, .skip, sigRet tg.conv r, (sigOps tg.conv ps).length, 0⟩

/-- What the lowering of a call by signature needs of the convention `c` for parameters `ps` and
result `r`: every parameter's word fits in a scratch slot below `FR`, a word parameter is a
one-word scalar, and a result that comes back in words is slot-resident in at most two words or has
no bytes. This is proof-only evidence. -/
structure _root_.Millipede.SigConv.Fits (c : SigConv) (ps : List Ty) (r : Ty) : Prop where
  /-- every parameter's word passes through a scratch slot below `FR` -/
  slots : REXT + ps.length ≤ FR
  /-- a word parameter is a one-word scalar -/
  words : ∀ j, c.wordParam j = true → (ps.getD j .unit).wordTy = true
  /-- a result in words is slot-resident in at most two words, or has no bytes -/
  ret : c.retPtr = false → refWordRet r = true ∨ r.size = 0

/-! ## A function's own entry and result by its convention -/

/-- The locations of the parameters of a function of the module, number `j` first, from offset
`o`, when the convention passes parameter `j` as a word exactly when `cw j` and the body keeps it in
a frame slot exactly when `bw j`. A word that the body keeps in a slot stays in a slot, a word that
the body addresses lives in the function's own memory at its offset, and any other parameter is the
address of the caller's copy, in a slot. The slots are numbered as `paramLocs` numbers them, so the
last parameter in a slot gets `FR`. -/
def paramLocsSig (cw bw : Nat → Bool) : List Ty → Nat → Nat → List Loc
  | [], _, _ => []
  | t :: ts, o, j =>
    let rest := paramLocsSig cw bw ts (o + if cw j then t.size else 8) (j + 1)
    (if cw j then (if bw j then .slot o (FR + slotsIn rest) 1 else .own o)
      else .aref o (FR + slotsIn rest)) :: rest

/-- The entry code of a function of the module, which moves each parameter from the slot its word
arrives in, `FR` for the last parameter and one more for each earlier one, to its location in
`paramLocsSig`. A word that the body addresses is stored to its offset, and any other word moves
down to its slot. A one-byte word keeps only its low byte, because a C caller may leave the bits above
it unspecified. The last parameter moves first, so no move overwrites a word that has not moved.
The code pays no tick, since the call's tick pays for every parameter word. -/
def paramEntry (cw bw : Nat → Bool) : List Ty → Nat → Nat → Stmt
  | [], _, _ => .skip
  | t :: ts, o, j =>
    let o' := o + if cw j then t.size else 8
    let rest := paramLocsSig cw bw ts o' (j + 1)
    let src := FR + ts.length
    .seq (paramEntry cw bw ts o' (j + 1))
      (if cw j && !bw j then .store (scalarWidth t.size) (.slot BP) (UInt64.ofNat o) (.slot src)
       else if cw j && t.size = 1 then .bin .band (FR + slotsIn rest) (.slot src) (.imm 255)
       else if FR + slotsIn rest = src then .skip else .mov (FR + slotsIn rest) (.slot src))

/-- The frame of a function of the module with convention `c` and body `body`: where its
parameters live, the bytes its parameters take at the start of its own block, its first free frame
slot and its own block's bytes. The parameters' bytes include the saved result address when the
result comes back through memory. This is data. -/
def fnFrameSig (c : SigConv) {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) : CalleeFrame :=
  let locs := paramLocsSig c.wordParam body.wordParam ps 0 0
  let pb := ptrFrame c.wordParam ps 0 + if c.retPtr then 8 else 0
  { paramLocs := locs
    paramBytes := pb
    firstFree := FR + slotsIn locs
    data := pb + r.size + body.ownData }

/-! ## Empty callees -/

/-- The function is the callee that a call by signature hoists, whose body is empty, rather than
a function the module compiled, whose body opens its block. -/
def _root_.Millipede.Flat.Tab.Fn.isImport (fn : Tab.Fn) : Bool := fn.body == .skip && fn.data == 0

end Flat

end Millipede
