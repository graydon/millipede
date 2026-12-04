module

public import Millipede.Compile.LowerTab
public import Millipede.Core.Iface

@[expose] public section

/-!
# Lowering a call by signature

A module calls a function of another module knowing only its signature, so the code of such a
call is a function of the callee's parameter and result types and its calling convention
(`SigConv`), and never of its body. `callSigCode` gives that code in the Flat form, and
`lowerCallSig` hoists it into the table form, as the lowering of a C extern call does.

A call passes each parameter that the convention marks as a word by value, in the scratch slot
`REXT + j` of parameter `j`, and passes any other parameter as the address of a copy that the
caller makes at its watermark. The call's argument words are the fixed slots, which are zero, then
the result address when the result comes back through memory, then each parameter's word, the last
parameter's first. A result in words lands in the destination slots, or in the scratch slots from
`REXT` from which it is stored at the destination. A result in memory is written by the callee at
the address the caller passes, which is the destination, or a temporary above the copies when the
caller wants the result in slots.

The callee of such a call has an empty body. In an open run the call runs as
the callee's hook, and in the linked program the call reaches the callee's symbol, so the empty
body is never run. `importFn` is the callee as the function that the table form holds for it, which a module's
compile may place in the table ahead of its own functions.
-/

namespace Millipede

/-- Parameter `j` of a function of convention `c` arrives as a word, so a caller passes its value.
Any other parameter arrives as the address of a copy that the caller makes. -/
def SigConv.wordParam (c : SigConv) (j : Nat) : Bool := c.kinds[j]? == some .word

/-- A function of convention `c` returns its result through memory, at an address that its caller
passes. -/
def SigConv.retPtr (c : SigConv) : Bool := c.ret == .ptr

namespace Flat

/-- The function that a call by signature names: its symbol and its calling convention. This is
data, which a module's compile takes from the interfaces of its callees. -/
structure CallTarget where
  /-- the callee's symbol -/
  sym : String
  /-- the callee's calling convention -/
  conv : SigConv
deriving Inhabited, Repr, DecidableEq

/-- The argument words of a call by signature: the fixed slots, which are zero, the result address
when the result comes back through memory, and then each parameter's word, the last parameter's
first. -/
abbrev sigOps (c : SigConv) (ps : List Ty) : List Operand := callOpsB c.retPtr ps

/-- The operands through which the callee of a call by signature returns its result: the result
address, or the result's slots from `FR`. -/
def sigRet (c : SigConv) (r : Ty) : List Operand :=
  if c.retPtr then [.slot RA] else retSlots FR r.slotN

/-- The frame of the callee of a call by signature, in words, which covers its argument words and
its returned slots. -/
def sigFrame (c : SigConv) (ps : List Ty) (r : Ty) : Nat := (sigOps c ps).length + r.slotN

/-- The function of the table form that a call of `tg` with parameters `ps` and result `r` names.
Its body is empty, because an open run runs the call as its hook and the linked program reaches
the callee's symbol. It has the number of its argument words and an own block of no bytes, since the callee owns its frame. -/
def importFn (tg : CallTarget) (ps : List Ty) (r : Ty) : Tab.Fn :=
  ⟨tg.sym, sigFrame tg.conv ps r, .skip, sigRet tg.conv r, (sigOps tg.conv ps).length, 0⟩

/-- The Flat code of a call of `tg` with arguments `args`, delivered in tail mode `tm` at the
place `pos`. It pays for the call, passes the arguments as the convention says, calls the callee
and moves the result to where `tm` wants it. -/
def callSigCode (tg : CallTarget) {varTypes ps : List Ty} (r : Ty) (args : Args varTypes ps)
    (tm : Tl) (pos : CodePos) : Stmt :=
  let c := tg.conv
  -- a result wanted in slots but returned in memory goes to a temporary above the copies
  let tmp := pos.frameBytes + tempBytes c.wordParam ps 0
  .seq (.tick (.call (ctxWords ps + width r)))
    (.seq (argsPass c.wordParam args pos.locations pos.frameBytes 0)
    (if c.retPtr then
      .seq (.bin .add RRES (.slot BP)
          (.imm (UInt64.ofNat (match tm with | .word _ => tmp | _ => pos.dest))))
        (.seq (.call tg.sym (sigFrame c ps r) .skip (sigRet c r) (sigOps c ps) REXT 0)
          (match tm with
           | .word k => ldSlots (scalarWidth r.size) k (.slot BP) tmp r.slotN
           | _ => .skip))
    else
      .seq (.call tg.sym (sigFrame c ps r) .skip (sigRet c r) (sigOps c ps)
          (match tm with | .word k => k | _ => REXT) 0)
        (match tm with
         | .word _ => .skip
         | _ => stSlots (scalarWidth r.size) (.slot BP) pos.dest REXT r.slotN)))

/-- The call of `tg` with arguments `args` in the table form: `callSigCode`, hoisted into the
functions made so far, which adds `importFn tg ps r` to them unless it is there. -/
def lowerCallSig (tg : CallTarget) {varTypes ps : List Ty} (r : Ty) (args : Args varTypes ps)
    (tm : Tl) (pos : CodePos) : LM :=
  emitM (callSigCode tg r args tm pos)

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

end Flat

end Millipede
