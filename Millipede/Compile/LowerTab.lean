module

public import Millipede.Compile.Lower
public import Millipede.Compile.Hoist
public import Millipede.Core.SiteFacts
public import Millipede.Compile.SlotBind

@[expose] public section

/-!
# Lowering into the table form

`Flat.lower` lowers a callee's body at every call site, and `Flat.hoist` then finds the equal
copies, so both take time proportional to the call tree. `lowerTab T p` gives the same table
program while lowering each callee once. It takes a table `T` of named functions, each a name and
a typed body. A call whose name is in the table is looked up in a memo, keyed by the name and the
inputs of the callee's lowering that depend on the call site, and its body is lowered only when
the key is new. A call whose name is not in the table is lowered at its site, as `lower` does.

The memo is right only when every call site that carries a name of the table carries that name's
body, since Core terms hold Lean functions and cannot be compared. `Exp.Coh T e` states this of
the call sites of `e`, entering the bodies of callees outside the table, and `FnTable.Coh T`
states it of every body of the table. With both, `hoistTab_eq` proves that the table lowering is
`hoist` of the inline lowering, names included.

The inputs of a callee's lowering are its tail mode, the locations of its parameters, its memory
watermark and destination, its frame size and its return operands. They follow from the
callee's body and parameters, and not from the places a caller passes, because a reference
parameter is always one address. `CallKey` holds all of them. A function of the table also
records the size of its own block, which is the key's watermark plus the own data of the callee's
body.
-/

namespace Millipede

namespace Flat

variable {fnSigs : List FSig}

open Tab

deriving instance Hashable for Stmt

/-- What a callee's lowering depends on besides its body: the callee's name, the tail mode, the
locations of its parameters, the watermark and destination of its result, its frame size, its
return operands, the number of argument words a call passes, and the code around its body. This
is data. -/
structure CallKey where
  name : String
  tm : Tl
  locs : List Loc
  n : Nat
  d : Nat
  fr : Nat
  ret : List Operand
  words : Nat
  /-- the callee returns its result through a hidden pointer, so its code is wrapped by `sretBody` -/
  sret : Bool
  /-- the number of argument words that `sretBody` shifts down over the saved result pointer -/
  sretQ : Nat
  /-- for a reference callee that returns its result as words, the first slot and the number of
  words into which it loads the `n - d` bytes at `d` after its body; `none` otherwise -/
  loadRet : Option (Nat × Nat)
  /-- the stores that the callee runs after everything else, which for an export zero the padding
  it leaves in its caller's memory; empty for every callee of a call in a program -/
  exit : List Stmt
deriving DecidableEq

deriving instance Hashable for Loc
deriving instance Hashable for Tl
deriving instance Hashable for CallKey

/-- The code of the callee of key `k` around its lowered body: the callee sets `BP` to its own
block, a callee that returns its result as words loads them after its body, and a callee that
returns its result through a hidden pointer saves the pointer and copies its result, the
`k.n - k.d` bytes at `k.d`, through it, and a callee with exit stores runs them last. -/
def CallKey.code (k : CallKey) (body : Stmt) : Stmt :=
  let inner := match k.loadRet with
    | none => body
    | some (K, nw) => .seq body (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw)
  let main : Stmt := .seq (.block BP) (if k.sret then sretBody k.sretQ (k.d - 8) k.d (k.n - k.d) inner else inner)
  if k.exit.isEmpty then main else .seq main (k.exit.foldr .seq .skip)

/-- The state of the table lowering: the functions made so far and the memo from keys to their
indices. This is data. -/
structure LSt where
  /-- the functions made so far -/
  t : FnTab
  /-- the index of the function made for each key -/
  memo : Std.HashMap CallKey Nat

/-- A step of the table lowering, which gives a statement of the table form. -/
abbrev LM := LSt → Tab.Stmt × LSt

/-- A Flat statement, hoisted into the functions made so far. The lowering applies it to code
without calls. -/
def emitM (s : Flat.Stmt) : LM := fun st => let r := hoistT s st.t; (r.1, { st with t := r.2 })

def seqM (a b : LM) : LM := fun st =>
  let ra := a st
  let rb := b ra.2
  (.seq ra.1 rb.1, rb.2)

def iteM (c : Operand) (a b : LM) : LM := fun st =>
  let ra := a st
  let rb := b ra.2
  (.ite c ra.1 rb.1, rb.2)

def whileM (a : LM) (c : Operand) (b : LM) : LM := fun st =>
  let ra := a st
  let rb := b ra.2
  (.while ra.1 c rb.1, rb.2)

/-- `sretBody` around a body lowered into the table form. -/
def sretM (q save res size : Nat) (b : LM) : LM :=
  seqM (emitM (.store .w64 (.slot BP) (UInt64.ofNat save) (.slot FR)))
    (seqM (emitM (shiftDown FR q))
      (seqM b (seqM (emitM (.load .w64 RA (.slot BP) (UInt64.ofNat save)))
        (emitM (copyB (.slot BP) res (.slot RA) 0 size)))))

/-- `CallKey.code` around a body lowered into the table form. -/
def CallKey.codeM (k : CallKey) (b : LM) : LM :=
  let inner := match k.loadRet with
    | none => b
    | some (K, nw) => seqM b (emitM (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw))
  let main := seqM (emitM (.block BP)) (if k.sret then sretM k.sretQ (k.d - 8) k.d (k.n - k.d) inner else inner)
  if k.exit.isEmpty then main else seqM main (emitM (k.exit.foldr .seq .skip))

/-- The function of key `k` with a block of `data` bytes and body `b`, added to the functions of
`st` unless an equal one is there. -/
def addKeyM (k : CallKey) (data : Nat) (b : LM) (st : LSt) : Nat × LSt :=
  let rb := b st
  let r := addFnT ⟨k.name, k.fr, rb.1, k.ret, k.words, data⟩ rb.2.t
  (r.1, { rb.2 with t := r.2 })

/-- A call of the callee of key `k`, whose body lowers by `b` inside `k.codeM`, and whose block holds `own` bytes
of the body's own data above the key's watermark. A callee of the table is lowered the first time
its key is seen and found in the memo after that, and any other callee is lowered at its site. -/
def callM (T : FnTable) (k : CallKey) (own : Nat) (b : LM) (args : List Operand)
    (dst : Nat) : LM := fun st =>
  let addM := addKeyM k (k.n + own) (k.codeM b)
  match T.get? k.name with
  | none => let r := addM st; (.call r.1 args dst, r.2)
  | some _ => match st.memo[k]? with
    | some g => (.call g args dst, st)
    | none =>
      let r := addM st
      (.call r.1 args dst, { r.2 with memo := r.2.memo.insert k r.1 })

/-- `memArm` with its rest lowered into the table form. -/
def memArmM (sb : Bool) (p : Ty) (K b o n' : Nat) (rest : Loc → LM) : LM :=
  if sb then seqM (emitM (ldSlots (scalarWidth p.size) K (.slot b) o p.slotN)) (rest (.slot n' K p.slotN))
  else seqM (emitM (copyB (.slot b) o (.slot BP) n' p.size)) (rest (.own n'))

/-- `restArm` with its rest lowered into the table form. -/
def restArmM (mode : RestMode) (sb : Bool) (q : Ty) (K tag ls po n' : Nat) (rest : Loc → LM) : LM :=
  match mode with
  | .payload => memArmM sb q K BP (ls + po) n' rest
  | .whole => memArmM sb q K BP (ls + 0) n' rest
  | .retag po' m => seqM (emitM (restCode tag ls po n' po' m)) (rest (.own n'))

/-- `slotArm` with its rest lowered into the table form. -/
def slotArmM (sb : Bool) (p : Ty) (K src cnt n' : Nat) (rest : Loc → LM) : LM :=
  if sb then seqM (emitM (movSlots K src (min p.slotN cnt))) (rest (.slot n' K p.slotN))
  else seqM (emitM (stSlots (scalarWidth p.size) (.slot BP) n' src (min p.slotN cnt)))
    (rest (.own n'))

/-- `lowerMA` into the table form, with the callees of the table lowered once per key. Every case
follows `lowerMA`'s, with each piece of code without calls hoisted as it is. -/
def lowerTA (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → SBT → Tl → CodePos → Nat → (targets : List CallTarget := []) → LM
  | _, _, .let_ (s := s) e₁ e₂, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    if an.b 0 then
      seqM (emitM (.tick .let_)) (seqM (if e₁.Conf (.word (FR + sρ)) then
          lowerTA (targets := targets) T e₁ (an.c 0) (.word (FR + sρ)) ⟨locs, n + s.size, n⟩ sρ
        else seqM (lowerTA (targets := targets) T e₁ (an.c 0) .none ⟨locs, n + s.size, n⟩ sρ)
            (emitM (ldSlots (scalarWidth s.size) (FR + sρ) (.slot BP) n s.slotN)))
        (lowerTA (targets := targets) T e₂ (an.c 1) tm.up ⟨.slot n (FR + sρ) s.slotN :: locs, n + s.size, d⟩ (Loc.nw (.slot n (FR + sρ) s.slotN) + sρ)))
    else
      seqM (emitM (.tick .let_))
        (seqM (lowerTA (targets := targets) T e₁ (an.c 0) .none ⟨locs, n + s.size, n⟩ sρ) (lowerTA (targets := targets) T e₂ (an.c 1) tm.up ⟨.own n :: locs, n + s.size, d⟩ (Loc.nw (.own n) + sρ)))
  | _, _, .ite c e₁ e₂, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    seqM (emitM (.tick .ite)) (seqM (emitM (atomWord c locs RT))
      (iteM (.slot RT) (lowerTA (targets := targets) T e₁ (an.c 0) tm ⟨locs, n, d⟩ sρ) (lowerTA (targets := targets) T e₂ (an.c 1) tm ⟨locs, n, d⟩ sρ)))
  | _, _, .callB (ps := ps) (r := r) name body args, _, tm, ⟨locs, n, d⟩, _, targets =>
    let callee : CalleeFrame := callFrame body
    let P := callee.paramBytes
    let ρc := callee.paramLocs
    let q := slotsIn ρc
    seqM (emitM (.tick (.call (ctxWords ps + width r))))
      (seqM (emitM (argsPass body.wordParam args locs n 0))
      (if body.wordRet then
        seqM (callM T ⟨name, .word callee.firstFree, ρc, P + r.size, P,
              callee.firstFree + max r.slotN body.slotNeed, retSlots callee.firstFree r.slotN,
              (callOpsB false ps).length, false, ps.length, none, []⟩ body.ownData
            (lowerTA (targets := targets) T body body.sbt (.word callee.firstFree) ⟨ρc, P + r.size, P⟩ q)
            (callOpsB false ps) (match tm with | .word k => k | _ => REXT))
          (emitM (match tm with
           | .word _ => .skip
           | _ => stSlots (scalarWidth r.size) (.slot BP) d REXT r.slotN))
      else
        seqM (emitM (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat
            (match tm with | .word _ => n + tempBytes body.wordParam ps 0 | _ => d)))))
          (seqM (callM T ⟨name, .none, ρc, P + r.size, P, callee.firstFree + max 1 body.slotNeed,
                [.slot RA], (callOpsB true ps).length, true, ps.length, none, []⟩
              body.ownData
              (lowerTA (targets := targets) T body body.sbt .none ⟨ρc, P + r.size, P⟩ q)
              (callOpsB true ps) REXT)
            (emitM (match tm with
             | .word k => ldSlots (scalarWidth r.size) k (.slot BP) (n + tempBytes body.wordParam ps 0) r.slotN
             | _ => .skip)))))
  | _, _, .match_ (ε := ε) (α := α) s eE eO, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let S := (Ty.result ε α).size
    let po := payloadOff (Data.shape (Except ε.carrier α.carrier))
    let ls := scrutLoc s locs n
    let n' := n + S
    match s.slotOf locs with
    | some k =>
      seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (iteM (.slot RT)
          (slotArmM (an.b 1) α (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerTA (targets := targets) T eO (an.c 1) tm.up ⟨l :: locs, n' + α.size, d⟩ (Loc.nw (l) + sρ))
          (slotArmM (an.b 0) ε (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerTA (targets := targets) T eE (an.c 0) tm.up ⟨l :: locs, n' + ε.size, d⟩ (Loc.nw (l) + sρ))))
    | none =>
    seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (scrutPre s locs n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (iteM (.slot RT)
        (memArmM (an.b 1) α (FR + sρ) BP (ls + po) n'
          fun l => lowerTA (targets := targets) T eO (an.c 1) tm.up ⟨l :: locs, n' + α.size, d⟩ (Loc.nw (l) + sρ))
        (memArmM (an.b 0) ε (FR + sρ) BP (ls + po) n'
          fun l => lowerTA (targets := targets) T eE (an.c 0) tm.up ⟨l :: locs, n' + ε.size, d⟩ (Loc.nw (l) + sρ)))))
  | _, _, .extMut sig args k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let out := extArgs args locs REXT
    seqM (emitM (.tick (.ext args.depth args.slices))) (seqM (emitM out.code)
      (if an.b 0 then
        seqM (emitM (.ext sig.sym sig.noreturn (FR + sρ) out.record sig.flatC))
          (lowerTA (targets := targets) T k (an.c 0) tm.up ⟨.slot n (FR + sρ) 1 :: locs, n + 8, d⟩ (Loc.nw (.slot n (FR + sρ) 1) + sρ))
      else seqM (emitM (.ext sig.sym sig.noreturn RX out.record sig.flatC))
        (seqM (emitM (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RX)))
          (lowerTA (targets := targets) T k (an.c 0) tm.up ⟨.own n :: locs, n + 8, d⟩ (Loc.nw (.own n) + sρ)))))
  | _, _, .assign (t := t) p a k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    match p.slotOf locs with
    | some x => seqM (emitM (.tick (.mem p.depth (width t))))
      (seqM (emitM (atomSlots a locs x (locs.getD p.root default).nw)) (lowerTA (targets := targets) T k (an.c 0) tm ⟨locs, n, d⟩ sρ))
    | none =>
      match p.slotField locs with
      | some (K, nw) =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (atomSlotsS a locs K (min t.slotN nw)))
          (lowerTA (targets := targets) T k (an.c 0) tm ⟨locs, n, d⟩ sρ))
      | none =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (assignW p a locs n))
          (lowerTA (targets := targets) T k (an.c 0) tm ⟨locs, n, d⟩ sρ))
  | _, _, .case (t := t) (p := pt) (q := qt) s sp eP eQ, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let po := payloadOff t.data.shape
    let ls := scrutLoc s locs n
    let n' := n + t.size
    match s.slotOf locs with
    | some k =>
      seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
        (iteM (.slot RX)
          (slotArmM (an.b 0) pt (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerTA (targets := targets) T eP (an.c 0) tm.up ⟨l :: locs, n' + pt.size, d⟩ (Loc.nw (l) + sρ))
          (slotArmM (an.b 1) qt (FR + sρ) (k + sp.restOff) (s.slotNw locs - sp.restOff) n'
            fun l => lowerTA (targets := targets) T eQ (an.c 1) tm.up ⟨l :: locs, n' + qt.size, d⟩ (Loc.nw (l) + sρ)))))
    | none =>
    seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (scrutPre s locs n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
      (iteM (.slot RX)
        (memArmM (an.b 0) pt (FR + sρ) BP (ls + po) n'
          fun l => lowerTA (targets := targets) T eP (an.c 0) tm.up ⟨l :: locs, n' + pt.size, d⟩ (Loc.nw (l) + sρ))
        (restArmM sp.mode (an.b 1) qt (FR + sρ) sp.tag ls po n'
          fun l => lowerTA (targets := targets) T eQ (an.c 1) tm.up ⟨l :: locs, n' + qt.size, d⟩ (Loc.nw (l) + sρ))))))
  | _, _, .put (t := t) p i a k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t)))) (seqM (emitM (atomTo a locs n))
      (seqM (emitM (placeAddr p locs)) (seqM (emitM (elemAddr i locs t.size))
        (seqM (emitM (copyB (.slot BP) n (.slot RA) 0 t.size)) (lowerTA (targets := targets) T k (an.c 0) tm ⟨locs, n, d⟩ sρ)))))
  | _, _, .take (t := t) (dflt := _) p i k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t))))
      (seqM (emitM (placeAddr p locs)) (seqM (emitM (elemAddr i locs t.size))
        (memArmM (an.b 0) t (FR + sρ) RA 0 n fun l => lowerTA (targets := targets) T k (an.c 0) tm.up ⟨l :: locs, n + t.size, d⟩ (Loc.nw (l) + sρ))))
  | _, _, .borrowShr (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (borrowSet p locs n))
      (seqM (lowerTA (targets := targets) T body (an.c 0) .none ⟨p.bindLoc locs n :: locs, n + 8 + u.size, n + 8⟩ (Loc.nw (p.bindLoc locs n) + sρ))
        (lowerTA (targets := targets) T k (an.c 1) tm.up ⟨.own (n + 8) :: locs, n + 8 + u.size, d⟩ (Loc.nw (.own (n + 8)) + sρ))))
  | _, _, .borrowMut (t := t) (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (borrowSet p locs n))
      (seqM (lowerTA (targets := targets) T body (an.c 0) (borrowTl u t) ⟨p.bindLoc locs n :: locs, n + 8 + u.size, n + 8⟩ (Loc.nw (p.bindLoc locs n) + sρ))
        (lowerTA (targets := targets) T k (an.c 1) tm.up ⟨.own (n + 8) :: locs, n + 8 + u.size, d⟩ (Loc.nw (.own (n + 8)) + sρ))))
  | _, _, .borrowMut2 (t := t) (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (placeAddr p locs)) (seqM (emitM (pairStore n))
      (seqM (lowerTA (targets := targets) T body (an.c 0) (borrowTl2 u t) ⟨.ref (n + 8) :: .ref n :: locs, n + 16 + u.size, n + 16⟩
          (Loc.nw (.ref (n + 8)) + (Loc.nw (.ref n) + sρ)))
        (lowerTA (targets := targets) T k (an.c 1) tm.up ⟨.own (n + 16) :: locs, n + 16 + u.size, d⟩ (Loc.nw (.own (n + 16)) + sρ)))))
  | _, _, .callRefB (ps := ps) (r := r) name _ body args k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let callee : CalleeFrame := callRefFrame body args
    let P := callee.paramBytes
    let temps := args.temps body.wordParam 0
    let ops := callOpsR r ps
    let code := lowerTA (targets := targets) T body body.sbt (callTl r args) ⟨callee.paramLocs, P + r.size, P⟩
      (slotsIn callee.paramLocs)
    seqM (emitM (.tick (.callR args.depth args.refs args.ownWords)))
      (seqM (emitM (rargsPass body.wordParam args locs n))
      (if resPtr r then
        seqM (emitM (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat (n + temps)))))
          (seqM (callM T ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
                max ops.length (callee.firstFree + body.slotNeed), [.slot RA], ops.length, true,
                ops.length - FR - 1, none, []⟩
              body.ownData code ops REXT)
            (lowerTA (targets := targets) T k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩ (Loc.nw (.own (n + temps)) + sρ)))
      else if refWordRet r then
        seqM (callM T ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
              max ops.length (callee.firstFree + body.slotNeed),
              retSlots RX r.slotN, ops.length, false, 0, some (RX, r.slotN), []⟩
            body.ownData code ops REXT)
          (seqM (emitM (stSlots (scalarWidth r.size) (.slot BP) (n + temps) REXT r.slotN))
            (lowerTA (targets := targets) T k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩ (Loc.nw (.own (n + temps)) + sρ)))
      else
        seqM (callM T ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
              max ops.length (callee.firstFree + body.slotNeed), [], ops.length, false, 0, none, []⟩
            body.ownData code ops 0)
          (lowerTA (targets := targets) T k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps, d⟩ (Loc.nw (.own (n + temps)) + sρ))))
  | _, _, .loop (s := s) N cs init c body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let a := n + s.size
    let m := a + 17 + s.size
    let la := accLoc (Exp.accSlot c body k) locs n s.slotN
    let lc := cntLoc (Exp.cntSlot c body) (la :: locs) a
    let locs' := lc :: la :: locs
    let tmc := flagTl c (FR + slotsIn locs')
    let tmb := bodyTl cs c body k (FR + slotsIn locs')
    seqM (emitM (.tick (.loop (width s)))) (seqM (emitM (accInit la init locs))
      (seqM (emitM (cntInit lc a))
      (seqM (whileM
        (seqM (emitM (cntTest lc a N))
            (iteM (.slot RX)
              (seqM (emitM (cntEnter lc a))
                (seqM (lowerTA (targets := targets) T c (an.c 0) tmc ⟨locs', m, a + 16⟩ (slotsIn locs'))
                  (seqM (emitM (flagLoad tmc a))
                    (emitM (.ite (.slot RX) .skip (.tick (.iter (width s))))))))
              (emitM .skip)))
        (.slot RX)
        (seqM (emitM (.tick (.iter (width s)))) (seqM (lowerTA (targets := targets) T body (an.c 1) tmb ⟨locs', m, a + 17⟩ (slotsIn locs'))
          (emitM (.seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a))))))
        (lowerTA (targets := targets) T k (an.c 2) tm.up ⟨la :: locs, a, d⟩ (Loc.nw (la) + sρ)))))
  | _, _, e, an, tm, ⟨locs, n, d⟩, sρ, targets => emitM (lowerMA e an tm ⟨locs, n, d⟩ sρ targets)

/-- `lowerTA` with the answers of `slotBind` computed for the term. -/
def lowerT (T : FnTable) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (tm : Tl) (pos : CodePos) : LM :=
  lowerTA T e e.sbt tm pos (slotsIn pos.locations)

/-- `stepCode` into the table form. -/
def stepCodeT (T : FnTable) (p : Program) : LM :=
  let S := p.State.size
  if p.step.Conf (.whole 0) then lowerT T p.step (.whole 0) ⟨[.own 0], S, 0⟩
  else seqM (lowerT T p.step .none ⟨[.own 0], S + S, S⟩) (emitM (copyM S 0 S))

/-- The main code of `lowerProg` into the table form. -/
def mainT (T : FnTable) (p : Program) : LM :=
  seqM (emitM (.block BP))
    (seqM (lowerT T p.init .none ⟨[], p.State.size, 0⟩) (whileM (emitM .skip) (.imm 1) (stepCodeT T p)))

/-- The table form of the lowered program, with each callee of the table lowered once per key. -/
def hoistTab (T : FnTable) (p : Program) : Tab.Prog :=
  let r := mainT T p ⟨⟨#[], ∅⟩, ∅⟩
  ⟨nameFns r.2.t.fns.toList, r.1, FR + max p.init.slotNeed p.step.slotNeed⟩

end Flat

end Millipede
