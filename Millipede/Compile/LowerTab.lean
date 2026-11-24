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
parameter takes one or two addresses by the callee's calling convention, `callConv`, and the
caller passes each place in that form. `CallKey` holds all of them.
-/

namespace Millipede

namespace Flat

open Tab

/-- What a callee's lowering depends on besides its body: the callee's name, the tail mode, the
locations of its parameters, the watermark and destination of its result, its frame size and its
return operands. -/
structure CallKey where
  name : String
  tm : Tl
  ρ : List Loc
  n : Nat
  d : Nat
  fr : Nat
  ret : List Operand
deriving DecidableEq

deriving instance Hashable for Loc
deriving instance Hashable for Tl
deriving instance Hashable for CallKey

/-- The state of the table lowering: the functions made so far and the memo from keys to their
indices. -/
structure LSt where
  t : FnTab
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

/-- The function of key `k` with body `b`, added to the functions of `st` unless an equal one is
there. -/
def addKeyM (k : CallKey) (b : LM) (st : LSt) : Nat × LSt :=
  let rb := b st
  let r := addFnT ⟨k.name, k.fr, rb.1, k.ret⟩ rb.2.t
  (r.1, { rb.2 with t := r.2 })

/-- A call of the callee of key `k`, whose body lowers by `b`. A callee of the table is lowered
the first time its key is seen and found in the memo after that, and any other callee is lowered
at its site. -/
def callM (T : FnTable) (k : CallKey) (b : LM) (args : List Operand) (dst : Nat) : LM := fun st =>
  match T.get? k.name with
  | none => let r := addKeyM k b st; (.call r.1 args dst, r.2)
  | some _ => match st.memo[k]? with
    | some g => (.call g args dst, st)
    | none =>
      let r := addKeyM k b st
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

/-- `lowerM` into the table form, with the callees of the table lowered once per key. Every case
follows `lowerM`'s, with each piece of code without calls hoisted as it is. -/
def lowerT (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → Tl → List Loc → Nat → Nat → LM
  | _, _, .let_ (s := s) e₁ e₂, tm, ρ, n, d =>
    if e₂.slotBind then
      seqM (emitM (.tick .let_)) (seqM (if e₁.Conf (.word (FR + slotsIn ρ)) then
          lowerT T e₁ (.word (FR + slotsIn ρ)) ρ (n + s.size) n
        else seqM (lowerT T e₁ .none ρ (n + s.size) n)
            (emitM (ldSlots (scalarWidth s.size) (FR + slotsIn ρ) (.slot BP) n s.slotN)))
        (lowerT T e₂ tm.up (.slot n (FR + slotsIn ρ) s.slotN :: ρ) (n + s.size) d))
    else
      seqM (emitM (.tick .let_))
        (seqM (lowerT T e₁ .none ρ (n + s.size) n) (lowerT T e₂ tm.up (.own n :: ρ) (n + s.size) d))
  | _, _, .ite c e₁ e₂, tm, ρ, n, d =>
    seqM (emitM (.tick .ite)) (seqM (emitM (atomWord c ρ RT))
      (iteM (.slot RT) (lowerT T e₁ tm ρ n d) (lowerT T e₂ tm ρ n d)))
  | _, _, .call (ps := ps) (r := r) name body args, tm, ρ, n, d =>
    let P := ctxSize ps
    let ρc := paramLocs body.wordParam ps 0 0
    let q := slotsIn ρc
    seqM (emitM (.tick (.call (ctxWords ps + width r))))
      (seqM (emitM (argsPass body.wordParam args ρ n 0))
      (seqM (emitM (.bin .add RX (.slot BP) (.imm (UInt64.ofNat n))))
      (if body.Conf (.word (FR + q)) then
        seqM (callM T ⟨name, .word (FR + q), ρc, P + r.size, P, FR + q + max r.slotN body.slotNeed,
              retSlots (FR + q) r.slotN⟩
            (lowerT T body (.word (FR + q)) ρc (P + r.size) P)
            (callOps body.wordParam ps) (match tm with | .word k => k | _ => REXT))
          (emitM (match tm with
           | .word _ => .skip
           | _ => stSlots (scalarWidth r.size) (.slot BP) d REXT r.slotN))
      else
        seqM (callM T ⟨name, .none, ρc, P + r.size, P, FR + q + body.slotNeed, []⟩
            (lowerT T body .none ρc (P + r.size) P) (callOps body.wordParam ps) 0)
          (emitM (match tm with
           | .word k => ldSlots (scalarWidth r.size) k (.slot BP) (n + P) r.slotN
           | _ => copyM (n + P) d r.size)))))
  | _, _, .match_ (ε := ε) (α := α) s eE eO, tm, ρ, n, d =>
    let S := (Ty.result ε α).size
    let po := payloadOff (Data.shape (Except ε.carrier α.carrier))
    let ls := scrutLoc s ρ n
    let n' := n + S
    match s.slotOf ρ with
    | some k =>
      seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (iteM (.slot RT)
          (slotArmM eO.slotBind α (FR + slotsIn ρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerT T eO tm.up (l :: ρ) (n' + α.size) d)
          (slotArmM eE.slotBind ε (FR + slotsIn ρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerT T eE tm.up (l :: ρ) (n' + ε.size) d)))
    | none =>
    seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (scrutPre s ρ n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (iteM (.slot RT)
        (memArmM eO.slotBind α (FR + slotsIn ρ) BP (ls + po) n'
          fun l => lowerT T eO tm.up (l :: ρ) (n' + α.size) d)
        (memArmM eE.slotBind ε (FR + slotsIn ρ) BP (ls + po) n'
          fun l => lowerT T eE tm.up (l :: ρ) (n' + ε.size) d))))
  | _, _, .extMut sig args k, tm, ρ, n, d =>
    let r := extArgs args ρ REXT
    seqM (emitM (.tick (.ext args.depth args.slices))) (seqM (emitM r.1)
      (if k.slotBind then
        seqM (emitM (.ext sig.sym sig.noreturn (FR + slotsIn ρ) r.2))
          (lowerT T k tm.up (.slot n (FR + slotsIn ρ) 1 :: ρ) (n + 8) d)
      else seqM (emitM (.ext sig.sym sig.noreturn RX r.2))
        (seqM (emitM (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RX)))
          (lowerT T k tm.up (.own n :: ρ) (n + 8) d))))
  | _, _, .assign (t := t) p a k, tm, ρ, n, d =>
    match p.slotOf ρ with
    | some x => seqM (emitM (.tick (.mem p.depth (width t))))
      (seqM (emitM (atomSlots a ρ x (ρ.getD p.root default).nw)) (lowerT T k tm ρ n d))
    | none =>
      match p.slotField ρ with
      | some (K, nw) =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (atomSlotsS a ρ K (min t.slotN nw)))
          (lowerT T k tm ρ n d))
      | none =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (atomTo a ρ n))
          (seqM (emitM (placeWrite p ρ n)) (lowerT T k tm ρ n d)))
  | _, _, .case (t := t) (p := pt) (q := qt) s sp eP eQ, tm, ρ, n, d =>
    let po := payloadOff t.data.shape
    let ls := scrutLoc s ρ n
    let n' := n + t.size
    match s.slotOf ρ with
    | some k =>
      seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
        (iteM (.slot RX)
          (slotArmM eP.slotBind pt (FR + slotsIn ρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerT T eP tm.up (l :: ρ) (n' + pt.size) d)
          (slotArmM eQ.slotBind qt (FR + slotsIn ρ) (k + sp.restOff) (s.slotNw ρ - sp.restOff) n'
            fun l => lowerT T eQ tm.up (l :: ρ) (n' + qt.size) d))))
    | none =>
    seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (scrutPre s ρ n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
      (iteM (.slot RX)
        (memArmM eP.slotBind pt (FR + slotsIn ρ) BP (ls + po) n'
          fun l => lowerT T eP tm.up (l :: ρ) (n' + pt.size) d)
        (restArmM sp.mode eQ.slotBind qt (FR + slotsIn ρ) sp.tag ls po n'
          fun l => lowerT T eQ tm.up (l :: ρ) (n' + qt.size) d)))))
  | _, _, .put (t := t) p i a k, tm, ρ, n, d =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t)))) (seqM (emitM (atomTo a ρ n))
      (seqM (emitM (placeAddr p ρ)) (seqM (emitM (elemAddr i ρ t.size))
        (seqM (emitM (copyB (.slot BP) n (.slot RA) 0 t.size)) (lowerT T k tm ρ n d)))))
  | _, _, .take (t := t) (dflt := _) p i k, tm, ρ, n, d =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t))))
      (seqM (emitM (placeAddr p ρ)) (seqM (emitM (elemAddr i ρ t.size))
        (memArmM k.slotBind t (FR + slotsIn ρ) RA 0 n fun l => lowerT T k tm.up (l :: ρ) (n + t.size) d)))
  | _, _, .borrowShr (u := u) p body k, tm, ρ, n, d =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (placeAddr p ρ))
      (seqM (emitM (refStore p ρ n))
      (seqM (lowerT T body .none (p.refLoc n :: ρ) (n + p.slotW + u.size) (n + p.slotW))
        (lowerT T k tm.up (.own (n + p.slotW) :: ρ) (n + p.slotW + u.size) d))))
  | _, _, .borrowMut (t := t) (u := u) p body k, tm, ρ, n, d =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (placeAddr p ρ))
      (seqM (emitM (refStore p ρ n))
      (seqM (lowerT T body (borrowTl u t) (p.refLoc n :: ρ) (n + p.slotW + u.size) (n + p.slotW))
        (lowerT T k tm.up (.own (n + p.slotW) :: ρ) (n + p.slotW + u.size) d))))
  | _, _, .callRef (r := r) name _ body args k, tm, ρ, n, d =>
    let cs := callConv body args
    let P := args.frame cs
    seqM (emitM (.tick (.callR args.depth args.refs args.ownWords)))
      (seqM (emitM (rargsPass args cs ρ n))
      (seqM (emitM (.bin .add RX (.slot BP) (.imm (UInt64.ofNat n))))
      (seqM (callM T ⟨name, callTl r args, args.locs cs 0, P + r.size, P, FR + body.slotNeed, []⟩
          (lowerT T body (callTl r args) (args.locs cs 0) (P + r.size) P) [.slot RX] 0)
        (lowerT T k tm.up (.own (n + P) :: ρ) (n + P + r.size) d))))
  | _, _, .loop (s := s) N cs init c body k, tm, ρ, n, d =>
    let a := n + s.size
    let m := a + 17 + s.size
    let la := accLoc (Exp.accSlot c body k) ρ n s.slotN
    let lc := cntLoc (Exp.cntSlot c body) (la :: ρ) a
    let ρ' := lc :: la :: ρ
    let tmc := flagTl c (FR + slotsIn ρ')
    let tmb := bodyTl cs c body k (FR + slotsIn ρ')
    seqM (emitM (.tick (.loop (width s)))) (seqM (emitM (accInit la init ρ))
      (seqM (emitM (cntInit lc a))
      (seqM (whileM
        (seqM (emitM (cntTest lc a N))
            (iteM (.slot RX)
              (seqM (emitM (cntEnter lc a))
                (seqM (lowerT T c tmc ρ' m (a + 16))
                  (seqM (emitM (flagLoad tmc a))
                    (emitM (.ite (.slot RX) .skip (.tick (.iter (width s))))))))
              (emitM .skip)))
        (.slot RX)
        (seqM (emitM (.tick (.iter (width s)))) (seqM (lowerT T body tmb ρ' m (a + 17))
          (emitM (.seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a))))))
        (lowerT T k tm.up (la :: ρ) a d))))
  | _, _, e, tm, ρ, n, d => emitM (lowerM e tm ρ n d)

/-- `lowerT` with the answers of `slotBind` from the tree, so that no binder's scope is walked
again. -/
def lowerTA (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → SBT → Tl → List Loc → Nat → Nat → Nat → LM
  | _, _, .let_ (s := s) e₁ e₂, an, tm, ρ, sρ, n, d =>
    if an.b 0 then
      seqM (emitM (.tick .let_)) (seqM (if e₁.Conf (.word (FR + sρ)) then
          lowerTA T e₁ (an.c 0) (.word (FR + sρ)) ρ sρ (n + s.size) n
        else seqM (lowerTA T e₁ (an.c 0) .none ρ sρ (n + s.size) n)
            (emitM (ldSlots (scalarWidth s.size) (FR + sρ) (.slot BP) n s.slotN)))
        (lowerTA T e₂ (an.c 1) tm.up (.slot n (FR + sρ) s.slotN :: ρ) (Loc.nw (.slot n (FR + sρ) s.slotN) + sρ) (n + s.size) d))
    else
      seqM (emitM (.tick .let_))
        (seqM (lowerTA T e₁ (an.c 0) .none ρ sρ (n + s.size) n) (lowerTA T e₂ (an.c 1) tm.up (.own n :: ρ) (Loc.nw (.own n) + sρ) (n + s.size) d))
  | _, _, .ite c e₁ e₂, an, tm, ρ, sρ, n, d =>
    seqM (emitM (.tick .ite)) (seqM (emitM (atomWord c ρ RT))
      (iteM (.slot RT) (lowerTA T e₁ (an.c 0) tm ρ sρ n d) (lowerTA T e₂ (an.c 1) tm ρ sρ n d)))
  | _, _, .call (ps := ps) (r := r) name body args, _, tm, ρ, _, n, d =>
    let P := ctxSize ps
    let ρc := paramLocs body.wordParam ps 0 0
    let q := slotsIn ρc
    seqM (emitM (.tick (.call (ctxWords ps + width r))))
      (seqM (emitM (argsPass body.wordParam args ρ n 0))
      (seqM (emitM (.bin .add RX (.slot BP) (.imm (UInt64.ofNat n))))
      (if body.Conf (.word (FR + q)) then
        seqM (callM T ⟨name, .word (FR + q), ρc, P + r.size, P, FR + q + max r.slotN body.slotNeed,
              retSlots (FR + q) r.slotN⟩
            (lowerTA T body body.sbt (.word (FR + q)) ρc q (P + r.size) P)
            (callOps body.wordParam ps) (match tm with | .word k => k | _ => REXT))
          (emitM (match tm with
           | .word _ => .skip
           | _ => stSlots (scalarWidth r.size) (.slot BP) d REXT r.slotN))
      else
        seqM (callM T ⟨name, .none, ρc, P + r.size, P, FR + q + body.slotNeed, []⟩
            (lowerTA T body body.sbt .none ρc q (P + r.size) P) (callOps body.wordParam ps) 0)
          (emitM (match tm with
           | .word k => ldSlots (scalarWidth r.size) k (.slot BP) (n + P) r.slotN
           | _ => copyM (n + P) d r.size)))))
  | _, _, .match_ (ε := ε) (α := α) s eE eO, an, tm, ρ, sρ, n, d =>
    let S := (Ty.result ε α).size
    let po := payloadOff (Data.shape (Except ε.carrier α.carrier))
    let ls := scrutLoc s ρ n
    let n' := n + S
    match s.slotOf ρ with
    | some k =>
      seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (iteM (.slot RT)
          (slotArmM (an.b 1) α (FR + sρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerTA T eO (an.c 1) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + α.size) d)
          (slotArmM (an.b 0) ε (FR + sρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerTA T eE (an.c 0) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + ε.size) d)))
    | none =>
    seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (scrutPre s ρ n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (iteM (.slot RT)
        (memArmM (an.b 1) α (FR + sρ) BP (ls + po) n'
          fun l => lowerTA T eO (an.c 1) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + α.size) d)
        (memArmM (an.b 0) ε (FR + sρ) BP (ls + po) n'
          fun l => lowerTA T eE (an.c 0) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + ε.size) d))))
  | _, _, .extMut sig args k, an, tm, ρ, sρ, n, d =>
    let r := extArgs args ρ REXT
    seqM (emitM (.tick (.ext args.depth args.slices))) (seqM (emitM r.1)
      (if an.b 0 then
        seqM (emitM (.ext sig.sym sig.noreturn (FR + sρ) r.2))
          (lowerTA T k (an.c 0) tm.up (.slot n (FR + sρ) 1 :: ρ) (Loc.nw (.slot n (FR + sρ) 1) + sρ) (n + 8) d)
      else seqM (emitM (.ext sig.sym sig.noreturn RX r.2))
        (seqM (emitM (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RX)))
          (lowerTA T k (an.c 0) tm.up (.own n :: ρ) (Loc.nw (.own n) + sρ) (n + 8) d))))
  | _, _, .assign (t := t) p a k, an, tm, ρ, sρ, n, d =>
    match p.slotOf ρ with
    | some x => seqM (emitM (.tick (.mem p.depth (width t))))
      (seqM (emitM (atomSlots a ρ x (ρ.getD p.root default).nw)) (lowerTA T k (an.c 0) tm ρ sρ n d))
    | none =>
      match p.slotField ρ with
      | some (K, nw) =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (atomSlotsS a ρ K (min t.slotN nw)))
          (lowerTA T k (an.c 0) tm ρ sρ n d))
      | none =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (atomTo a ρ n))
          (seqM (emitM (placeWrite p ρ n)) (lowerTA T k (an.c 0) tm ρ sρ n d)))
  | _, _, .case (t := t) (p := pt) (q := qt) s sp eP eQ, an, tm, ρ, sρ, n, d =>
    let po := payloadOff t.data.shape
    let ls := scrutLoc s ρ n
    let n' := n + t.size
    match s.slotOf ρ with
    | some k =>
      seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
        (iteM (.slot RX)
          (slotArmM (an.b 0) pt (FR + sρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerTA T eP (an.c 0) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + pt.size) d)
          (slotArmM (an.b 1) qt (FR + sρ) (k + sp.restOff) (s.slotNw ρ - sp.restOff) n'
            fun l => lowerTA T eQ (an.c 1) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + qt.size) d))))
    | none =>
    seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (scrutPre s ρ n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
      (iteM (.slot RX)
        (memArmM (an.b 0) pt (FR + sρ) BP (ls + po) n'
          fun l => lowerTA T eP (an.c 0) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + pt.size) d)
        (restArmM sp.mode (an.b 1) qt (FR + sρ) sp.tag ls po n'
          fun l => lowerTA T eQ (an.c 1) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n' + qt.size) d)))))
  | _, _, .put (t := t) p i a k, an, tm, ρ, sρ, n, d =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t)))) (seqM (emitM (atomTo a ρ n))
      (seqM (emitM (placeAddr p ρ)) (seqM (emitM (elemAddr i ρ t.size))
        (seqM (emitM (copyB (.slot BP) n (.slot RA) 0 t.size)) (lowerTA T k (an.c 0) tm ρ sρ n d)))))
  | _, _, .take (t := t) (dflt := _) p i k, an, tm, ρ, sρ, n, d =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t))))
      (seqM (emitM (placeAddr p ρ)) (seqM (emitM (elemAddr i ρ t.size))
        (memArmM (an.b 0) t (FR + sρ) RA 0 n fun l => lowerTA T k (an.c 0) tm.up (l :: ρ) (Loc.nw (l) + sρ) (n + t.size) d)))
  | _, _, .borrowShr (u := u) p body k, an, tm, ρ, sρ, n, d =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (placeAddr p ρ))
      (seqM (emitM (refStore p ρ n))
      (seqM (lowerTA T body (an.c 0) .none (p.refLoc n :: ρ) (Loc.nw (p.refLoc n) + sρ) (n + p.slotW + u.size) (n + p.slotW))
        (lowerTA T k (an.c 1) tm.up (.own (n + p.slotW) :: ρ) (Loc.nw (.own (n + p.slotW)) + sρ) (n + p.slotW + u.size) d))))
  | _, _, .borrowMut (t := t) (u := u) p body k, an, tm, ρ, sρ, n, d =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (placeAddr p ρ))
      (seqM (emitM (refStore p ρ n))
      (seqM (lowerTA T body (an.c 0) (borrowTl u t) (p.refLoc n :: ρ) (Loc.nw (p.refLoc n) + sρ) (n + p.slotW + u.size) (n + p.slotW))
        (lowerTA T k (an.c 1) tm.up (.own (n + p.slotW) :: ρ) (Loc.nw (.own (n + p.slotW)) + sρ) (n + p.slotW + u.size) d))))
  | _, _, .callRef (r := r) name _ body args k, an, tm, ρ, sρ, n, d =>
    let cs := callConv body args
    let P := args.frame cs
    seqM (emitM (.tick (.callR args.depth args.refs args.ownWords)))
      (seqM (emitM (rargsPass args cs ρ n))
      (seqM (emitM (.bin .add RX (.slot BP) (.imm (UInt64.ofNat n))))
      (seqM (callM T ⟨name, callTl r args, args.locs cs 0, P + r.size, P, FR + body.slotNeed, []⟩
          (lowerTA T body body.sbt (callTl r args) (args.locs cs 0) (slotsIn (args.locs cs 0)) (P + r.size) P) [.slot RX] 0)
        (lowerTA T k (an.c 0) tm.up (.own (n + P) :: ρ) (Loc.nw (.own (n + P)) + sρ) (n + P + r.size) d))))
  | _, _, .loop (s := s) N cs init c body k, an, tm, ρ, sρ, n, d =>
    let a := n + s.size
    let m := a + 17 + s.size
    let la := accLoc (Exp.accSlot c body k) ρ n s.slotN
    let lc := cntLoc (Exp.cntSlot c body) (la :: ρ) a
    let ρ' := lc :: la :: ρ
    let tmc := flagTl c (FR + slotsIn ρ')
    let tmb := bodyTl cs c body k (FR + slotsIn ρ')
    seqM (emitM (.tick (.loop (width s)))) (seqM (emitM (accInit la init ρ))
      (seqM (emitM (cntInit lc a))
      (seqM (whileM
        (seqM (emitM (cntTest lc a N))
            (iteM (.slot RX)
              (seqM (emitM (cntEnter lc a))
                (seqM (lowerTA T c (an.c 0) tmc ρ' (slotsIn ρ') m (a + 16))
                  (seqM (emitM (flagLoad tmc a))
                    (emitM (.ite (.slot RX) .skip (.tick (.iter (width s))))))))
              (emitM .skip)))
        (.slot RX)
        (seqM (emitM (.tick (.iter (width s)))) (seqM (lowerTA T body (an.c 1) tmb ρ' (slotsIn ρ') m (a + 17))
          (emitM (.seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a))))))
        (lowerTA T k (an.c 2) tm.up (la :: ρ) (Loc.nw (la) + sρ) a d))))
  | _, _, e, _, tm, ρ, _, n, d => emitM (lowerM e tm ρ n d)

theorem lowerTA_eq (T : FnTable) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ tm ρ n d, lowerTA T e e.sbt tm ρ (slotsIn ρ) n d = lowerT T e tm ρ n d := by
  induction e <;> intro tm ρ n d <;> simp only [lowerTA, lowerT, Exp.sbt, SBT.b, SBT.c,
    List.getD_cons_zero, List.getD_cons_succ, slotsIn_cons', *] <;> rfl

/-- `lowerT` with the answers of `slotBind` computed in one pass. -/
def lowerTFast (T : FnTable) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (tm : Tl) (ρ : List Loc)
    (n d : Nat) : LM :=
  lowerTA T e e.sbt tm ρ (slotsIn ρ) n d

@[csimp] theorem lowerT_eq_fast : @lowerT = @lowerTFast := by
  funext T Γ t e tm ρ n d; exact (lowerTA_eq T e tm ρ n d).symm

/-- `stepCode` into the table form. -/
def stepCodeT (T : FnTable) (p : Program) : LM :=
  let S := p.State.size
  if p.step.Conf (.whole 0) then lowerT T p.step (.whole 0) [.own 0] S 0
  else seqM (lowerT T p.step .none [.own 0] (S + S) S) (emitM (copyM S 0 S))

/-- The main code of `lowerProg` into the table form. -/
def mainT (T : FnTable) (p : Program) : LM :=
  seqM (lowerT T p.init .none [] p.State.size 0) (whileM (emitM .skip) (.imm 1) (stepCodeT T p))

/-- The table form of the lowered program, with each callee of the table lowered once per key. -/
def hoistTab (T : FnTable) (p : Program) : Tab.Prog :=
  let r := mainT T p ⟨⟨#[], ∅⟩, ∅⟩
  ⟨nameFns r.2.t.fns.toList, r.1, FR + max p.init.slotNeed p.step.slotNeed⟩

end Flat

end Millipede
