module

public import Millipede.Compile.LowerSimFresh

/-!
# Flat-statement Hoare logic with explicit write-footprints

This module layers `Reaches`, `Ends`, and a compositional Hoare calculus `FlatSpec` directly over
`Flat.Stmt`, tracking explicit slot write-footprints, memory modification, and cost increments in
`FramePreserved`. Straight-line register blocks discharge via `FlatSpec.of_isPure`, counted loops
via `FlatSpec.loopCount`, address-slot advances via `FlatSpec.advance`, and piece-tiled byte
traversals via `FlatSpec.pieces`.

`Reaches` and `Ends` record normal and exiting `Flat.exec` runs. `Footprint` and `FramePreserved`
track unmodified slots, `dataAddr`, `mem`, `world`, and `cost`, bridging to `OnlyFresh` via
`FramePreserved.toOnlyFresh`, `OnlyFresh.toFramePreserved`, and `FlatRun.toFreshMem`. `execPure`,
`isPure`, `runPure`, and `pureWrites` evaluate straight-line register blocks. `FlatRun`,
`FlatSpec`, `LoopCountSpec`, `TiledSpec`, and `FreshPhase.*` package Hoare rules for sequencing,
branching, framing, loops, tiled byte pieces, and fresh phases.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
-- Shared word width and Flat execution context across execution and Hoare rules.
variable {w : Nat} {ctx : Flat.Ctx w}
-- Shared Flat states, outcomes, and statements across execution rules.
variable {st st' mid stF : Flat.State w} {out : Flat.Outcome w} {a b s code : Flat.Stmt}

/-! ## Frame slot and operand helpers -/

/-- Reading slot `m` after updating slot `n` returns `v` when `m = n` and the prior value
otherwise, directly from `Flat.Frame.set`. -/
@[simp]
public theorem Frame.set_slots {w : Nat} (frame : Flat.Frame w) (n m : Nat) (v : Word w) :
    (frame.set n v).slots m = if m = n then v else frame.slots m :=
  rfl

/-- Updating a frame slot leaves `dataAddr` unchanged, directly from `Flat.Frame.set`. -/
@[simp]
public theorem Frame.set_dataAddr {w : Nat} (frame : Flat.Frame w) (n : Nat) (v : Word w) :
    (frame.set n v).dataAddr = frame.dataAddr :=
  rfl

/-- Reading back the slot just written to a frame returns the written value, by `Frame.set_slots`. -/
public theorem set_slots_self {f : Flat.Frame w} {s : Nat} {v : Word w} :
    (f.set s v).slots s = v := by simp [Frame.set_slots]

/-- Reading any distinct slot from a frame after a write preserves its previous value, by
`Frame.set_slots`. -/
public theorem set_slots_ne {f : Flat.Frame w} {s k : Nat} {v : Word w} (h : k ≠ s) :
    (f.set s v).slots k = f.slots k := by simp [Frame.set_slots, h]

/-- Two frames that agree on every slot mentioned in `op` evaluate `op` identically. -/
private theorem operand_eval_congr {f₁ f₂ : Flat.Frame w} (op : Flat.Operand)
    (h : ∀ m ∈ operandSlots op, f₁.slots m = f₂.slots m) : op.eval f₁ = op.eval f₂ := by
  cases op with
  | imm _ => rfl
  | slot k => exact h k (by simp [operandSlots])

/-- Updating a slot distinct from every slot in `operandSlots op` preserves `op.eval`, by
congruence on operand slots. -/
public theorem operand_eval_set_ne {f : Flat.Frame w} {op : Flat.Operand} {k : Nat} {v : Word w}
    (hne : ∀ m ∈ operandSlots op, m ≠ k) : op.eval (f.set k v) = op.eval f :=
  operand_eval_congr op fun m hm => set_slots_ne (hne m hm)

/-- Updating a slot at or above an operand's slot bound preserves `op.eval`, because every operand
slot lies strictly below the written slot. -/
public theorem operand_eval_set_ge {f : Flat.Frame w} {op : Flat.Operand} {n k : Nat} {v : Word w}
    (hbel : ∀ m ∈ operandSlots op, m < n) (hge : n ≤ k) : op.eval (f.set k v) = op.eval f :=
  operand_eval_set_ne fun m hm => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hbel m hm) hge)

/-- Updating a slot absent from `operandSlots op` preserves `op.eval`, because the written slot
differs from every operand slot. -/
public theorem operand_eval_set_not_mem {f : Flat.Frame w} {op : Flat.Operand} {k : Nat}
    {v : Word w} (hnot : k ∉ operandSlots op) : op.eval (f.set k v) = op.eval f :=
  operand_eval_set_ne fun _ hm heq => by
    subst heq
    exact hnot hm

/-! ## Runs that fall through and runs that exit -/

/-- Some run of the Flat statement `code` from `st` falls through to `st'`. -/
@[expose]
public def Reaches {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st st' : Flat.State w) : Prop :=
  ∃ fuel, Flat.exec ctx fuel code st = .normal st'

/-- Composes two sequential `Reaches` steps into one `Reaches` over `.seq`, using
`exec_seq_normal`. -/
public theorem Reaches.seq (first : Reaches ctx a st mid) (second : Reaches ctx b mid st') :
    Reaches ctx (.seq a b) st st' :=
  let ⟨f₁, e₁⟩ := first
  let ⟨f₂, e₂⟩ := second
  ⟨_, exec_seq_normal ⟨⟨ctx, a, st⟩, b, f₁, f₂, mid, .normal st'⟩ e₁ e₂ (by simp)⟩

/-- Executing `skip` reaches the same Flat state in one fuel step. -/
public theorem Reaches.skip (st : Flat.State w) : Reaches ctx .skip st st :=
  ⟨1, rfl⟩

/-- A run from a state with `d` more cost reaches the state with `d` more cost, by
`exec_addCost`. -/
public theorem Reaches.addCost (h : Reaches ctx a st st') (d : Nat) :
    Reaches ctx a { st with cost := st.cost + d } { st' with cost := st'.cost + d } :=
  let ⟨fuel, e⟩ := h
  ⟨fuel, by
    rw [exec_addCost, e]
    rfl⟩

/-- Reaching `st'` via `skip` implies `st' = st`, by unfolding `Flat.exec`. -/
public theorem Reaches.skip_inv : Reaches ctx .skip st st' → st' = st
  | ⟨_ + 1, h⟩ => by
    simp only [Flat.exec, Flat.execSimple] at h
    cases h
    rfl

/-- Prepends a statement `s` to a `Reaches` derivation over `seqs ss`, splitting on whether `ss`
is empty. -/
public theorem Reaches.seqs_cons {ss : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Reaches ctx (seqs ss) mid st') : Reaches ctx (seqs (s :: ss)) st st' := by
  cases ss with
  | nil =>
    rw [rest.skip_inv]
    exact first
  | cons _ _ => exact first.seq rest

/-- Some run of the Flat statement `code` from `st` ends with `out`, which is not running out of
fuel. -/
@[expose]
public def Ends {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st : Flat.State w)
    (out : Flat.Outcome w) : Prop :=
  out ≠ .outOfFuel ∧ ∃ fuel, Flat.exec ctx fuel code st = out

/-- Reaching `st'` normally is a special case of `Ends` with `.normal st'`, because `.normal`
differs from `.outOfFuel`. -/
public theorem Reaches.ends {code : Flat.Stmt} {st st' : Flat.State w}
    (h : Reaches ctx code st st') : Ends ctx code st (.normal st') :=
  ⟨by simp, h⟩

/-- Composes a normal `Reaches` prefix with an `Ends` suffix in a `.seq`, using
`exec_seq_normal`. -/
public theorem Ends.seq_normal (first : Reaches ctx a st mid) (second : Ends ctx b mid out) :
    Ends ctx (.seq a b) st out :=
  let ⟨f₁, e₁⟩ := first
  let ⟨fueled, f₂, e₂⟩ := second
  ⟨fueled, _, exec_seq_normal ⟨⟨ctx, a, st⟩, b, f₁, f₂, mid, out⟩ e₁ e₂ fueled⟩

/-- Prepends a normal `Reaches` step to an `Ends` derivation over a nonempty `seqs`, via
`Ends.seq_normal`. -/
public theorem Ends.seqs_cons {s y : Flat.Stmt} {ys : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Ends ctx (seqs (y :: ys)) mid out) : Ends ctx (seqs (s :: y :: ys)) st out :=
  Ends.seq_normal first rest

/-- When the first statement of `seqs` exits abnormally, the sequence ends with that outcome, by
`exec_seq_stop`. -/
public theorem Ends.seqs_stop {ys : List Flat.Stmt} (first : Ends ctx s st out)
    (stops : ∀ mid, out ≠ .normal mid) : Ends ctx (seqs (s :: ys)) st out := by
  cases ys with
  | nil => exact first
  | cons y ys' =>
    let ⟨fueled, f, e⟩ := first
    exact ⟨fueled, _, exec_seq_stop ⟨⟨ctx, s, st⟩, seqs (y :: ys'), f, out⟩ e stops⟩

/-- Executing `br depth` ends immediately with `.branch depth st` in one fuel step. -/
public theorem Ends.br (st : Flat.State w) (depth : Nat) :
    Ends ctx (.br depth) st (.branch depth st) :=
  ⟨by simp, 1, rfl⟩

/-- When the condition of `ite` evaluates to zero, the `ite` ends as its else branch does, by
unfolding `Flat.exec`. -/
public theorem Ends.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Ends ctx b st out) : Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h
  ⟨fueled, fuel + 1, by simpa only [Flat.exec, zero, ↓reduceIte]⟩

/-- When the condition of `ite` is nonzero, the `ite` reaches what its then branch reaches, by
unfolding `Flat.exec`. -/
public theorem Reaches.ite_true {cond : Flat.Operand} (nonzero : cond.eval st.frame ≠ 0)
    (h : Reaches ctx a st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by simpa only [Flat.exec, nonzero, ↓reduceIte]⟩

/-- When the condition of `ite` is zero, the `ite` reaches what its else branch reaches, by
unfolding `Flat.exec`. -/
public theorem Reaches.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Reaches ctx b st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by simpa only [Flat.exec, zero, ↓reduceIte]⟩

/-- Composes a normal `Reaches` prefix over `seqs xs` with an `Ends` suffix over nonempty
`seqs ys`, by induction on `xs`. -/
public theorem Ends.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Ends ctx (seqs ys) mid out) (nonempty : ys ≠ []) :
    Ends ctx (seqs (xs ++ ys)) st out := by
  induction xs generalizing st with
  | nil => rwa [(first : Reaches ctx .skip st mid).skip_inv] at second
  | cons x xs ih =>
    match xs, first with
    | [], first =>
      obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil nonempty
      exact Ends.seqs_cons first second
    | y :: ys', ⟨fuel + 1, h⟩ =>
      simp only [seqs, Flat.exec] at h
      split at h
      · exact Ends.seqs_cons ⟨fuel, ‹_›⟩ (ih ⟨fuel, h⟩)
      · next _ hne => exact False.elim (hne mid h)

/-- Composes two normal `Reaches` derivations over concatenated `seqs` lists, via
`Ends.seqs_append`. -/
public theorem Reaches.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Reaches ctx (seqs ys) mid st') : Reaches ctx (seqs (xs ++ ys)) st st' := by
  cases ys with
  | nil =>
    rw [(second : Reaches ctx .skip mid st').skip_inv, List.append_nil]
    exact first
  | cons => exact (Ends.seqs_append first second.ends (by simp)).2

/-- Executing `tick n` increments the Flat state cost by `n` in one fuel step. -/
public theorem Reaches.tick (st : Flat.State w) (n : Nat) :
    Reaches ctx (.tick n) st { st with cost := st.cost + n } :=
  ⟨1, rfl⟩

/-- Executing `mov` updates the destination slot with the evaluated source operand in one step. -/
public theorem Reaches.mov (st : Flat.State w) (dst : Nat) (src : Flat.Operand) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst (src.eval st.frame) } :=
  ⟨1, rfl⟩

/-- Executing `bin` stores the evaluated binary operation result in the destination slot in one
step. -/
public theorem Reaches.bin (st : Flat.State w) (dst : Nat) (op : Flat.BinOp)
    (lhs rhs : Flat.Operand) :
    Reaches ctx (.bin dst op lhs rhs) st
      { st with frame := st.frame.set dst (op.eval (lhs.eval st.frame) (rhs.eval st.frame)) } :=
  ⟨1, rfl⟩

/-- Executing `frameAddr` writes `dataAddr + offset` into the destination slot in one step. -/
public theorem Reaches.frameAddr (st : Flat.State w) (dst offset : Nat) :
    Reaches ctx (.frameAddr dst offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.frame.dataAddr + offset)) } :=
  ⟨1, rfl⟩

/-- Executing `load` from a readable address writes the loaded little-endian word to `dst`, by
unfolding `Flat.exec` and `loadWord`. -/
public theorem Reaches.load {dst : Nat} {width : Flat.Width} {base : Flat.Operand}
    {offset addr : Nat} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (readable : st.mem.readable addr width.bytes = true) :
    Reaches ctx (.load dst width base offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.mem.readNat addr width.bytes)) } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, loadWord, at_, readable]⟩

/-- Executing `store` to a writable address writes the source operand bytes into memory, by
unfolding `Flat.exec` and `storeWord`. -/
public theorem Reaches.store {width : Flat.Width} {base : Flat.Operand} {offset addr : Nat}
    {src : Flat.Operand} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (writable : st.mem.writable addr width.bytes = true) :
    Reaches ctx (.store width base offset src) st
      { st with mem := st.mem.writeNat addr width.bytes (src.eval st.frame).toNat } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, storeWord, at_, writable]⟩

/-- How a `block` ends when its body ends with `out`. -/
@[expose]
public def blockExit : Flat.Outcome w → Flat.Outcome w
  | .branch 0 st => .normal st
  | .branch (d + 1) st => .branch d st
  | out => out

/-- How a `loop` ends when its body ends with `out`, which is not `br 0`. -/
@[expose]
public def loopExit : Flat.Outcome w → Flat.Outcome w
  | .branch (d + 1) st => .branch d st
  | out => out

/-- Wrapping a statement that ends with `out` in a `block` ends with `blockExit out`, by case
analysis on `out`. -/
public theorem Ends.block {body : Flat.Stmt} (h : Ends ctx body st out) :
    Ends ctx (.block body) st (blockExit out) := by
  obtain ⟨fueled, fuel, e⟩ := h
  cases out with
  | outOfFuel => exact absurd rfl fueled
  | branch d _ =>
    cases d <;> exact ⟨by simp [blockExit], fuel + 1, by simp [blockExit, Flat.exec, e]⟩
  | _ => exact ⟨by simp [blockExit], fuel + 1, by simp [blockExit, Flat.exec, e]⟩

/-- When a loop body exits without `br 0`, the loop ends with `loopExit out`. -/
private theorem loopExit_step {body : Flat.Stmt} (h : Ends ctx body st out)
    (ne : ∀ st', out ≠ .branch 0 st') : Ends ctx (.loop body) st (loopExit out) := by
  obtain ⟨fueled, fuel, e⟩ := h
  cases out with
  | outOfFuel => exact absurd rfl fueled
  | branch d _ =>
    cases d with
    | zero => exact absurd rfl (ne _)
    | succ _ => exact ⟨by simp [loopExit], fuel + 1, by simp [loopExit, Flat.exec, e]⟩
  | _ => exact ⟨by simp [loopExit], fuel + 1, by simp [loopExit, Flat.exec, e]⟩

/-- Bounded-iteration induction helper proving `Ends.loop`. -/
private theorem Ends.loop_aux {body : Flat.Stmt} (inv : Nat → Flat.State w → Prop)
    (done : Flat.Outcome w → Prop) (count : Nat)
    (step :
      ∀ i st,
        i ≤ count →
          inv i st →
          (i < count ∧ ∃ st', Ends ctx body st (.branch 0 st') ∧ inv (i + 1) st') ∨
            ∃ out, Ends ctx body st out ∧ (∀ st', out ≠ .branch 0 st') ∧ done out) :
    ∀ k i st,
      count - i = k →
        i ≤ count → inv i st → ∃ out, Ends ctx (.loop body) st (loopExit out) ∧ done out
  | 0, i, st, _, le, holds => by
    rcases step i st le holds with hCont | ⟨out, hExit⟩
    · have := hCont.1
      omega
    exact ⟨out, loopExit_step hExit.1 hExit.2.1, hExit.2.2⟩
  | k + 1, i, st, _, le, holds => by
    rcases step i st le holds with hCont | ⟨out, hExit⟩
    · obtain ⟨st', hBodyEnds, next⟩ := hCont.2
      obtain ⟨_, fuel, e⟩ := hBodyEnds
      obtain ⟨out, hEnds, ok⟩ :=
        Ends.loop_aux inv done count step k (i + 1) st' (by omega) (by omega) next
      obtain ⟨fueled, fuel', e'⟩ := hEnds
      have hBody := exec_more (input := ⟨ctx, body, st⟩) e (by simp) (Nat.le_max_left fuel fuel')
      have hLoop :=
        exec_more (input := ⟨ctx, .loop body, st'⟩) e' fueled (Nat.le_max_right fuel fuel')
      exact ⟨out, ⟨fueled, max fuel fuel' + 1, by simpa only [Flat.exec, hBody] using hLoop⟩, ok⟩
    · exact ⟨out, loopExit_step hExit.1 hExit.2.1, hExit.2.2⟩

/-- A `loop` whose body either runs an iteration by `br 0` from `inv i` to `inv (i + 1)` while
`i < count`, or ends some other way that `done` accepts, ends that way, by induction on
`count - i`. -/
public theorem Ends.loop {body : Flat.Stmt} (inv : Nat → Flat.State w → Prop)
    (done : Flat.Outcome w → Prop) (count : Nat)
    (step :
      ∀ i st,
        i ≤ count →
          inv i st →
          (i < count ∧ ∃ st', Ends ctx body st (.branch 0 st') ∧ inv (i + 1) st') ∨
            ∃ out, Ends ctx body st out ∧ (∀ st', out ≠ .branch 0 st') ∧ done out) :
    ∀ i st, i ≤ count → inv i st → ∃ out, Ends ctx (.loop body) st (loopExit out) ∧ done out :=
  fun i st le holds => Ends.loop_aux inv done count step (count - i) i st rfl le holds

/-! ## Explicit write-footprints and frame preservation -/

/-- Write-footprint specifying which slots and whether memory may be modified by a `Flat` step.
This is data. -/
public structure Footprint where
  /-- predicate identifying slot indices that may be overwritten -/
  slots : Nat → Prop
  /-- whether memory writes are permitted -/
  memMod : Bool := false

-- Shared write-footprint across `FramePreserved` and `FlatSpec` rules.
variable {fp : Footprint}

/-- Footprint permitting writes only to fresh temporary slots at or above `n`. -/
@[expose]
public def Footprint.fresh (n : Nat) : Footprint :=
  ⟨fun k => n ≤ k, false⟩

/-- Footprint permitting memory writes and writes to fresh temporary slots at or above `n`. -/
@[expose]
public def Footprint.freshMem (n : Nat) : Footprint :=
  ⟨fun k => n ≤ k, true⟩

/-- Footprint permitting writes to one destination slot `dst` and fresh slots at or above `n`. -/
@[expose]
public def Footprint.slot (n dst : Nat) : Footprint :=
  ⟨fun k => k = dst ∨ n ≤ k, false⟩

/-- Footprint permitting writes to two destination slots `(dstLo, dstHi)` and fresh slots at or
above `n`. -/
@[expose]
public def Footprint.pair (n dstLo dstHi : Nat) : Footprint :=
  ⟨fun k => k = dstLo ∨ k = dstHi ∨ n ≤ k, false⟩

/-- Inclusion order between two write-footprints. This is proof-only evidence. -/
public structure Footprint.Le (fp₁ fp₂ : Footprint) : Prop where
  /-- every slot writable in `fp₁` is writable in `fp₂` -/
  slots : ∀ k, fp₁.slots k → fp₂.slots k
  /-- memory writability in `fp₁` implies memory writability in `fp₂` -/
  mem : fp₁.memMod = true → fp₂.memMod = true

/-- Preservation of unmodified Flat state components across an execution step. `fp` describes the
permitted slot and memory writes, and `costDelta` records the exact cost increment. This is
proof-only evidence. -/
public structure FramePreserved (fp : Footprint) (costDelta : Nat) (st st' : Flat.State w) :
    Prop where
  /-- every slot outside `fp.slots` keeps its original word -/
  slots : ∀ k, ¬fp.slots k → st'.frame.slots k = st.frame.slots k
  /-- frame data address is unchanged -/
  dataAddr : st'.frame.dataAddr = st.frame.dataAddr
  /-- memory is unchanged whenever `fp.memMod = false` -/
  mem : fp.memMod = false → st'.mem = st.mem
  /-- external world is unchanged -/
  world : st'.world = st.world
  /-- cost increases by `costDelta` -/
  cost : st'.cost = st.cost + costDelta

/-- Reflexivity of `FramePreserved` with zero cost delta. -/
private theorem FramePreserved.refl (fp : Footprint) (st : Flat.State w) :
    FramePreserved fp 0 st st :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- Transitivity of `FramePreserved` on the same footprint, summing cost increments. -/
private theorem FramePreserved.trans {d₁ d₂ : Nat} {st₀ st₁ st₂ : Flat.State w}
    (h₁ : FramePreserved fp d₁ st₀ st₁) (h₂ : FramePreserved fp d₂ st₁ st₂) :
    FramePreserved fp (d₁ + d₂) st₀ st₂ :=
  ⟨fun k hk => (h₂.slots k hk).trans (h₁.slots k hk), h₂.dataAddr.trans h₁.dataAddr, fun hm =>
    (h₂.mem hm).trans (h₁.mem hm), h₂.world.trans h₁.world, by rw [h₂.cost, h₁.cost, Nat.add_assoc]⟩

/-- Weakens the write-footprint or rewrites the cost delta of a `FramePreserved` witness, by
monotonicity of `Footprint.Le`. -/
public theorem FramePreserved.mono {fp₁ fp₂ : Footprint} {d₁ d₂ : Nat} {st st' : Flat.State w}
    (h : FramePreserved fp₁ d₁ st st') (hLe : fp₁.Le fp₂) (hCost : d₁ = d₂) :
    FramePreserved fp₂ d₂ st st' :=
  ⟨fun k hk => h.slots k (fun h1 => hk (hLe.slots k h1)), h.dataAddr, fun hm =>
    h.mem
      (by
        cases h1 : fp₁.memMod
        · rfl
        · exact
            absurd (hLe.mem h1)
              (by
                rw [hm]
                decide)),
    h.world, by rw [← hCost, h.cost]⟩

/-- Writing a slot inside `fp.slots` preserves all other state components. -/
private theorem FramePreserved.set {dst : Nat} {v : Word w} (hMod : fp.slots dst) :
    FramePreserved fp 0 st { st with frame := st.frame.set dst v } :=
  ⟨fun _ hk =>
    set_slots_ne fun heq => by
      subst heq
      exact hk hMod,
    rfl, fun _ => rfl, rfl, rfl⟩

/-- Any operand whose slots lie outside `fp.slots` evaluates identically before and after a
`FramePreserved` transition, by `operand_eval_congr`. -/
public theorem FramePreserved.eval_eq {d : Nat} (h : FramePreserved fp d st st') {op : Flat.Operand}
    (hDisj : ∀ m ∈ operandSlots op, ¬fp.slots m) : op.eval st'.frame = op.eval st.frame :=
  operand_eval_congr op fun m hm => h.slots m (hDisj m hm)

/-- Bridges a fresh-slot zero-cost `FramePreserved` witness directly into `OnlyFresh`, by
unfolding `Footprint.fresh`. -/
public theorem FramePreserved.toOnlyFresh {alloc : Alloc}
    (h : FramePreserved (Footprint.fresh alloc.nextSlot) 0 st st') : OnlyFresh alloc st st' :=
  ⟨fun k hk =>
    h.slots k
      (by
        simp only [Footprint.fresh]
        omega),
    h.dataAddr, h.mem rfl, h.world, by simpa using h.cost⟩

/-- Bridges an `OnlyFresh` witness into `FramePreserved` on `Footprint.fresh alloc.nextSlot`, by
unfolding `Footprint.fresh`. -/
public theorem OnlyFresh.toFramePreserved {alloc : Alloc} (h : OnlyFresh alloc st st') :
    FramePreserved (Footprint.fresh alloc.nextSlot) 0 st st' :=
  ⟨fun k hk =>
    h.slots k
      (by
        simp only [Footprint.fresh] at hk
        omega),
    h.dataAddr, fun _ => h.mem, h.world, by simpa using h.cost⟩

/-! ## Pure straight-line register execution -/

/-- Runs a straight-line register-only `Flat.Stmt` on a frame. -/
@[expose]
public def execPure (fr : Flat.Frame w) : Flat.Stmt → Option (Flat.Frame w)
  | .skip => some fr
  | .mov dst src => some (fr.set dst (src.eval fr))
  | .bin dst op lhs rhs => some (fr.set dst (op.eval (lhs.eval fr) (rhs.eval fr)))
  | .frameAddr dst off => some (fr.set dst (BitVec.ofNat w (fr.dataAddr + off)))
  | .seq first second => (execPure fr first).bind (execPure · second)
  | _ => none

/-- Lists the slot indices written by a straight-line register-only `Flat.Stmt`. -/
@[expose]
public def pureWrites : Flat.Stmt → List Nat
  | .mov dst _ => [dst]
  | .bin dst _ _ _ => [dst]
  | .frameAddr dst _ => [dst]
  | .seq first second => pureWrites first ++ pureWrites second
  | _ => []

/-- Checks whether a `Flat.Stmt` is a straight-line register-only block executable by `runPure`. -/
@[expose]
public def isPure : Flat.Stmt → Bool
  | .skip | .mov _ _ | .bin _ _ _ _ | .frameAddr _ _ => true
  | .seq first second => isPure first && isPure second
  | _ => false

/-- Executes a straight-line register-only `Flat.Stmt` directly on a frame, leaving non-pure
statements unchanged. -/
@[expose]
public def runPure (fr : Flat.Frame w) : Flat.Stmt → Flat.Frame w
  | .skip => fr
  | .mov dst src => fr.set dst (src.eval fr)
  | .bin dst op lhs rhs => fr.set dst (op.eval (lhs.eval fr) (rhs.eval fr))
  | .frameAddr dst off => fr.set dst (BitVec.ofNat w (fr.dataAddr + off))
  | .seq first second => runPure (runPure fr first) second
  | _ => fr

/-- A statement accepted by `isPure` always succeeds under `execPure` and yields `runPure`. -/
private theorem execPure_of_isPure {fr : Flat.Frame w} {code : Flat.Stmt}
    (hp : isPure code = true) : execPure fr code = some (runPure fr code) := by
  induction code generalizing fr with
  | skip
  | mov
  | bin
  | frameAddr => rfl
  | seq _ _ ihFirst ihSecond =>
    simp only [isPure, Bool.and_eq_true] at hp
    simp only [execPure, runPure, ihFirst hp.1, Option.bind_some, ihSecond hp.2]
  | _ => cases hp

/-- Any successful `execPure` run yields a `Reaches` derivation updating only the frame, by
induction on `code`. -/
public theorem Reaches.of_execPure {code : Flat.Stmt} {fr' : Flat.Frame w}
    (h : execPure st.frame code = some fr') : Reaches ctx code st { st with frame := fr' } := by
  induction code generalizing st fr' with
  | skip =>
    cases h
    exact Reaches.skip st
  | mov dst src =>
    cases h
    exact Reaches.mov st dst src
  | bin dst op lhs rhs =>
    cases h
    exact Reaches.bin st dst op lhs rhs
  | frameAddr dst off =>
    cases h
    exact Reaches.frameAddr st dst off
  | seq _ _ ihFirst
    ihSecond =>
    obtain ⟨frMid, hFirst, hSecond⟩ := Option.bind_eq_some_iff.1 h
    exact Reaches.seq (ihFirst hFirst) (ihSecond (st := { st with frame := frMid }) hSecond)
  | _ => cases h

/-- Straight-line register execution preserves `dataAddr` and every slot absent from
`pureWrites`. -/
private theorem execPure_spec {fr fr' : Flat.Frame w} {code : Flat.Stmt}
    (h : execPure fr code = some fr') :
    fr'.dataAddr = fr.dataAddr ∧ ∀ k, k ∉ pureWrites code → fr'.slots k = fr.slots k := by
  induction code generalizing fr fr' with
  | skip =>
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩
  | mov
  | bin
  | frameAddr =>
    cases h
    exact ⟨rfl, fun k hk => set_slots_ne (by simpa [pureWrites] using hk)⟩
  | seq _ _ ihFirst
    ihSecond =>
    obtain ⟨frMid, hFirst, hSecond⟩ := Option.bind_eq_some_iff.1 h
    have h₁ := ihFirst hFirst
    have h₂ := ihSecond hSecond
    refine ⟨h₂.1.trans h₁.1, fun k hk => ?_⟩
    simp only [pureWrites, List.mem_append, not_or] at hk
    exact (h₂.2 k hk.2).trans (h₁.2 k hk.1)
  | _ => cases h

/-- Any statement with `isPure code = true` reaches `runPure st.frame code`, via
`Reaches.of_execPure`. -/
public theorem Reaches.of_isPure {code : Flat.Stmt} (hp : isPure code = true) :
    Reaches ctx code st { st with frame := runPure st.frame code } :=
  Reaches.of_execPure (execPure_of_isPure hp)

/-- Any statement with `isPure code = true` whose writes lie in `fp.slots` satisfies
`FramePreserved`, via `execPure_spec`. -/
public theorem FramePreserved.of_isPure {code : Flat.Stmt} (hp : isPure code = true)
    (hw : ∀ d ∈ pureWrites code, fp.slots d) :
    FramePreserved fp 0 st { st with frame := runPure st.frame code } := by
  have hSpec := execPure_spec (execPure_of_isPure (fr := st.frame) hp)
  exact ⟨fun k hk => hSpec.2 k fun hmem => hk (hw k hmem), hSpec.1, fun _ => rfl, rfl, rfl⟩

/-! ## Hoare triples for Flat statements -/

/-- Execution outcome witnessing a `FlatSpec` transition from `st` to `st'`. This is proof-only
evidence. -/
public structure FlatRun (ctx : Flat.Ctx w) (fp : Footprint) (costDelta : Nat) (code : Flat.Stmt)
    (Q : Flat.State w → Prop) (st st' : Flat.State w) : Prop where
  /-- the statement reaches `st'` from `st` -/
  reach : Reaches ctx code st st'
  /-- unmodified state components are preserved according to `fp` and `costDelta` -/
  frame : FramePreserved fp costDelta st st'
  /-- the postcondition holds at `st'` -/
  post : Q st'

/-- Total-correctness Hoare triple for a Flat statement `code` with write-footprint `fp` and exact
cost increment `costDelta`. -/
@[expose]
public def FlatSpec (ctx : Flat.Ctx w) (fp : Footprint) (costDelta : Nat) (P : Flat.State w → Prop)
    (code : Flat.Stmt) (Q : Flat.State w → Prop) : Prop :=
  ∀ st, P st → ∃ st', FlatRun ctx fp costDelta code Q st st'

/-- Extracts an uncharged post-state satisfying `OnlyFresh` with `targetMem` from a `FlatRun`
over `Footprint.freshMem`, by resetting the cost field on the reached state. -/
public theorem FlatRun.toFreshMem {alloc : Alloc} {charged : Nat} {code : Flat.Stmt}
    {final : Flat.State w} {targetMem : Memory}
    (r :
      FlatRun ctx (Footprint.freshMem alloc.nextSlot) charged code (fun s => s.mem = targetMem) st
        final) :
    ∃ st',
      Reaches ctx code st { st' with cost := st'.cost + charged } ∧
        OnlyFresh alloc { st with mem := targetMem } st' := by
  refine
    ⟨{ final with cost := st.cost }, ?_, fun k hk =>
      r.frame.slots k
        (by
          simp only [Footprint.freshMem]
          omega),
      r.frame.dataAddr, r.post, r.frame.world, rfl⟩
  have hEq : ({ final with cost := st.cost + charged } : Flat.State w) = final := by
    cases final
    exact congrArg (Flat.State.mk _ _ _) r.frame.cost.symm
  simpa only [hEq] using r.reach

/-- Hoare rule for `.skip`, using `Reaches.skip` and `FramePreserved.refl`. -/
public theorem FlatSpec.skip {P : Flat.State w → Prop} : FlatSpec ctx fp 0 P .skip P := fun st hP =>
  ⟨st, Reaches.skip st, FramePreserved.refl fp st, hP⟩

/-- Hoare rule for `.tick n`, using `Reaches.tick`. -/
public theorem FlatSpec.tick {n : Nat} {Q : Flat.State w → Prop} :
    FlatSpec ctx fp n (fun st => Q { st with cost := st.cost + n }) (.tick n) Q := fun st hQ =>
  ⟨_, Reaches.tick st n, ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩, hQ⟩

/-- Hoare rule for `.mov`, requiring `dst` in the write-footprint and applying `Reaches.mov`. -/
public theorem FlatSpec.mov {dst : Nat} {src : Flat.Operand} {Q : Flat.State w → Prop}
    (hMod : fp.slots dst) :
    FlatSpec ctx fp 0 (fun st => Q { st with frame := st.frame.set dst (src.eval st.frame) })
      (.mov dst src) Q :=
  fun st hQ => ⟨_, Reaches.mov st dst src, FramePreserved.set hMod, hQ⟩

/-- Hoare sequencing rule over `seqs (s :: ss)`, composing `Reaches.seqs_cons` and
`FramePreserved.trans`. -/
public theorem FlatSpec.seqs_cons {d₁ d₂ : Nat} {P M Q : Flat.State w → Prop} {ss : List Flat.Stmt}
    (h₁ : FlatSpec ctx fp d₁ P s M) (h₂ : FlatSpec ctx fp d₂ M (seqs ss) Q) :
    FlatSpec ctx fp (d₁ + d₂) P (seqs (s :: ss)) Q := fun st hP =>
  let ⟨_, r₁⟩ := h₁ st hP
  let ⟨st', r₂⟩ := h₂ _ r₁.post
  ⟨st', Reaches.seqs_cons r₁.reach r₂.reach, r₁.frame.trans r₂.frame, r₂.post⟩

/-- Hoare sequencing rule over `seqs (xs ++ ys)`, composing `Reaches.seqs_append` and
`FramePreserved.trans`. -/
public theorem FlatSpec.seqs_append {d₁ d₂ : Nat} {P M Q : Flat.State w → Prop}
    {xs ys : List Flat.Stmt} (h₁ : FlatSpec ctx fp d₁ P (seqs xs) M)
    (h₂ : FlatSpec ctx fp d₂ M (seqs ys) Q) : FlatSpec ctx fp (d₁ + d₂) P (seqs (xs ++ ys)) Q :=
  fun st hP =>
    let ⟨_, r₁⟩ := h₁ st hP
    let ⟨st', r₂⟩ := h₂ _ r₁.post
    ⟨st', Reaches.seqs_append r₁.reach r₂.reach, r₁.frame.trans r₂.frame, r₂.post⟩

/-- Hoare conditional rule over `.ite`, dispatching on whether `cond` evaluates to zero. -/
public theorem FlatSpec.ite {d : Nat} {cond : Flat.Operand} {P Q : Flat.State w → Prop}
    (hTrue : FlatSpec ctx fp d (fun st => P st ∧ cond.eval st.frame ≠ 0) a Q)
    (hFalse : FlatSpec ctx fp d (fun st => P st ∧ cond.eval st.frame = 0) b Q) :
    FlatSpec ctx fp d P (.ite cond a b) Q := fun st hP => by
  by_cases hZero : cond.eval st.frame = 0
  · obtain ⟨st', r⟩ := hFalse st ⟨hP, hZero⟩
    exact ⟨st', Reaches.ite_false hZero r.reach, r.frame, r.post⟩
  · obtain ⟨st', r⟩ := hTrue st ⟨hP, hZero⟩
    exact ⟨st', Reaches.ite_true hZero r.reach, r.frame, r.post⟩

/-- Consequence rule strengthening the precondition and weakening the postcondition of a
`FlatSpec`. -/
public theorem FlatSpec.conseq {d : Nat} {P P' Q Q' : Flat.State w → Prop} {code : Flat.Stmt}
    (hSpec : FlatSpec ctx fp d P code Q) (hPre : ∀ st, P' st → P st) (hPost : ∀ st, Q st → Q' st) :
    FlatSpec ctx fp d P' code Q' := fun st hP' =>
  let ⟨st', r⟩ := hSpec st (hPre st hP')
  ⟨st', r.reach, r.frame, hPost st' r.post⟩

/-- Widens the write-footprint of a `FlatSpec`, by `FramePreserved.mono`. -/
public theorem FlatSpec.weaken {fp₁ fp₂ : Footprint} {d : Nat} {P Q : Flat.State w → Prop}
    {code : Flat.Stmt} (hSpec : FlatSpec ctx fp₁ d P code Q) (hLe : fp₁.Le fp₂) :
    FlatSpec ctx fp₂ d P code Q := fun st hP =>
  let ⟨st', r⟩ := hSpec st hP
  ⟨st', r.reach, r.frame.mono hLe rfl, r.post⟩

/-- Rewrites the cost delta of a `FlatSpec` along an equality `d₁ = d₂`. -/
public theorem FlatSpec.castCost {d₁ d₂ : Nat} {P Q : Flat.State w → Prop} {code : Flat.Stmt}
    (hSpec : FlatSpec ctx fp d₁ P code Q) (hCost : d₁ = d₂) : FlatSpec ctx fp d₂ P code Q := by
  subst hCost
  exact hSpec

/-- Frame rule conjoining any state invariant `R` preserved by `FramePreserved fp d`. -/
public theorem FlatSpec.frame {d : Nat} {P Q R : Flat.State w → Prop} {code : Flat.Stmt}
    (hSpec : FlatSpec ctx fp d P code Q)
    (hPres : ∀ st st', FramePreserved fp d st st' → R st → R st') :
    FlatSpec ctx fp d (fun st => P st ∧ R st) code (fun st => Q st ∧ R st) := fun st hPR =>
  let ⟨st', r⟩ := hSpec st hPR.1
  ⟨st', r.reach, r.frame, r.post, hPres st st' r.frame hPR.2⟩

/-- Lifts a straight-line register block accepted by `isPure` into a zero-cost `FlatSpec`, using
`Reaches.of_isPure` and `FramePreserved.of_isPure`. -/
public theorem FlatSpec.of_isPure {P Q : Flat.State w → Prop} {code : Flat.Stmt}
    (hp : isPure code = true) (hw : ∀ d ∈ pureWrites code, fp.slots d)
    (hPost : ∀ st, P st → Q { st with frame := runPure st.frame code }) :
    FlatSpec ctx fp 0 P code Q := fun st hP =>
  ⟨_, Reaches.of_isPure hp, FramePreserved.of_isPure hp hw, hPost st hP⟩

/-- Lifts a straight-line register-only `Flat.Stmt` accepted by `isPure` whose writes are all
fresh slots into a `FreshPhase`, via `FlatSpec.of_isPure` and `FramePreserved.toOnlyFresh`. -/
public theorem FreshPhase.of_isPure {a b : Alloc} {Q : Flat.State w → Prop}
    (hp : isPure code = true) (hw : ∀ d ∈ pureWrites code, a.nextSlot ≤ d)
    (hGrows : Alloc.Grows a b) (hPost : Q { stF with frame := runPure stF.frame code }) :
    FreshPhase ctx a b code stF Q :=
  let ⟨fst', r⟩ :=
    FlatSpec.of_isPure (ctx := ctx) (fp := Footprint.fresh a.nextSlot) hp (fun d hd => hw d hd)
      (fun _ hEq => by
        subst hEq
        exact hPost)
      stF rfl
  ⟨fst', r.reach, r.frame.toOnlyFresh, hGrows, r.post⟩

/-- Prepends a `FreshPhase` prefix before an `Ends`-producing tail over `.seq preCode tailCode`,
using `Ends.seq_normal`. -/
public theorem FreshPhase.then_ends {a b : Alloc} {preCode tailCode : Flat.Stmt}
    {P : Flat.State w → Prop} {goal : Flat.Outcome w → Prop}
    (hPre : FreshPhase ctx a b preCode stF P)
    (hTail : ∀ fst₁, OnlyFresh a stF fst₁ → P fst₁ → ∃ o, Ends ctx tailCode fst₁ o ∧ goal o) :
    ∃ o, Ends ctx (.seq preCode tailCode) stF o ∧ goal o :=
  let ⟨fst₁, r₁⟩ := hPre
  let ⟨o, hEnd, hGoal⟩ := hTail fst₁ r₁.fresh r₁.post
  ⟨o, Ends.seq_normal r₁.reaches hEnd, hGoal⟩

/-! ## Counted loop and address-advance rules -/

/-- Specification of a canonical counted `Flat` loop that increments `cnt` from `0` to `count`.
This is data. -/
public structure LoopCountSpec (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- write-footprint covering the loop body, `cnt`, and `test` -/
  fp : Footprint
  /-- cost charged by each iteration of `body` -/
  bodyCost : Nat
  /-- loop-counter slot index -/
  cnt : Nat
  /-- loop-guard comparison slot index -/
  test : Nat
  /-- total number of iterations -/
  count : Nat
  /-- loop body statements executed between the exit check and counter increment -/
  body : List Flat.Stmt
  /-- loop invariant parameterized by iteration index `0 ≤ i ≤ count` -/
  inv : Nat → Flat.State w → Prop

/-- Body statement executed on each iteration of `LoopCountSpec.stmt`. -/
private def LoopCountSpec.bodyStmt (spec : LoopCountSpec w) : Flat.Stmt :=
  seqs
    ([.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
        .ite (.slot spec.test) .skip (.br 1)] ++
      spec.body ++
      [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0])

/-- Canonical counted-loop `Flat.Stmt` associated with a `LoopCountSpec`. -/
@[expose]
public def LoopCountSpec.stmt (spec : LoopCountSpec w) : Flat.Stmt :=
  .block
    (.loop
      (seqs
        ([.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
            .ite (.slot spec.test) .skip (.br 1)] ++
          spec.body ++
          [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0])))

/-- Proof obligations for `FlatSpec.loopCount`. This is proof-only evidence. -/
public structure LoopCountReq (spec : LoopCountSpec w) : Prop where
  /-- counter and guard slots are distinct -/
  cntNeTest : spec.cnt ≠ spec.test
  /-- counter slot is in the write-footprint -/
  cntMod : spec.fp.slots spec.cnt
  /-- guard slot is in the write-footprint -/
  testMod : spec.fp.slots spec.test
  /-- iteration count fits in `w`-bit unsigned arithmetic -/
  countLt : spec.count < 2 ^ w
  /-- updating `test` or `cnt` preserves `spec.inv` -/
  invIndep :
    ∀ i st k v,
      i ≤ spec.count →
        (k = spec.test ∨ k = spec.cnt) →
        spec.inv i st → spec.inv i { st with frame := st.frame.set k v }
  /-- each iteration advances `spec.inv i` to `spec.inv (i + 1)` while preserving `cnt` -/
  step :
    ∀ i,
      i < spec.count →
        FlatSpec spec.ctx spec.fp spec.bodyCost
          (fun st => spec.inv i st ∧ st.frame.slots spec.cnt = BitVec.ofNat w i) (seqs spec.body)
          (fun st => spec.inv (i + 1) st ∧ st.frame.slots spec.cnt = BitVec.ofNat w i)

/-- Internal loop invariant bundling frame preservation, user invariant, and counter value at
iteration `i`. This is proof-only evidence. -/
private structure LoopStepInv (spec : LoopCountSpec w) (st₀ : Flat.State w) (i : Nat)
    (cur : Flat.State w) : Prop where
  /-- cumulative frame preservation from the loop entry state `st₀` -/
  frame : FramePreserved spec.fp (i * spec.bodyCost) st₀ cur
  /-- user loop invariant at iteration `i` -/
  inv : spec.inv i cur
  /-- counter slot equals `i` -/
  cnt : cur.frame.slots spec.cnt = BitVec.ofNat w i

/-- Single continuing iteration of a `LoopCountSpec` loop when `i < spec.count`. -/
private theorem loopCount_step_iter {spec : LoopCountSpec w} (req : LoopCountReq spec)
    {st₀ cur : Flat.State w} {i : Nat} (hi : i < spec.count) (hInv : LoopStepInv spec st₀ i cur) :
    ∃ next,
      Ends spec.ctx spec.bodyStmt cur (.branch 0 next) ∧ LoopStepInv spec st₀ (i + 1) next := by
  have hiLt : i < 2 ^ w := Nat.lt_trans hi req.countLt
  have hOneLt : 1 < 2 ^ w := by
    have := req.countLt
    omega
  let s0 : Flat.State w :=
    { cur with
      frame :=
        cur.frame.set spec.test
          (Flat.BinOp.ult.eval (cur.frame.slots spec.cnt) (BitVec.ofNat w spec.count)) }
  have hTestNe0 : (Flat.Operand.slot spec.test).eval s0.frame ≠ 0 := fun h0 => by
    have hNat := congrArg BitVec.toNat h0
    simp [s0, Flat.Operand.eval, hInv.cnt, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hiLt, Nat.mod_eq_of_lt req.countLt, hi, Nat.mod_eq_of_lt hOneLt] at hNat
  have hFp0 : FramePreserved spec.fp (i * spec.bodyCost) st₀ s0 := by
    simpa only [Nat.add_zero] using hInv.frame.trans (FramePreserved.set req.testMod)
  obtain ⟨sBody, rBody⟩ :=
    req.step i hi s0
      ⟨req.invIndep i cur spec.test _ (Nat.le_of_lt hi) (.inl rfl) hInv.inv,
        (set_slots_ne req.cntNeTest).trans hInv.cnt⟩
  let next : Flat.State w :=
    { sBody with
      frame :=
        sBody.frame.set spec.cnt
          (Flat.BinOp.add.eval (sBody.frame.slots spec.cnt) (BitVec.ofNat w 1)) }
  have hAdd :
    Flat.BinOp.add.eval (sBody.frame.slots spec.cnt) (BitVec.ofNat w 1) =
      BitVec.ofNat w (i + 1) := by
    rw [rBody.post.2]
    exact
      BitVec.eq_of_toNat_eq
        (by
          simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt,
            Nat.mod_eq_of_lt hOneLt])
  have hGuard :=
    Reaches.seqs_cons (ctx := spec.ctx) (ss := [.ite (.slot spec.test) .skip (.br 1)])
      (Reaches.bin cur spec.test .ult (.slot spec.cnt) (.imm spec.count))
      (by
        simpa [seqs, s0, Flat.Operand.eval] using
          Reaches.ite_true (b := .br 1) hTestNe0 (Reaches.skip s0))
  have hTail :=
    Ends.seqs_cons (ctx := spec.ctx) (y := .br 0) (ys := [])
      (Reaches.bin sBody spec.cnt .add (.slot spec.cnt) (.imm 1))
      (by simpa [seqs, next, Flat.Operand.eval] using Ends.br next 0)
  have hFpNext : FramePreserved spec.fp ((i + 1) * spec.bodyCost) st₀ next :=
    ((hFp0.trans rBody.frame).trans (FramePreserved.set req.cntMod)).mono ⟨fun _ h => h, id⟩
      (by rw [Nat.add_zero, Nat.add_mul, Nat.one_mul])
  exact
    ⟨next, by
      simpa [LoopCountSpec.bodyStmt, List.append_assoc] using
        Ends.seqs_append hGuard (Ends.seqs_append rBody.reach hTail (by simp)) (by simp),
      hFpNext, req.invIndep (i + 1) sBody spec.cnt _ hi (.inr rfl) rBody.post.1,
      set_slots_self.trans hAdd⟩

/-- Exiting iteration of a `LoopCountSpec` loop when `i = spec.count`. -/
private theorem loopCount_exit_iter {spec : LoopCountSpec w} (req : LoopCountReq spec)
    {st₀ cur : Flat.State w} (hInv : LoopStepInv spec st₀ spec.count cur) :
    ∃ st',
      Ends spec.ctx spec.bodyStmt cur (.branch 1 st') ∧ LoopStepInv spec st₀ spec.count st' := by
  let s0 : Flat.State w :=
    { cur with
      frame :=
        cur.frame.set spec.test
          (Flat.BinOp.ult.eval (cur.frame.slots spec.cnt) (BitVec.ofNat w spec.count)) }
  have hTest0 : (Flat.Operand.slot spec.test).eval s0.frame = 0 := by
    simp only [s0, Flat.Operand.eval, set_slots_self, hInv.cnt, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt req.countLt, Nat.lt_irrefl, ↓reduceIte]
  exact
    ⟨s0,
      Ends.seqs_cons (Reaches.bin cur spec.test .ult (.slot spec.cnt) (.imm spec.count))
        (Ends.seqs_stop (Ends.ite_false hTest0 (Ends.br s0 1)) (fun _ => nofun)),
      by simpa only [Nat.add_zero] using hInv.frame.trans (FramePreserved.set req.testMod),
      req.invIndep spec.count cur spec.test _ (Nat.le_refl _) (.inl rfl) hInv.inv,
      (set_slots_ne req.cntNeTest).trans hInv.cnt⟩

/-- Hoare rule for a canonical counted loop executing `spec.body` for `spec.count` iterations,
by `Ends.loop` and `Ends.block`. -/
public theorem FlatSpec.loopCount {spec : LoopCountSpec w} (req : LoopCountReq spec) :
    FlatSpec spec.ctx spec.fp (spec.count * spec.bodyCost)
      (fun st => spec.inv 0 st ∧ st.frame.slots spec.cnt = 0) spec.stmt
      (fun st => spec.inv spec.count st ∧ st.frame.slots spec.cnt = BitVec.ofNat w spec.count) := by
  intro st₀ hInit
  obtain ⟨out, hLoopEnds, hDone⟩ :=
    Ends.loop (ctx := spec.ctx) (body := spec.bodyStmt) (LoopStepInv spec st₀)
      (fun out => ∃ st', out = .branch 1 st' ∧ LoopStepInv spec st₀ spec.count st') spec.count
      (fun i cur hi hInv => by
        by_cases hlt : i < spec.count
        · exact Or.inl ⟨hlt, loopCount_step_iter req hlt hInv⟩
        · have heq : i = spec.count := by omega
          subst heq
          obtain ⟨st', hEnd, hInv'⟩ := loopCount_exit_iter req hInv
          exact Or.inr ⟨.branch 1 st', hEnd, fun _ => nofun, st', rfl, hInv'⟩)
      0 st₀ (Nat.zero_le _) ⟨by simpa using FramePreserved.refl spec.fp st₀, hInit.1, hInit.2⟩
  obtain ⟨st', rfl, hInvEnd⟩ := hDone
  exact
    ⟨st', by
      simpa [Reaches, LoopCountSpec.stmt, LoopCountSpec.bodyStmt, blockExit, loopExit] using
        (Ends.block hLoopEnds).2,
      hInvEnd.frame, hInvEnd.inv, hInvEnd.cnt⟩

/-- Advancing a nodup list of address slots by `step` adds `BitVec.ofNat w step` to each slot
and modifies no other state component, by induction on `addrs`. -/
public theorem FlatSpec.advance {addrs : List Nat} {step : Nat} (nodup : addrs.Nodup)
    (init : Nat → Word w) :
    FlatSpec ctx ⟨fun k => k ∈ addrs, false⟩ 0 (fun st => ∀ a ∈ addrs, st.frame.slots a = init a)
      (seqs (addrs.map fun a => .bin a .add (.slot a) (.imm step)))
      (fun st => ∀ a ∈ addrs, st.frame.slots a = init a + BitVec.ofNat w step) := by
  induction addrs generalizing init with
  | nil => exact fun st _ => ⟨st, Reaches.skip st, FramePreserved.refl _ st, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro st h
    obtain ⟨hNotIn, hRest⟩ := List.nodup_cons.1 nodup
    let st₁ := { st with frame := st.frame.set a (init a + BitVec.ofNat w step) }
    have h1 : Reaches ctx (.bin a .add (.slot a) (.imm step)) st st₁ := by
      simpa [st₁, Flat.BinOp.eval, Flat.Operand.eval, h a (by simp)] using
        Reaches.bin st a .add (.slot a) (.imm step)
    obtain ⟨st₂, r₂⟩ :=
      ih hRest init st₁ fun x hx => by
        have hNe : x ≠ a := fun eq => by
          subst eq
          exact hNotIn hx
        simp [st₁, Frame.set_slots, hNe, h x (by simp [hx])]
    refine
      ⟨st₂, Reaches.seqs_cons h1 r₂.reach,
        (FramePreserved.set (fp := ⟨fun k => k ∈ a :: rest, false⟩) (by simp)).trans
          (r₂.frame.mono ⟨fun _ hx => List.mem_cons_of_mem a hx, id⟩ rfl),
        fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (r₂.frame.slots x hNotIn).trans (by simp [st₁])
    · exact r₂.post x hx'

/-! ## Tiled piece traversal rule -/

/-- The pieces `ps` cover `[start, stop)` in order, each at most `wb` bytes wide. -/
private def Tiles (wb : Nat) : List (Nat × Flat.Width) → Nat → Nat → Prop
  | [], start, stop => start = stop
  | (o, width) :: ps, start, stop =>
    o = start ∧ width.bytes ≤ wb ∧ Tiles wb ps (start + width.bytes) stop

/-- Appending two contiguous tilings produces a tiling of the combined span. -/
private theorem Tiles.append {wb : Nat} :
    ∀ {xs ys : List (Nat × Flat.Width)} {a b c : Nat},
      Tiles wb xs a b → Tiles wb ys b c → Tiles wb (xs ++ ys) a c
  | [], _, _, _, _, h₁, h₂ => by
    cases h₁
    exact h₂
  | (_, _) :: _, _, _, _, _, ⟨ho, hle, h₁⟩, h₂ => ⟨ho, hle, Tiles.append h₁ h₂⟩

/-- A tiling covers a non-negative span (`start ≤ stop`). -/
private theorem Tiles.le {wb : Nat} :
    ∀ {ps : List (Nat × Flat.Width)} {start stop : Nat}, Tiles wb ps start stop → start ≤ stop
  | [], _, _, h => Nat.le_of_eq h
  | (_, _) :: _, _, _, ⟨_, _, h⟩ => Nat.le_trans (Nat.le_add_right _ _) (Tiles.le h)

/-- A sequence of `n` consecutive word-width pieces tiles `[0, wb * n)`. -/
private theorem Tiles.words (wb : Nat) (hw : wb = 4 ∨ wb = 8) :
    ∀ n : Nat,
      Tiles wb ((List.range n).map fun i => (wb * i, if wb = 8 then Flat.Width.w8 else .w4)) 0
        (wb * n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    exact
      (Tiles.words wb hw n).append
        ⟨rfl, by rcases hw with rfl | rfl <;> decide, by
          rcases hw with rfl | rfl <;> simp [Flat.Width.bytes, Tiles] <;> omega⟩

/-- The pieces of a run of `size` bytes cover `[0, size)` in order with pieces at most `wb` wide. -/
private theorem pieces_tiles (wb size : Nat) (hw : wb = 4 ∨ wb = 8) :
    Tiles wb (pieces wb size) 0 size := by
  rcases hw with rfl | rfl <;> unfold pieces <;> dsimp only
  · simp only [show (4 = 8) = False from by decide, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true, List.append_nil]
    refine
      Tiles.append (b := 4 * (size / 4) + (if 2 ≤ size % 4 then 2 else 0))
        (Tiles.append (Tiles.words 4 (Or.inl rfl) _) ?_) ?_
    all_goals (repeat' split) <;> simp [Tiles, Flat.Width.bytes] <;> omega
  · simp only [↓reduceIte, decide_true, Bool.true_and]
    refine
      Tiles.append (b :=
        8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0) + (if 2 ≤ size % 4 then 2 else 0))
        (Tiles.append (b := 8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0))
          (Tiles.append (Tiles.words 8 (Or.inr rfl) (size / 8)) ?_) ?_)
        ?_
    all_goals
      by_cases h4 : 4 ≤ size % 8 <;> by_cases h2 : 2 ≤ size % 4 <;> by_cases h1 : size % 2 = 1 <;>
        simp [h4, h2, h1, Tiles, Flat.Width.bytes] <;>
        omega

/-- Specification of a tiled piece-by-piece Flat traversal over `pieces`. This is a mix of data
and proof specification. -/
public structure TiledSpec (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- write-footprint of every piece -/
  fp : Footprint
  /-- machine word size in bytes -/
  wordBytes : Nat
  /-- Flat statements emitted for one `(offset, width)` piece -/
  body : Nat × Flat.Width → List Flat.Stmt
  /-- invariant holding after `count` bytes have been processed -/
  inv : Nat → Flat.State w → Prop

/-- Runs `spec.body` across any contiguous list of pieces covering `[start, stop)`. -/
private theorem FlatSpec.tiles (spec : TiledSpec w) {stop : Nat}
    (step :
      ∀ o width,
        width.bytes ≤ spec.wordBytes →
          o + width.bytes ≤ stop →
          FlatSpec spec.ctx spec.fp 0 (spec.inv o) (seqs (spec.body (o, width)))
            (spec.inv (o + width.bytes))) :
    ∀ {ps : List (Nat × Flat.Width)} {start : Nat},
      Tiles spec.wordBytes ps start stop →
        FlatSpec spec.ctx spec.fp 0 (spec.inv start) (seqs (ps.flatMap spec.body)) (spec.inv stop)
  | [], _, h => by
    cases h
    exact FlatSpec.skip
  | (o, width) :: ps, _, ⟨rfl, hle, h⟩ => by
    rw [List.flatMap_cons]
    exact
      FlatSpec.castCost
        (FlatSpec.seqs_append (step o width hle (Tiles.le h)) (FlatSpec.tiles spec step h)) rfl

/-- Hoare rule running `spec.body` across every `(offset, width)` piece of `pieces`, advancing
`spec.inv` from `0` to `size`, by induction on `Tiles`. -/
public theorem FlatSpec.pieces (spec : TiledSpec w) {size : Nat}
    (hw : spec.wordBytes = 4 ∨ spec.wordBytes = 8)
    (step :
      ∀ o width,
        width.bytes ≤ spec.wordBytes →
          o + width.bytes ≤ size →
          FlatSpec spec.ctx spec.fp 0 (spec.inv o) (seqs (spec.body (o, width)))
            (spec.inv (o + width.bytes))) :
    FlatSpec spec.ctx spec.fp 0 (spec.inv 0) (seqs ((pieces spec.wordBytes size).flatMap spec.body))
      (spec.inv size) :=
  FlatSpec.tiles spec step (pieces_tiles spec.wordBytes size hw)

end Millipede.Lower.Sim
