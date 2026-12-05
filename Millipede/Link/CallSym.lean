module

public import Millipede.Link.OpenLin
public import Millipede.Link.FlatOpen
public import Millipede.Link.X64Call

@[expose] public section

/-!
# A call by symbol, as a case of the backend's simulation

A module calls a function of another module through the function's symbol, and the callee meets
the x64 contract. In the module's open semantics the call is one step that runs the callee's
meaning. `CallSymAt.At` states the backend's simulation case for that step: from a machine
state related to the Lin state at the call, the call block and the callee run to a state related
to the open semantics' next state, within the call block's instructions plus the callee's bound,
with the stack pointer within the module's open stack bound throughout and every byte outside the
stack region kept.

A Lin call passes one word for each location of the callee's frame that it reads at its entry, and
the allocator pins the contract's argument word `j` to the location `k + x64Args[j]`, whose
register is the System V register of that word. `argWords` picks the contract's argument words out
of the Lin call's words in that way, and a word that the callee does not read is 0. The callee
enters the open semantics as `Export.imp`, which
takes the contract's meaning of those words, its instruction bound as the cost, and its stack
rounded up to whole words as the stack. The statement asks of each callee, in `ImpOk`, what
the caller's relation needs to survive the call. The callee's symbol is the one the call block
names, its results fit the result registers and number the Lin function's returned words, the
locations of the argument words it reads are live at its entry, its meaning and its bound read only
the bytes lent to it, and its meaning leaves every other byte as it was. The statement asks that
each byte lent to the callee lie in a live block of the caller or outside the stack region, in
memory lent to the caller, where the machine holds Lin's byte (`ImpLent`), so the import's bound
is the same at the machine's entry of the call and at the Lin state, and the statement charges it
at the Lin state, as the open semantics does. On return every byte outside the region is the
callee's outcome byte where it owns the byte and is kept elsewhere.

Theorem map. `callSymAt_at` proves `CallSymAt.At` by composing these lemmas, and the bytes outside
the stack region by running the result moves again from the memory with write permission kept only
on the region (`run_narrow`). `importPre` builds the callee's precondition at the state
after the call instruction. `importHeap` reads the callee's contract as the memory facts that
`matchAt_heap` asks, and `matchAt_heap`, by `framesB_heap`, relates the machine after the callee
to Lin's state with the callee's heap. `runAt_oneEntry` keeps the pair in the machine run when the
leg passes one counted entry, which `QuietAt` gives because the import's quiet run is the run its
contract asks for. `calleeLeg` makes the contract's run a leg of the machine run that stays within
a stack bound, and `scratch_range` places the callee's stack bytes below the return address, so the
callee keeps every byte of the caller's frame. The backend's `sim_leg_kill` then relates the
machine after the result moves to Lin's state after the call. `ownFill_gap_zero` computes the fill
that the call reads, which with `push_sep_of_fits` gives `callSym_push`: at a call of an import,
whether or not it meets the import's precondition, the push of a block no larger than the import's
stack keeps Lin's blocks apart, and `callSym_place` that the pushed block lies in the stack region.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The contract's argument words of a call of signature `sg` whose Lin argument words are `vs`, by
a caller with `k` preserved register locations. Word `j` is the Lin word for location
`k + x64Args[j]`, where the allocator pins argument word `j`, when the callee reads it, and 0 when it
does not. -/
def argWords (k : Nat) (sg : Sig) (vs : List UInt64) : List UInt64 :=
  (List.range sg.args).map fun j => if sg.reads j then vs.getD (k + Compile.x64Args.getD j 0) 0 else 0

theorem argWords_length (k : Nat) (sg : Sig) (vs : List UInt64) :
    (argWords k sg vs).length = sg.args := by
  simp [argWords]

theorem argWords_getElem {k : Nat} {sg : Sig} {vs : List UInt64} {j : Nat}
    (h : j < (argWords k sg vs).length) :
    (argWords k sg vs)[j] = if sg.reads j then vs.getD (k + Compile.x64Args.getD j 0) 0 else 0 := by
  simp [argWords]

/-- The import that an export of another module is in the open semantics of a module with `k`
preserved register locations: its meaning of the contract's argument words, its contract's bound on
instructions less the part `over` that the caller's budget pays as its cost, and its contract's
stack rounded up to whole words, one word at least, as its stack. The contract's stack counts the
return address, as a Lin activation's stack does, and the rounding makes the open bound of every
function a whole number of words, which a compiled export declares as its own stack. The meaning,
For a compiled export
the cost is the clock of the export's own open call, so the open clock counts the ticks of every
call, as the source's clock does. -/
def Export.imp (k : Nat) (e : Export) : Imp :=
  { mean := fun oracle vs => e.mean oracle (argWords k e.sig vs)
    cost := fun oracle vs h w => e.sig.cost oracle (argWords k e.sig vs) h w - e.over
    stack := 8 * ((e.sig.stack - 1) / 8 + 1)
    pre := fun oracle vs h w => e.sig.pre oracle (argWords k e.sig vs) h w
    data := fun vs => e.sig.data (argWords k e.sig vs)
    shared := fun vs => e.sig.shared (argWords k e.sig vs) }

/-- The stack of an import is a whole number of words. -/
theorem Export.imp_stack_dvd (k : Nat) (e : Export) : 8 ∣ (e.imp k).stack := ⟨_, rfl⟩

/-- The x64 open bound of every function of a module is a whole number of words when the stack of
each import is, because a C call counts its declared stack rounded up to whole words. -/
theorem needsOpen_dvd (k c : Nat) {I : List Imp} {P : Lin.Prog} (hI : ∀ im ∈ I, 8 ∣ im.stack) (g : Nat) :
    8 ∣ (needsOpen (Millipede.X64.frameModel.words k c) I P).getD g 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (needsOpen (Millipede.X64.frameModel.words k c) I P)[g]? with
  | none => exact Nat.dvd_zero 8
  | some x =>
    exact needsFrom_dvd _ (fun _ => ⟨_, rfl⟩) _ _
      (fun y hy => by
        obtain ⟨im, him, rfl⟩ := List.mem_map.1 hy
        exact hI im him)
      x (List.mem_of_getElem? hx)

/-- The x64 open bound of a function of a module that is not an import is one word or more, and a
whole number of words when each import's stack is a whole number of words, because the function's
frame holds at least the return address. -/
theorem needsOpen_words (k c : Nat) {I : List Imp} {P : Lin.Prog} (hI : ∀ im ∈ I, 8 ∣ im.stack)
    {g : Nat} {fn : Lin.Fn}
    (hle : I.length ≤ g) (hg : P.funs[g]? = some fn) :
    ∃ w, (needsOpen (Millipede.X64.frameModel.words k c) I P).getD g 0 = 8 * (w + 1) := by
  obtain ⟨w, hw⟩ := needsOpen_dvd k c (P := P) hI g
  have hge : 8 ≤ (needsOpen (Millipede.X64.frameModel.words k c) I P).getD g 0 := by
    rw [List.getD_eq_getElem?_getD, needsOpen_get _ hle hg, Option.getD_some, Lin.fnNeed]
    have : 8 ≤ (Millipede.X64.frameModel.words k c).frame fn.frame := by
      simp only [Millipede.X64.frameModel, FrameModel.words]; omega
    omega
  exact ⟨w - 1, by omega⟩

/-- The meaning and the bound of export `e`, called with its number of argument words from two
memories that agree on the bytes it owns and both meet its precondition, read only the bytes it
owns, and its meaning writes only those. -/
def Export.OnOwned (e : Export) : Prop :=
  ∀ oracle (vs : List UInt64) (h h' : Flat.Heap) w, vs.length = e.sig.args →
    (∀ y, e.sig.Owned vs y → h y = h' y) → e.sig.pre oracle vs h w → e.sig.pre oracle vs h' w →
    (e.mean oracle vs h w).rets = (e.mean oracle vs h' w).rets ∧
    (e.mean oracle vs h w).world = (e.mean oracle vs h' w).world ∧
    (∀ y, e.sig.Owned vs y → (e.mean oracle vs h w).bytes y = (e.mean oracle vs h' w).bytes y) ∧
    e.sig.cost oracle vs h w = e.sig.cost oracle vs h' w

/-- The precondition of export `e`, called with its number of argument words, reads only the bytes
it owns. -/
def Export.PreOnOwned (e : Export) : Prop :=
  ∀ oracle (vs : List UInt64) (h h' : Flat.Heap) w, vs.length = e.sig.args →
    (∀ y, e.sig.Owned vs y → h y = h' y) → (e.sig.pre oracle vs h w ↔ e.sig.pre oracle vs h' w)

/-- The meaning of export `e` leaves every byte it does not own as it was. -/
def Export.Keeps (e : Export) : Prop :=
  ∀ oracle vs (h : Flat.Heap) w y, ¬ e.sig.Owned vs y → (e.mean oracle vs h w).bytes y = h y

/-- A byte that a call with argument words `args` lends a function of signature `sg`: one of its
writable lent ranges, which it owns, or one of its read-only shared ranges. -/
def Sig.Lent (sg : Sig) (args : List UInt64) (a : UInt64) : Prop :=
  sg.Owned args a ∨ ∃ r ∈ sg.shared args, Memory.InRange r.1 r.2 a

/-- The meaning and the bound of export `e`, called with its number of argument words from two
memories that agree on the bytes lent to it and both meet its precondition, read only those bytes,
and its meaning writes the bytes it owns alike. An export that takes `&T` reads its shared range, so
this, and not `Export.OnOwned`, is what such an export meets. -/
def Export.OnLent (e : Export) : Prop :=
  ∀ oracle (vs : List UInt64) (h h' : Flat.Heap) w, vs.length = e.sig.args →
    (∀ y, e.sig.Lent vs y → h y = h' y) → e.sig.pre oracle vs h w → e.sig.pre oracle vs h' w →
    (e.mean oracle vs h w).rets = (e.mean oracle vs h' w).rets ∧
    (e.mean oracle vs h w).world = (e.mean oracle vs h' w).world ∧
    (∀ y, e.sig.Owned vs y → (e.mean oracle vs h w).bytes y = (e.mean oracle vs h' w).bytes y) ∧
    e.sig.cost oracle vs h w = e.sig.cost oracle vs h' w

/-- The precondition of export `e`, called with its number of argument words, reads only the bytes
lent to it. -/
def Export.PreOnLent (e : Export) : Prop :=
  ∀ oracle (vs : List UInt64) (h h' : Flat.Heap) w, vs.length = e.sig.args →
    (∀ y, e.sig.Lent vs y → h y = h' y) → (e.sig.pre oracle vs h w ↔ e.sig.pre oracle vs h' w)

/-- A function lent no read-only range is lent exactly the bytes it owns. -/
theorem Sig.lent_iff_owned {sg : Sig} {args : List UInt64} (hs : sg.shared args = []) (a : UInt64) :
    sg.Lent args a ↔ sg.Owned args a := by
  simp [Sig.Lent, hs]

/-- An export lent no read-only range that reads only the bytes lent to it reads only those it owns. -/
theorem Export.OnLent.onOwned {e : Export} (h : e.OnLent) (hs : ∀ args, e.sig.shared args = []) :
    e.OnOwned := fun oracle vs h₁ h₂ w hl ho => h oracle vs h₁ h₂ w hl fun y hy =>
  ho y ((Sig.lent_iff_owned (hs vs) y).1 hy)

/-- An export lent no read-only range whose precondition reads only the bytes lent to it reads only
those it owns. -/
theorem Export.PreOnLent.preOnOwned {e : Export} (h : e.PreOnLent) (hs : ∀ args, e.sig.shared args = []) :
    e.PreOnOwned := fun oracle vs h₁ h₂ w hl ho => h oracle vs h₁ h₂ w hl fun y hy =>
  ho y ((Sig.lent_iff_owned (hs vs) y).1 hy)

/-- An export whose meaning reads only the bytes it owns reads only the bytes lent to it, when it
is lent no read-only range. -/
theorem Export.OnOwned.onLent {e : Export} (h : e.OnOwned) (hs : ∀ args, e.sig.shared args = []) :
    e.OnLent := fun oracle vs h₁ h₂ w hl ho => h oracle vs h₁ h₂ w hl fun y hy =>
  ho y ((Sig.lent_iff_owned (hs vs) y).2 hy)

/-- An export whose precondition reads only the bytes it owns reads only the bytes lent to it, when
it is lent no read-only range. -/
theorem Export.PreOnOwned.preOnLent {e : Export} (h : e.PreOnOwned) (hs : ∀ args, e.sig.shared args = []) :
    e.PreOnLent := fun oracle vs h₁ h₂ w hl ho => h oracle vs h₁ h₂ w hl fun y hy =>
  ho y ((Sig.lent_iff_owned (hs vs) y).2 hy)

/-- Export `e` can stand for function `g` of the selected module `P`, whose stack region starts at
`lo`, with `k` preserved register locations, under the symbol assignment `symTab`, in memories that
satisfy `Ctx`. -/
structure ImpOk (P : Lin.Prog) (lf : RegAlloc.LiveFn) (symTab : String → Option UInt64) (Ctx : Memory → Prop)
    (lo k g : Nat) (e : Export) : Prop where
  /-- the symbol that the call block of `g` names is the address of code that meets `e`'s contract
  -/
  holds : ∀ a, symTab (Sel.fnSym g) = some a → Spec Ctx e.sig a e.mean
  fits : e.sig.Fits
  rets : ∃ gf, P.funs[g]? = some gf ∧ gf.ret.length = e.sig.rets
  /-- the location of each argument word that the callee reads is live at `g`'s entry, so the call
  block moves the word into its register: a module's view gives an import the entry live set of
  its signature, which holds the pinned locations of the words the callee reads -/
  reads : ∀ j, j < e.sig.args → e.sig.reads j = true →
    RegAlloc.Live.liveIn (lf.live P) g 0 (k + Compile.x64Args.getD j 0) = true
  /-- the meaning and the bound read only the bytes lent to the callee -/
  onLent : e.OnLent
  /-- the precondition reads only the bytes lent to the callee, so a call that meets it at the Lin
  state meets it at the machine's entry of the call -/
  preOnLent : e.PreOnLent
  keeps : e.Keeps
  /-- the part of the bound that the caller's budget pays is within the bound, as a compiled
  export's bound is its open clock plus that part -/
  overLe : ∀ oracle vs h w, e.over ≤ e.sig.cost oracle vs h w

/-- Where the bytes that a call with argument words `vs` lends a callee of signature `sg` lie in the
caller's machine memory `m`, whose stack region of `N` words starts at `lo` (proof-only evidence).
Each lent byte lies in one of the caller's live blocks, which the region holds, or outside the
region, in memory that was lent to the caller in turn, where it is readable, lies below `2 ^ 47`
and is writable when the callee owns it. No byte is both shared and owned. -/
structure ImpLent (sg : Sig) (vs : List UInt64) (live : List Block) (lo N : Nat) (m : Memory) :
    Prop where
  /-- each lent byte lies in a live block or outside the stack region -/
  place : ∀ y, sg.Lent vs y →
    (∃ blk ∈ live, Memory.InRange blk.base blk.size y) ∨ ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y
  /-- each lent byte outside the stack region is readable and lies below `2 ^ 47` -/
  outside : ∀ y, sg.Lent vs y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
    m.readable y = true ∧ y.toNat < 2 ^ 47
  /-- each owned byte outside the stack region is writable -/
  writable : ∀ y, sg.Owned vs y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m.writable y = true
  /-- no shared byte is owned -/
  apart : ∀ y, sg.Shared vs y → ¬ sg.Owned vs y

/-- `ImpLent` reads only the permissions of memory, so it moves to a memory with the same pages. -/
theorem ImpLent.frame {sg : Sig} {vs : List UInt64} {live : List Block} {lo N : Nat} {m m' : Memory}
    (h : ImpLent sg vs live lo N m) (hF : Memory.Frame m m') : ImpLent sg vs live lo N m' where
  place := h.place
  outside y hy ho := by
    refine ⟨?_, (h.outside y hy ho).2⟩
    have r := (h.outside y hy ho).1
    simp only [Memory.readable, Memory.permAt, Memory.page] at r ⊢
    rw [hF.1, hF.2.1]; exact r
  writable y hy ho := by rw [Sel.writable_frame hF]; exact h.writable y hy ho
  apart := h.apart

/-- The bytes that a call of import `e` with argument words `vs` lends lie in the blocks of a Lin
state, whose live blocks are `live` and whose blocks lent to the run are `lent` (proof-only
evidence): each lies in one of those blocks, and no byte is both shared and owned. -/
structure LentIn (e : Export) (vs : List UInt64) (live lent : List Block) : Prop where
  /-- each lent byte lies in a live or a lent block -/
  inBlocks : ∀ y, e.sig.Lent vs y →
    (∃ blk ∈ live, Memory.InRange blk.base blk.size y) ∨ ∃ blk ∈ lent, Memory.InRange blk.base blk.size y
  /-- no shared byte is owned -/
  apart : ∀ y, e.sig.Shared vs y → ¬ e.sig.Owned vs y

/-- A call that lends no byte lends bytes that lie in any blocks. -/
theorem LentIn.ofNone {e : Export} {vs : List UInt64} {live lent : List Block}
    (hown : ∀ y, ¬ e.sig.Owned vs y) (hsh : e.sig.shared vs = []) : LentIn e vs live lent where
  inBlocks y hy := hy.elim (fun h => absurd h (hown y)) fun ⟨r, hr, _⟩ => by simp [hsh] at hr
  apart y _ := hown y

/-- The bytes that a call of import `e` lends lie in the blocks of a Lin state when, in the open
semantics, the call of `e`'s import lends bytes in those blocks. -/
theorem Imp.LendsIn.lentIn {k : Nat} {e : Export} {vs : List UInt64} {b : Blocks}
    (h : (e.imp k).LendsIn vs b) : LentIn e (argWords k e.sig vs) b.live b.lent where
  inBlocks y hy := by
    obtain ⟨blk, hb, hin⟩ := h.inBlocks y hy
    rcases List.mem_append.1 hb with hb | hb
    · exact .inl ⟨blk, hb, hin⟩
    · exact .inr ⟨blk, hb, hin⟩
  apart y hs ho := h.apart y hs ho

/-- A byte outside the stack region of `N` words from `lo` lies below it or above it. -/
theorem outside_region {lo N : Nat} (hN : lo + 8 * N < 2 ^ 64) {y : UInt64}
    (hy : ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y) : y.toNat < lo ∨ lo + 8 * N ≤ y.toNat := by
  refine Classical.byContradiction fun hc => hy ?_
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
  have := y.toNat_lt; rw [Nat.mod_eq_of_lt (a := lo) (by omega)]; omega


/-! ## Runs and stack arithmetic -/

/-- A run reaches its end state also in as many steps as its clock advanced, since a step that
does not advance the clock is a halted state's stutter. -/
theorem run_trim {oracle : Oracle} : ∀ (n : Nat) (t : Millipede.X64.M.State) (t' : Millipede.X64.M.State),
    Millipede.X64.M.run oracle t n = some t' →
      t.2 ≤ t'.2 ∧ t'.2 ≤ t.2 + n ∧ Millipede.X64.M.run oracle t (t'.2 - t.2) = some t'
  | 0, t, t', h => by cases h; simp
  | n + 1, t, t', h => by
    change (Millipede.X64.M.step oracle t).bind (fun x => Millipede.X64.M.run oracle x n) = _ at h
    by_cases hh : t.1.world.halted = true
    · have e1 : Millipede.X64.M.step oracle t = some t := by simp [Millipede.X64.M, Asm.msem, hh]
      simp only [e1, Option.bind_some] at h
      obtain ⟨h1, h2, h3⟩ := run_trim n t t' h
      exact ⟨h1, by omega, h3⟩
    · cases hs : Isa.step Millipede.X64.isa (Millipede.X64.linux.trap oracle) t.1 with
      | none =>
        have e : Millipede.X64.M.step oracle t = none := by simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp [e] at h
      | some x' =>
        have e1 : Millipede.X64.M.step oracle t = some (x', t.2 + 1) := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp only [e1] at h
        obtain ⟨h1, h2, h3⟩ := run_trim n _ t' h
        refine ⟨by simp at h1; omega, by simp at h2; omega, ?_⟩
        rw [show t'.2 - t.2 = (t'.2 - (t.2 + 1)) + 1 by simp at h1; omega]
        change (Millipede.X64.M.step oracle t).bind (fun x => Millipede.X64.M.run oracle x _) = _
        rw [e1]; exact h3

/-- The distance from `x` to `z` is at most the distance from `x` to `y` plus that from `y` to
`z`, in wrapping 64-bit arithmetic. -/
theorem toNat_sub_le (x y z : UInt64) : (x - z).toNat ≤ (x - y).toNat + (y - z).toNat := by
  have e : x - z = (x - y) + (y - z) := by grind
  rw [e, UInt64.toNat_add]
  exact Nat.mod_le _ _

/-- An address in a range that does not wrap is the range's start plus its offset. -/
theorem toNat_inRange {b a : UInt64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (h : Memory.InRange b n a) :
    a.toNat = b.toNat + (a - b).toNat := by
  unfold Memory.InRange at h
  rw [UInt64.toNat_sub] at h ⊢
  have := a.toNat_lt; have := b.toNat_lt
  omega

theorem eq_ofNat {a : UInt64} {x : Nat} (h : a.toNat = x) : a = UInt64.ofNat x := by
  subst h; simp

theorem wa_toNat {lo i : Nat} (h : lo + 8 * i < 2 ^ 64) : (Sel.wa lo i).toNat = lo + 8 * i := by
  simp [Sel.wa, Nat.mod_eq_of_lt h]

theorem bytesFrom_congr {m m' : Memory} : ∀ (n : Nat) (a : UInt64),
    (∀ i, i < n → m'.bytes (a + UInt64.ofNat i) = m.bytes (a + UInt64.ofNat i)) →
    Sel.bytesFrom m' a n = Sel.bytesFrom m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [Sel.bytesFrom]
    have h0 := h 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
    rw [h0]; congr 1
    exact bytesFrom_congr n (a + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_comm _ 1,
        ← UInt64.add_assoc] at this

/-- A stack word whose eight bytes are unchanged is unchanged. -/
theorem word_congr {m m' : Memory} {lo q : Nat}
    (h : ∀ i, i < 8 → m'.bytes (Sel.wa lo q + UInt64.ofNat i) = m.bytes (Sel.wa lo q + UInt64.ofNat i)) :
    Sel.word m' lo q = Sel.word m lo q := by
  unfold Sel.word; rw [bytesFrom_congr 8 _ h]

theorem preg_ne_creg (y x : Nat) : Millipede.X64.preg y ≠ Millipede.X64.creg x := by
  unfold Millipede.X64.preg Millipede.X64.creg; split <;> split <;> decide

theorem preg_ne_rax (y : Nat) : Millipede.X64.preg y ≠ .rax := by
  unfold Millipede.X64.preg; split <;> decide

theorem argReg_ne_rsp (i : Nat) : argReg i ≠ .rsp := by
  unfold argReg argRegs; rcases i with _ | _ | _ | _ | _ | _ | i <;> simp

theorem preg_ne_rsp (y : Nat) : Millipede.X64.preg y ≠ .rsp := by
  unfold Millipede.X64.preg; split <;> decide

theorem preg_mem_saved {y : Nat} (h : y < 6) : Millipede.X64.preg y ∈ savedRegs := by
  match y, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide

/-! ## A call that writes bytes of live blocks -/

section Heap
open Millipede.Sel
variable {A : Asm.Arch} {C : Sel.Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat}

/-- A stack word from the running frame up whose bytes miss every live block is unchanged, when
every byte there outside the blocks is. -/
theorem word_heap {m m' : Memory} {bs : List Block} {j i : Nat} (hN : lo + 8 * N < 2 ^ 64)
    (hkeep : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < lo + 8 * N →
      (∀ blk ∈ bs, y.toNat < blk.base.toNat ∨ blk.base.toNat + blk.size ≤ y.toNat) →
      m'.bytes y = m.bytes y)
    (hj : j ≤ i) (hi : i < N)
    (hsep : ∀ blk ∈ bs, lo + 8 * i + 8 ≤ blk.base.toNat ∨ blk.base.toNat + blk.size ≤ lo + 8 * i) :
    word m' lo i = word m lo i :=
  Sel.word_congr fun t ht => by
    have hy : (wa lo i + UInt64.ofNat t).toNat = lo + 8 * i + t := by
      rw [wa_add, UInt64.toNat_ofNat']; omega
    exact hkeep _ (by omega) (by omega) fun blk hb => by have := hsep blk hb; omega

/-- A step that writes bytes of the live blocks, as Lin's heap does, and changes no other byte from
the running frame up keeps `FramesB`: each block is related in the new memory and heap, and every
save word, slot and return-address word lies outside the blocks. -/
theorem framesB_heap {m m' : Memory} {h h' : Flat.Heap} (hN : lo + 8 * N < 2 ^ 64)
    (hF : Memory.Frame m m') :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h g fr st bs j rv r →
      (∀ blk ∈ bs, BlockOk m' h' blk.base blk.size) →
      (∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < lo + 8 * N →
        (∀ blk ∈ bs, y.toNat < blk.base.toNat ∨ blk.base.toNat + blk.size ≤ y.toNat) →
        m'.bytes y = m.bytes y) →
      FramesB C P AP symTab lo N m' h' g fr st bs j rv r
  | [], g, fr, bs, j, rv, r, hFr, hblk, hkeep => by
    -- the root's block is the only one, so its save words, slots and words above it are kept
    obtain ⟨hbs, -, hbot, hlocs⟩ := hFr
    have hle := hbot.le
    have := C.off_data (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have hjo : (wa lo (j + C.off (calleeFn P g))).toNat = lo + 8 * (j + C.off (calleeFn P g)) :=
      wa_toNat (by omega)
    have hw : ∀ i, j ≤ i → i < N → (i < j + C.off (calleeFn P g) ∨
        j + C.off (calleeFn P g) + (calleeFn P g).dataW ≤ i) → word m' lo i = word m lo i :=
      fun i h1 h2 h3 => word_heap hN hkeep h1 h2 fun blk hb => by
        rw [hbs, List.mem_singleton] at hb; subst hb; simp only [hjo]; omega
    refine ⟨hbs, hblk ⟨wa lo (j + C.off (calleeFn P g)), (calleeFn P g).data, wa lo j⟩ (by simp [hbs]),
      hbot.update (fun x _ hx => hw _ (by omega) (by omega) (.inl (by omega)))
        (fun i hi hi' => hw i (by omega) hi' (.inr (by omega))) (fun _ _ _ => rfl) (fun _ => rfl),
      locsOk_congr (fun x hx hk => ?_) hlocs⟩
    have := C.slot_word (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
    exact hw _ (by omega) (by omega) (.inl (by omega))
  | a' :: st, g, fr, bs, j, rv, r, hFr, hblk, hkeep => by
    have hle := framesB_le _ _ _ _ _ _ _ hFr
    obtain ⟨rest, hbs, -, hlocs, hret, rv', hrv, hF'⟩ := hFr
    have hnext := hle.2 (by simp)
    have := C.off_data (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    have hjo : (wa lo (j + C.off (calleeFn P g))).toNat = lo + 8 * (j + C.off (calleeFn P g)) :=
      wa_toNat (by omega)
    have hpl := framesB_blocks hN hF'
    -- a word of this frame outside its block misses its block and the callers' blocks above it
    have hw : ∀ i, j ≤ i → i < j + C.next (calleeFn P g) → (i < j + C.off (calleeFn P g) ∨
        j + C.off (calleeFn P g) + (calleeFn P g).dataW ≤ i) → word m' lo i = word m lo i :=
      fun i h1 h2 h3 => word_heap hN hkeep h1 (by omega) fun blk hb => by
        rw [hbs] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp only [hjo]; omega
        · have := hpl blk hb; omega
    refine ⟨rest, hbs, hblk ⟨wa lo (j + C.off (calleeFn P g)), (calleeFn P g).data, wa lo j⟩ (by simp [hbs]), locsOk_congr (fun x hx hk => ?_) hlocs,
      ?_, rv', fun x hx => ?_,
      framesB_heap hN hF hF' (fun blk hb => hblk blk (by simp [hbs, hb])) fun y h1 h2 h3 =>
        hkeep y (by omega) h2 fun blk hb => by
          rw [hbs] at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · simp only [hjo]; omega
          · exact h3 blk hb⟩
    · have := C.slot_word (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
      exact hw _ (by omega) (by omega) (.inl (by omega))
    · rw [retVal_congr (fun i hi hi' => hw i (by omega) hi' (.inr (by omega)))]; exact hret
    · rw [hrv x hx]; simp only [callerView]
      split
      · exact (hw _ (by omega) (by have := C.save_lt _ _ _ ‹_›; omega) (.inl (by
          have := C.save_lt _ _ _ ‹_›; omega))).symm
      · rfl

/-- A call that changes only memory, writing bytes of the live blocks as Lin's heap does and no
other byte from the running frame up, keeps the relation with Lin's state of the new heap. The
registers, the world, the position and the activations are unchanged, and so are the live blocks,
while Lin's count of calls may change. -/
theorem matchAt_heap {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hfn : s'.fn = s.fn) (hpc : s'.pc = s.pc) (hfr : s'.frame = s.frame) (hst : s'.stack = s.stack)
    (hlive : s'.blocks.live = s.blocks.live) (hlent : s'.blocks.lent = s.blocks.lent)
    (hwL : s'.world = s.world) (hregs : m'.regs = m.regs) (hw : m'.world = m.world)
    (hwx : m'.mem.WxorX) (hF : Memory.Frame m.mem m'.mem)
    (hblk : ∀ blk ∈ s.blocks.live, BlockOk m'.mem s'.mem blk.base blk.size)
    (hkeep : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < lo + 8 * N →
      (∀ blk ∈ s.blocks.live, y.toNat < blk.base.toNat ∨ blk.base.toNat + blk.size ≤ y.toNat) →
      m'.mem.bytes y = m.mem.bytes y) :
    MatchAt C P AP symTab lo N s' m' fn f a j := by
  have htop := hM.region.top
  refine ⟨by rw [hw, hwL]; exact hM.world, hwL ▸ hM.run, hwx, loaded_frame hM.loaded hM.wx hF,
    region_frame hM.region hF, hfn ▸ hM.hfn, hfn ▸ hM.hf, hM.addr, hM.ok, hpc ▸ hM.pc,
    by rw [hregs, hpc]; exact hM.rip, by rw [hregs]; exact hM.sp, ?_,
    by rw [hfn, hst]; exact hM.chain, hM.syms, hregs ▸ hM.regOk, C.sys_frame _ _ _ hM.sys hF,
    scr_frame hM.scr hF, hlent ▸ hM.lent⟩
  rw [hfn, hst, hlive, hfr, hregs]
  exact framesB_heap (by omega) hF hM.frames hblk hkeep

/-- A leg with exactly one counted entry keeps a pair in the machine run when Lin's step adds one
call and keeps the stack oracle, as a call of an import does. The run's count grows by one over the
leg by `entryCount_one`, as Lin's does. -/
theorem runAt_oneEntry {abi : Abi A.isa} {oracle : Oracle} {entry : (Sel.M abi).State → Bool}
    {fillOf : (Sel.M abi).State → Fill} {m₀ : MState A.isa.Regs} {s s' : Lin.State}
    {m m' t₁ : MState A.isa.Regs} {c n n₁ : Nat}
    (hR : RunAt abi (machRun abi oracle entry fillOf m₀) s (m, c))
    (hrun : (Sel.M abi).run oracle (m, c) n = some (m', c + n)) (hn₁ : n₁ < n)
    (h₁ : (Sel.M abi).run oracle (m, c) n₁ = some (t₁, c + n₁)) (he₁ : entry (t₁, c + n₁) = true)
    (hothers : ∀ i t, i < n → i ≠ n₁ → (Sel.M abi).run oracle (m, c) i = some (t, c + i) →
      entry (t, c + i) = false)
    (hor : s'.blocks.oracle = s.blocks.oracle) (hcl : s'.blocks.calls = s.blocks.calls + 1) :
    RunAt abi (machRun abi oracle entry fillOf m₀) s' (m', c + n) := by
  -- the entry flag at step `c + i` of the leg is `entry` of the leg's state there
  have hflag : ∀ i, i ≤ n → ∃ t, (Sel.M abi).run oracle (m, c) i = some (t, c + i) ∧
      (machRun abi oracle entry fillOf m₀).entryAt (c + i) = entry (t, c + i) := fun i hi => by
    obtain ⟨t, ht⟩ := M_run_mid hrun hi
    exact ⟨t, ht, machRun_entryAt (machRun_state_add hR.state ht)⟩
  refine ⟨machRun_state_add hR.state hrun, hor.trans hR.oracle, ?_⟩
  show s'.blocks.calls = (machRun abi oracle entry fillOf m₀).entryCount (c + n)
  have h₀ : (machRun abi oracle entry fillOf m₀).entryAt (c + n₁) = true := by
    obtain ⟨t, ht, hf⟩ := hflag n₁ (by omega)
    rw [h₁] at ht; cases ht; rw [hf]; exact he₁
  rw [hcl, hR.calls, entryCount_one _ hn₁ h₀]
  intro i hi hne
  obtain ⟨t, ht, hf⟩ := hflag i (by omega)
  rw [hf]; exact hothers i t hi hne ht

end Heap

/-! ## The entry of an import -/

/-- A machine state just after the call of an import meets the import's precondition. The call
pushed the return address into stack word `j - 1`, just below the caller's frame at word `j`, which
is a multiple of 16 bytes from address 0, so the callee's stack bytes lie below that word in the
stack region. Each byte lent to the callee lies in a live block of the caller, from word `j` up, or
outside the region, as `ImpLent` says, so it is apart from the stack bytes and the return address. -/
theorem importPre {sg : Sig} {ag : UInt64} {vs : List UInt64} {t : MState Regs} {lo N j : Nat}
    {live : List Block} (hrip : t.regs.rip = ag) (hsp : t.regs.gpr .rsp = Sel.wa lo (j - 1))
    (hj : 0 < j) (hjN : j ≤ N) (hR : Sel.Region t.mem lo N) (hal : (lo + 8 * j) % 16 = 0)
    (hstk : sg.stack ≤ 8 * j) (hlen : vs.length = sg.args) (h6 : sg.args ≤ 6)
    (hargv : ∀ i (h : i < vs.length), sg.reads i = true → t.regs.gpr (argReg i) = vs[i])
    (hL : ImpLent sg vs live lo N t.mem)
    (hpl : ∀ blk ∈ live, lo + 8 * j ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
    (hblk : ∀ blk ∈ live, ∀ y, Memory.InRange blk.base blk.size y →
      t.mem.readable y = true ∧ t.mem.writable y = true)
    (hrun : t.world.halted = false) : Pre sg ag vs t := by
  have htop := hR.top
  have hspn : (t.regs.gpr .rsp).toNat = lo + 8 * (j - 1) := by rw [hsp]; exact wa_toNat (by omega)
  -- a lent byte lies from word `j` up or outside the region, below `2 ^ 47`
  have hfar : ∀ y, sg.Lent vs y → (lo + 8 * j ≤ y.toNat ∨ y.toNat < lo ∨ lo + 8 * N ≤ y.toNat) ∧
      y.toNat < 2 ^ 47 := fun y hy => by
    rcases hL.place y hy with ⟨blk, hb, hin⟩ | ho
    · have := hpl blk hb
      have := toNat_inRange (by omega) hin; unfold Memory.InRange at hin; omega
    · have := outside_region (by omega) ho; have := (hL.outside y hy ho).2; omega
  have hownN : ∀ y, sg.Owned vs y → lo + 8 * j ≤ y.toNat ∨ y.toNat < lo ∨ lo + 8 * N ≤ y.toNat :=
    fun y hy => (hfar y (.inl hy)).1
  -- a stack byte lies in the region below word `j - 1`
  have hscr : ∀ y, sg.Scratch (t.regs.gpr .rsp) y → lo ≤ y.toNat ∧ y.toNat < lo + 8 * (j - 1) := by
    intro y hy
    have hb : (t.regs.gpr .rsp - UInt64.ofNat (sg.stack - 8)).toNat = lo + 8 * (j - 1) - (sg.stack - 8) := by
      rw [UInt64.toNat_sub_of_le, hspn]
      · simp; omega
      · rw [UInt64.le_iff_toNat_le, hspn]; simp; omega
    have := toNat_inRange (by omega) hy
    unfold Sig.Scratch Memory.InRange at hy; omega
  have hrw : ∀ y : UInt64, lo ≤ y.toNat → y.toNat < lo + 8 * N →
      t.mem.readable y = true ∧ t.mem.writable y = true := fun y h1 h2 => by
    have := hR.rw (y.toNat - lo) (by omega)
    rwa [show lo + (y.toNat - lo) = y.toNat by omega, UInt64.ofNat_toNat] at this
  have hret : ∀ i, i < 8 → (t.regs.gpr .rsp + UInt64.ofNat i).toNat = lo + 8 * (j - 1) + i :=
    fun i hi => by rw [hsp, Sel.wa_add, UInt64.toNat_ofNat']; omega
  obtain ⟨hsv, hst, hsa⟩ := stackPre_of_six hlen h6 (s := t) (by rw [hspn]; omega)
  exact
    { pc := hrip
      align := by rw [hspn]; omega
      len := hlen
      argv := fun i h _ => hargv i h
      stackv := hsv
      stackTop := hst
      stackApart := hsa
      ret := ⟨_, by rw [hsp]; exact Sel.readWord_wa hR (by omega)⟩
      retW := fun i hi => (hrw _ (by have := hret i hi; omega) (by have := hret i hi; omega)).2
      top := by rw [hspn]; omega
      rw := fun y hy => by
        rcases hy with hy | hy
        · rcases hL.place y (.inl hy) with ⟨blk, hb, hin⟩ | ho
          · exact hblk blk hb y hin
          · exact ⟨(hL.outside y (.inl hy) ho).1, hL.writable y hy ho⟩
        · have := hscr y hy; exact hrw y (by omega) (by omega)
      apart := fun y hy ho => by have := hscr y hy; have := hownN y ho; omega
      retApart := fun i hi => ⟨fun ho => by have := hownN _ ho; have := hret i hi; omega,
        fun hs => by have := hscr _ hs; have := hret i hi; omega⟩
      running := hrun
      lent :=
        { readable := fun y hy => by
            rcases hL.place y (.inr hy) with ⟨blk, hb, hin⟩ | ho
            · exact (hblk blk hb y hin).1
            · exact (hL.outside y (.inr hy) ho).1
          apart := hL.apart
          window := fun y hy => by
            have := (hfar y (.inr hy)).1
            refine ⟨fun hs => by have := hscr y hs; omega, fun hin => ?_⟩
            have := toNat_inRange (by omega) hin; unfold Memory.InRange at hin; omega
          canon := fun y hy => (hfar y (hy.elim .inr .inl)).2 } }

/-- The memory after the call of an import holds Lin's heap after the call in every live block,
and every other byte from the caller's frame up as before the call, when the callee wrote its
owned bytes as its meaning does, kept every other byte from word `j` up, owns only bytes of live
blocks or outside the region and leaves the bytes it does not own as they were in Lin's heap. This
gives `matchAt_heap` its premises. -/
theorem importHeap {owned : UInt64 → Prop} {m m' : Memory} {h h' : Flat.Heap} {live : List Block}
    {lo N j : Nat} (hN : lo + 8 * N < 2 ^ 64) (hF : Memory.Frame m m')
    (hB : ∀ blk ∈ live, Sel.BlockOk m h blk.base blk.size)
    (hpl : ∀ blk ∈ live, lo + 8 * j ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
    (hownIn : ∀ y, owned y →
      (∃ blk ∈ live, Memory.InRange blk.base blk.size y) ∨ ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y)
    (hown : ∀ y, owned y → m'.bytes y = h' y)
    (hother : ∀ y, ¬ owned y → lo + 8 * j ≤ y.toNat → m'.bytes y = m.bytes y)
    (hkeepL : ∀ y, ¬ owned y → h' y = h y) :
    (∀ blk ∈ live, Sel.BlockOk m' h' blk.base blk.size) ∧
    (∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < lo + 8 * N →
      (∀ blk ∈ live, y.toNat < blk.base.toNat ∨ blk.base.toNat + blk.size ≤ y.toNat) →
      m'.bytes y = m.bytes y) := by
  refine ⟨fun blk hb t ht => ?_, fun y h1 h2 h3 => hother y (fun ho => ?_) h1⟩
  · -- a byte of a block: owned, the meaning's; otherwise kept by both
    obtain ⟨r, w, e⟩ := hB blk hb t ht
    have := hpl blk hb
    have hy : (blk.base + UInt64.ofNat t).toNat = blk.base.toNat + t := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    refine ⟨by simp only [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact r,
      by rw [Sel.writable_frame hF]; exact w, ?_⟩
    by_cases ho : owned (blk.base + UInt64.ofNat t)
    · exact hown _ ho
    · rw [hother _ ho (by omega), e, hkeepL _ ho]
  · -- an owned byte lies in a live block, which `y` misses, or outside the region, which holds `y`
    rcases hownIn y ho with ⟨blk, hb, hin⟩ | hout
    · have := hpl blk hb
      have := toNat_inRange (by omega) hin
      unfold Memory.InRange at hin
      have := h3 blk hb; omega
    · have := outside_region hN hout; omega

/-- A byte of a related block is readable, writable and Lin's byte. -/
theorem blockOk_at {m : Memory} {h : Flat.Heap} {base y : UInt64} {size : Nat}
    (hB : Sel.BlockOk m h base size) (hy : Memory.InRange base size y) :
    m.readable y = true ∧ m.writable y = true ∧ m.bytes y = h y := by
  unfold Memory.InRange at hy
  have := hB _ hy
  rwa [UInt64.ofNat_toNat, show base + (y - base) = y by grind] at this

/-- A state whose `pc` lies within `len` bytes from offset `o` of block `l` of own function `fi`,
where those bytes end within the block, is at a call site of the program. -/
theorem ownSite_of_pcIn {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {fi l o len : Nat} {fn : Lin.Fn} {f : Asm.Fn Millipede.X64.arch}
    {a : UInt64} {b : List Millipede.X64.arch.SInstr} (hfn : P.funs[fi]? = some fn)
    (hf : AP.funs[fi]? = some f) (ha : symTab f.name = some a) (hb : f.blocks[l]? = some b)
    (hlen : o + len ≤ Asm.seqSize Millipede.X64.arch b) {x : MState Regs}
    (hx : Sel.PcIn (A := Millipede.X64.arch) (a + UInt64.ofNat (f.labelOff l) + UInt64.ofNat o) len x) :
    Sel.ownSite P AP symTab x.regs.rip = true := by
  obtain ⟨off, hoff, hpc⟩ := hx
  have h := Sel.ownSite_of_block hfn hf ha hb (off := o + off) (by omega)
  rw [UInt64.ofNat_add, ← UInt64.add_assoc] at h
  have hrip : x.regs.rip = _ := hpc
  rw [hrip]; exact h

/-- The contract's run of a callee from its entry `t₂`, trimmed to its clock and started at clock
`T`, is a leg on which every state meets `Q`, when `Q` holds of each state whose stack pointer is
within `S` bytes below the caller's. -/
theorem calleeLeg {oracle : Oracle} {Q : MState Regs → Prop} {S : Nat} {t₂ t₃ : MState Regs}
    {n₃ c₃ : Nat} (T : Nat) (hrun : msem.run oracle (t₂, 0) n₃ = some (t₃, c₃))
    (hstk : ∀ i, i ≤ n₃ → ∃ z, msem.run oracle (t₂, 0) i = some z ∧
      (t₂.regs.gpr .rsp + 8 - z.1.regs.gpr .rsp).toNat ≤ S)
    (hQ : ∀ y : MState Regs, (t₂.regs.gpr .rsp + 8 - y.regs.gpr .rsp).toNat ≤ S → Q y) :
    c₃ ≤ n₃ ∧ Sel.Leg (A := Millipede.X64.arch) Millipede.X64.linux oracle Q t₂ T c₃ t₃ := by
  -- trim the run to its clock, then shift the clock to `T`
  obtain ⟨-, hc3n, hrun'⟩ := run_trim (oracle := oracle) n₃ (t₂, 0) (t₃, c₃) hrun
  simp only [Nat.sub_zero] at hrun'
  have h := Millipede.X64.run_shift oracle T c₃ t₂ 0
  rw [Nat.zero_add, hrun'] at h
  refine ⟨by omega, Sel.Leg.of_run (by rw [h, Nat.add_comm T c₃]; rfl) fun i hi y hy => ?_⟩
  obtain ⟨z, hz, hb⟩ := hstk i (by omega)
  have h' := Millipede.X64.run_shift oracle T i t₂ 0
  rw [Nat.zero_add, hz] at h'
  rw [h'] at hy
  rw [Option.map_some] at hy
  cases hy
  exact hQ z.1 hb

/-- A state of a run started at clock `T` is the state of the run started at clock 0. -/
theorem run_shift_fst {oracle : Oracle} {t₂ : MState Regs} {T i : Nat} {y : MState Regs × Nat}
    (hy : msem.run oracle (t₂, T) i = some y) : ∃ z, msem.run oracle (t₂, 0) i = some z ∧ y.1 = z.1 := by
  have h' := Millipede.X64.run_shift oracle T i t₂ 0
  rw [Nat.zero_add] at h'
  change Millipede.X64.M.run oracle (t₂, T) i = some y at hy
  rw [h'] at hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact ⟨z, hz, rfl⟩

/-- The stack bytes of a callee whose stack pointer is at stack word `i` lie in the region below
that word, when the callee's stack, its return address included, fits above the region's start. -/
theorem scratch_range {sg : Sig} {sp : UInt64} {lo N i : Nat} (hsp : sp = Sel.wa lo i) (hiN : i ≤ N)
    (hN : lo + 8 * N < 2 ^ 64) (hstk : sg.stack ≤ 8 * (i + 1)) :
    ∀ y, sg.Scratch sp y → lo ≤ y.toNat ∧ y.toNat < lo + 8 * i := by
  intro y hy
  have hspn : sp.toNat = lo + 8 * i := by rw [hsp]; exact wa_toNat (by omega)
  have hb : (sp - UInt64.ofNat (sg.stack - 8)).toNat = lo + 8 * i - (sg.stack - 8) := by
    rw [UInt64.toNat_sub_of_le, hspn]
    · simp; omega
    · rw [UInt64.le_iff_toNat_le, hspn]; simp; omega
  have := toNat_inRange (by omega) hy
  unfold Sig.Scratch Memory.InRange at hy; omega

/-! ## Imports that run none of the module's code -/

/-- Export `e` meets its contract at the address `addr` in memories that satisfy `Ctx`, `avoid`
marks no state whose `rip` is `addr`, and from each entry that meets its precondition the run that
the contract asks for passes no state that `avoid` marks before its end, the entry state included. The run is the contract's own, which ends at
the return or halts, so a caller that counts states along the call sees none of `avoid` until the
callee is back. This is proof-only evidence. -/
def QuietAt (addr : UInt64) (Ctx : Memory → Prop) (avoid : MState Regs → Bool) (e : Export) :
    Prop :=
  Spec Ctx e.sig addr e.mean ∧ (∀ x : MState Regs, x.regs.rip = addr → avoid x = false) ∧
    ∀ (oracle : Oracle) (args : List UInt64) (s : MState Regs), Ctx s.mem → Pre e.sig addr args s →
      e.sig.pre oracle args s.mem.bytes s.world →
      let o := e.mean oracle args s.mem.bytes s.world
      ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧
        (c ≤ e.sig.cost oracle args s.mem.bytes s.world ∧
          (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
            (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ e.sig.stack) ∧
          (if o.world.halted then s'.world = o.world else Post e.sig args s s' o)) ∧
        ∀ i t, i < n → msem.run oracle (s, 0) i = some t → avoid t.1 = false

/-- `QuietAt` at the address of export `e`'s symbol under `symTab`, when `symTab` gives it one. A
link leaves undefined a symbol that no relocation names, so an import that no code calls asks
nothing, as in `Holds`. -/
def QuietHolds (symTab : String → Option UInt64) (Ctx : Memory → Prop)
    (avoid : MState Regs → Bool) (e : Export) : Prop :=
  ∀ a, symTab e.name = some a → QuietAt a Ctx avoid e

/-- An import whose run executes none of the code of the selected module `P` (code `A`, symbols
`symTab`) passes no counted entry of `P`'s machine run, because a counted entry is a call made from
`P`'s own code. -/
theorem importQuiet {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {addr : UInt64} {Ctx : Memory → Prop} {e : Export}
    (h : QuietAt addr Ctx (fun t => Sel.ownSite P A symTab t.regs.rip) e) :
    QuietAt addr Ctx (fun t => Sel.ownEntry P A symTab t) e := by
  obtain ⟨hs, hs0, hq⟩ := h
  refine ⟨hs, fun x hx => ?_, fun oracle args s hc hp hpre => ?_⟩
  · have h0 : Sel.ownSite P A symTab x.regs.rip = false := hs0 x hx
    simp only [Sel.ownEntry, Bool.and_eq_false_iff]
    exact .inl (.inr h0)
  obtain ⟨n, s', c', hr, he, hav⟩ := hq oracle args s hc hp hpre
  refine ⟨n, s', c', hr, he, fun i t hi ht => ?_⟩
  have h0 : Sel.ownSite P A symTab t.1.regs.rip = false := hav i t hi ht
  simp only [Sel.ownEntry, Bool.and_eq_false_iff]
  exact .inl (.inr h0)

/-- The symbol of an own function `i` of `P` whose Asm code has positive size is a call site of
`P`. -/
theorem ownSite_of_at {A : Asm.Arch} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {i : Nat} {f : Asm.Fn A} {x : UInt64}
    (hi : i < P.funs.length) (hf : AP.funs[i]? = some f) (hx : symTab f.name = some x)
    (hsz : 0 < Asm.seqSize A f.code) : Sel.ownSite P AP symTab x = true := by
  simp only [Sel.ownSite, List.any_eq_true]
  refine ⟨f, List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_take, ite_eq_left hi]; exact hf⟩, ?_⟩
  simp [hx, hsz]

/-- An own function of `P` whose symbol is an address `x` that is no call site of `P` has no Lin
code, when every own function with code selects to code of positive size. -/
theorem noCode_of_not_site {A : Asm.Arch} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {i : Nat} {gf : Lin.Fn} {f : Asm.Fn A} {x : UInt64}
    (hsite : Sel.ownSite P AP symTab x = false) (hsized : Sel.CodeSized P AP)
    (hgf : P.funs[i]? = some gf) (hf : AP.funs[i]? = some f) (hx : symTab f.name = some x) :
    gf.code = [] := by
  refine Classical.byContradiction fun h => ?_
  have := ownSite_of_at (List.getElem?_eq_some_iff.1 hgf).1 hf hx (hsized i gf f hgf h hf)
  rw [hsite] at this; cases this

/-- The fill that the machine run reads at a call to an address `x` that is no call site of `P` has
gap 0, when every own function with code selects to code of positive size and every function
without code has no data, as the stubs of a module's imports have none. No function of positive
size sits at `x`, so the fill is that of a function at `x` without code, or the default. -/
theorem ownFill_gap_zero {A : Asm.Arch} {C : Sel.Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
    {symTab : String → Option UInt64} {t : MState A.isa.Regs} {x : UInt64}
    (hcall : A.isa.callAt t = some x) (hsite : Sel.ownSite P AP symTab x = false)
    (hsized : Sel.CodeSized P AP)
    (hstub : ∀ (g : Nat) (gf : Lin.Fn), P.funs[g]? = some gf → gf.code = [] → gf.data = 0) :
    (Sel.ownFill C P AP symTab t).gap = 0 := by
  unfold Sel.ownFill
  simp only [hcall]
  split
  · -- a function of positive size at `x` would make `x` a call site
    rename_i i hi
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    simp only [List.length_take] at hlt
    simp only [List.getElem_take, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have := ownSite_of_at (P := P) (symTab := symTab) (by omega)
      (List.getElem?_eq_getElem (by omega)) hp.2 hp.1
    rw [hsite] at this; cases this
  · split
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      simp only [List.length_take] at hlt
      simp only [List.getElem_take, beq_iff_eq] at hp
      split
      · rename_i gf hgf
        exact hstub i gf hgf
          (noCode_of_not_site hsite hsized hgf (List.getElem?_eq_getElem (by omega)) hp)
      · rfl
    · rfl

/-- The simulation case of a call by symbol on x64 under the standard convention, for a module `P`
whose first functions are the imports `es`, selected into `AP` with any live sets `lf` that the
checker accepts against `P`, such as those a module's compile computes from its imports' signatures,
and with any bottom activation `bt`. The stack region has room for the module's open bound below its
top, and each import can stand for its function. The code at the symbol that the call of an import
names meets the import's contract with runs that execute none of the module's code. Every own
function with code selects to code of positive size, and every function without code, such as an
import's stub, has no data. From a machine state related to a Lin state at a
call of an import that sits in the machine run of the module from `m₀`, with every import's run
passing no counted entry of that run, with `rsp` a multiple of 16 as `X64.abi_align` proves of every call of a compiled
program, with the bytes the import owns inside live blocks of the caller, with the call meeting the import's
precondition, and with the open stack, the stack of the import included, within the open bound, the
following holds. The machine runs at least one instruction, and at most the call's instruction
count, the result moves of the import's words and the import's bound less the entry sequence and
save stores of a callee with the import's frame, which the call's count includes, to a state related
to the open semantics' next Lin state up to dead locations, where the import's meaning returned the
callee's number of words and every byte outside the stack region keeps its value, or both have
halted with one world. The related state after the
call sits in the machine run too, because the call block makes one counted call and neither the
import's run nor the result moves make any, so the run's count grows by one as Lin's does. A call
that halts runs no result moves, so its instructions are within the same bound less those moves. The import's bound is its
cost in the open semantics plus the part `over` that the caller's budget pays. Every machine state
of the run has its stack pointer within the open bound below the stack top. -/
def CallSymAt.At (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (AP : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (es : List Export)
    (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) (avoid : UInt64 → Bool) : Prop :=
    Millipede.X64.KC k c → Stable Ctx → Millipede.X64.SelectedWith k c mb lf P AP → P.Wf →
    let C := Millipede.X64.conv k c mb {} bt lf
    let I := es.map (Export.imp k)
    (needsOpen C.frameModel I P).getD (C.root P) 0 ≤ 8 * N →
    (∀ g e, es[g]? = some e → ImpOk P lf symTab Ctx lo k g e) →
    (∀ g e, es[g]? = some e →
      ∀ a, symTab (Sel.fnSym g) = some a →
        QuietAt a Ctx (fun x => avoid x.regs.rip || Sel.ownSite P AP symTab x.regs.rip) e) →
    Sel.CodeSized P AP → (∀ (g : Nat) (gf : Lin.Fn), P.funs[g]? = some gf → gf.code = [] → gf.data = 0) →
    ∀ (oracle : Oracle) (costModel : CostModel) (m₀ : MState Regs) (s s' : Lin.State) (m : MState Regs)
      (t : Nat) (fn : Lin.Fn) (f : Asm.Fn Millipede.X64.arch) (a : UInt64) (j g : Nat)
      (args : List Flat.Operand) (d : Nat) (e : Export),
      let vs := args.map (Flat.Operand.eval s.frame)
      let run := Sel.ownRun Millipede.X64.linux C P AP symTab oracle m₀
      Ctx m.mem → Sel.MatchAt C P AP symTab lo N s m fn f a j → Sel.RunAt Millipede.X64.linux run s (m, t) →
      (m.regs.gpr .rsp).toNat % 16 = 0 →
      fn.code[s.pc]? = some (.call g args d) → es[g]? = some e →
      ImpLent e.sig (argWords k e.sig vs) s.blocks.live lo N m.mem →
      (∀ y, e.sig.Lent (argWords k e.sig vs) y → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
        m.mem.bytes y = s.mem y) →
      (e.imp k).pre oracle vs s.mem s.world →
      odepth C.frameModel P I s ≤ (needsOpen C.frameModel I P).getD (C.root P) 0 →
      ostep costModel P I oracle s = some s' →
      ∃ n m', (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run oracle (m, t) n = some (m', t + n) ∧
        0 < n ∧ n + (Millipede.X64.fpEntry.length + 1 + min k (Sel.calleeFrame P g)) ≤
          (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) +
          Sel.CallOps.resFuel e.sig.rets + (e.imp k).cost oracle vs s.mem s.world + e.over ∧
        ((∃ s'', (C.flex P).R s' s'' ∧ Sel.RunAt Millipede.X64.linux run s'' (m', t + n) ∧
            ∃ fn' f' a' j', Sel.MatchAt C P AP symTab lo N s'' m' fn' f' a' j') ∧
          ((e.imp k).mean oracle vs s.mem s.world).rets.length = e.sig.rets ∧
          (∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → ¬ e.sig.Owned (argWords k e.sig vs) y →
            m'.mem.bytes y = m.mem.bytes y) ∧
          (∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → e.sig.Owned (argWords k e.sig vs) y →
            m'.mem.bytes y = ((e.imp k).mean oracle vs s.mem s.world).bytes y) ∨
          (s'.world.halted = true ∧ m'.world = s'.world ∧
            n + (Millipede.X64.fpEntry.length + 1 + min k (Sel.calleeFrame P g)) ≤
              (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) +
              (e.imp k).cost oracle vs s.mem s.world + e.over)) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun x : MState Regs => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
            (needsOpen C.frameModel I P).getD (C.root P) 0) (m, t) n ∧
        run.state (t + n) = some (m', t + n) ∧ s.blocks.calls < run.entryCount (t + n) ∧
        Sel.RunBefore (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun x : MState Regs => Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false) (m, t) n

open Millipede.X64 in
/-- The simulation case of a call by symbol holds for one module and convention. The call block's
argument moves and `call` reach the import's entry, which meets the import's precondition, so the
import's contract runs to its return or halts. On return, the result moves write the results into
their locations, the import's owned bytes hold its meaning's bytes and every other byte of the
caller's stack is unchanged, so the machine relates to Lin's state after the call. The `call` is
the run's one counted entry, because the moves keep the stack pointer and the contract's run passes
none. -/
theorem callSymAt_at {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {es : List Export}
    {bt : Sel.Bottom} {lf : RegAlloc.LiveFn} {avoid : UInt64 → Bool} :
    CallSymAt.At k c mb P AP symTab lo N Ctx es bt lf avoid := by
  intro hk hCtx hsel hwf C I hNB hImp hQuiet hsized hstub
  intro oracle costModel m₀ s s' m t fn f a j g args d e vs run hc hM hR hal16 hi he hLent hlin hpreL hdep hstep
  have hL := abiOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf) (P := P)
    (ms := Sel.fnSym P.main)
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk platOk_linux
  have hok := hImp g e he
  -- the open step runs the import's meaning
  have himp : impAt P I s = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn, g, hM.hfn, hi, by simp [I, he]⟩
  simp only [ostep, hM.run, Bool.false_eq_true, ite_false, himp, Option.some.injEq] at hstep
  subst hstep
  -- the call block: argument moves, `call`, result moves
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, -, hdst⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [Sel.AbiOps.callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hok' := hC.sel.ok
  obtain ⟨_, _, _, hk', -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  have hnr : ¬ (abiOps k c mb {}).maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf hsfg.ok)
  obtain ⟨t₁, hrun1, hst1, hmem1, hw1, hsp1, hOk1, hother1, hargv1⟩ := hL.run_argLd (oracle := oracle) hO hE hM
    hok' (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hal'
  have hcode := hC.code
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  obtain ⟨hc₂, hc₃⟩ := Sel.seqAt_append asmLaws hc₂
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1
  -- the import's stack, its return address included, lies below the running frame
  have hdep' : s.depth C.frameModel P + (e.imp k).stack ≤ (needsOpen C.frameModel I P).getD (C.root P) 0 := by
    simpa only [odepth, himp] using hdep
  have hdl := hM.depth_le
  have htop := hM.region.top
  have hjN := (Sel.matchAt_room hM).1
  have hj8 : e.sig.stack ≤ 8 * j := by simp only [Export.imp] at hdep'; omega
  have hj0 : 0 < j := by simp only [Export.imp] at hdep'; omega
  have hN64 : lo + 8 * N < 2 ^ 64 := by omega
  -- the transfer
  obtain ⟨ag, hag'⟩ := seqAt_callSym hc₂
  have hagS : symTab (Sel.fnSym g) = some ag := hag'
  obtain ⟨t₂, hst2, hrip2, hsp2, hra2, hw2, hF2, hl2, hR2, hq2, hby2, hg2⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := t + al.length) (lo := lo) (N := N) (i := j - 1)
      (hmem1 ▸ hc₂) hag' hpcA (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hM.sp) (by omega)
      (hmem1 ▸ hM.region) (by rw [hw1]; exact hM.halted)
  have hcallAt : arch.isa.callAt t₁ = some ag := callAt_callSym (hmem1 ▸ hc₂) hag' hpcA
  -- the state at the `call` is the leg's counted entry
  have hsite : Sel.ownSite P AP symTab (arch.isa.pc t₁.regs) = true := by
    rw [hpcA]; refine Sel.ownSite_of_block hM.hfn hM.hf hM.addr hC.blk ?_
    have h1 := hL.xfer_len g; have := hL.xfer_pos
    simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
    rw [Asm.seqSize_append, Asm.seqSize_append, h1]; omega
  have hentry1 : Sel.ownEntry P AP symTab t₁ = true := by
    simp only [Sel.ownEntry, hcallAt, hsite, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true', show t₁.world.halted = false by rw [hw1]; exact hM.halted, true_and]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by
      rw [List.getElem?_take, ite_eq_left (List.getElem?_eq_some_iff.1 hgf).1]; exact hfg⟩,
      by rw [hsfg.name]; exact hagS⟩
  -- the import's contract run from `ag`, which passes no counted entry
  obtain ⟨-, -, hquiet⟩ := hQuiet g e he ag hagS
  -- the callee's entry meets the import's precondition
  have hcov : Sel.AbiOps.ArgsCover (lf.live P) P := by
    have h := hsel.args
    simp only [abiArgs, Bool.and_eq_true] at h
    exact Sel.AbiOps.argsCover_of h.2
  have hfits := hok.fits
  have hargv : ∀ i (h : i < (argWords k e.sig vs).length), e.sig.reads i = true →
      t₂.regs.gpr (argReg i) = (argWords k e.sig vs)[i] := by
    intro i h hrd
    have hi6 : i < 6 := by simp [argWords_length] at h; have := hfits.1; omega
    have hil : i < e.sig.args := by simpa [argWords_length] using h
    rw [argWords_getElem, ite_eq_left hrd, hg2 _ (argReg_ne_rsp i), ← stub_reg hi6]
    have hlive := hok.reads i hil hrd
    have hq := hcov s.fn fn s.pc g args d hM.hfn hi _ hlive
    have := hargv1 (Compile.x64Args.getD i 0) (by simp only [List.length_drop, conv_k]; omega)
      (by simpa using hlive)
    simp only [Nat.zero_add] at this
    refine this.trans ?_
    simp only [vs, conv_k, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  have hpl := Sel.framesB_blocks hN64 hM.frames
  have hBk := Sel.framesB_live hM.frames
  have hF02 : Memory.Frame m.mem t₂.mem := hmem1 ▸ hF2
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := wa_toNat (by omega)
  -- the bytes from the caller's frame up are as before the call
  have hup2 : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → t₂.mem.bytes y = m.mem.bytes y := fun y h1 => by
    rw [hby2 y (fun hin => by
      have := toNat_inRange (by omega) hin; unfold Memory.InRange at hin; omega), hmem1]
  -- so are the bytes outside the region
  have hout2 : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → t₂.mem.bytes y = m.mem.bytes y :=
    fun y hy => by
      have := outside_region hN64 hy
      rw [hby2 y (fun hin => by
        have := toNat_inRange (by omega) hin; unfold Memory.InRange at hin; omega), hmem1]
  have hpre : Pre e.sig ag (argWords k e.sig vs) t₂ :=
    importPre hrip2 hsp2 hj0 hjN hR2
      (by have h16 := hal16; rw [show m.regs.gpr .rsp = Sel.wa lo j from hM.sp, hwaj] at h16; exact h16)
      hj8 (argWords_length _ _ _) hfits.1 hargv (hLent.frame hF02) hpl
      (fun blk hb y hy => by
        obtain ⟨r, w, -⟩ := blockOk_at (hBk blk hb) hy
        refine ⟨?_, by rw [Sel.writable_frame hF02]; exact w⟩
        simp only [Memory.readable, Memory.permAt, Memory.page] at r ⊢
        rw [hF02.1, hF02.2.1]; exact r)
      (by rw [hw2, hw1]; exact hM.halted)
  -- the machine holds Lin's bytes at every lent byte: in a live block, by the relation, and
  -- outside the region, as the premise says
  have hagree : ∀ y, e.sig.Lent (argWords k e.sig vs) y → t₂.mem.bytes y = s.mem y := fun y hy => by
    rcases hLent.place y hy with ⟨blk, hb, hin⟩ | ho
    · have := hpl blk hb
      have := toNat_inRange (by omega) hin
      unfold Memory.InRange at hin
      rw [hup2 y (by omega)]; exact (blockOk_at (hBk blk hb) hin).2.2
    · rw [hout2 y ho]; exact hlin y hy ho
  have hw2' : t₂.world = s.world := by rw [hw2, hw1, hM.world]
  have hpreM : e.sig.pre oracle (argWords k e.sig vs) t₂.mem.bytes t₂.world := by
    rw [hw2', hok.preOnLent oracle _ t₂.mem.bytes s.mem s.world (argWords_length _ _ _) hagree]
    exact hpreL
  obtain ⟨n₃, t₃, c₃, hrun3, ⟨hcost3, hstk3, hpost3⟩, hq3A⟩ :=
    hquiet oracle _ t₂ (hCtx _ _ hF02 hc) hpre hpreM
  have hq3S : ∀ i (z : MState Regs × Nat), i < n₃ → msem.run oracle (t₂, 0) i = some z →
      Sel.ownSite P AP symTab z.1.regs.rip = false := fun i z hi hz =>
    (Bool.or_eq_false_iff.1 (hq3A i z hi hz)).2
  have hq3 : ∀ i (z : MState Regs × Nat), i < n₃ → msem.run oracle (t₂, 0) i = some z →
      Sel.ownEntry P AP symTab z.1 = false := fun i z hi hz => by
    simp only [Sel.ownEntry, Bool.and_eq_false_iff]; exact .inl (.inr (hq3S i z hi hz))
  -- the `call` is the leg's first counted entry
  have hst1R : run.state (t + al.length) = some (t₁, t + al.length) :=
    Sel.machRun_state_add hR.state hrunA
  have hent1 : run.entryAt (t + al.length) = true := by
    exact (Sel.machRun_entryAt hst1R).trans hentry1
  have hcnt1 : run.entryCount (t + al.length) = s.blocks.calls := by
    rw [hR.calls]
    exact Sel.entryCount_none run fun i hi => by
      obtain ⟨y, hy⟩ := Sel.M_run_mid hrunA (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add hR.state hy)).trans
        (Sel.quiet_of_keep laws hrunA hallA i hi _ hy)
  have hcntN : ∀ n', al.length + 1 ≤ n' → s.blocks.calls < run.entryCount (t + n') := fun n' h => by
    have := run.entryCount_mono (show t + al.length + 1 ≤ t + n' by omega)
    rw [run.entryCount_succ_of_entry hent1, hcnt1] at this; omega
  -- the legs: argument moves, `call`, the callee's run; every state within the open bound
  let Q : MState Regs → Prop := fun x => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
    (needsOpen C.frameModel I P).getD (C.root P) 0
  have hspm : m.regs.gpr .rsp = Sel.wa lo j := hM.sp
  have hsp28 : t₂.regs.gpr .rsp + 8 = Sel.wa lo j := by
    rw [hsp2]; apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, hwaj1, hwaj]; simp; omega
  have hwaN : (Sel.wa lo N - Sel.wa lo j).toNat = 8 * (N - j) := by
    rw [UInt64.toNat_sub_of_le, hwaj, wa_toNat (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, hwaj, wa_toNat (by omega)]; omega
  have hQ : ∀ x : MState Regs, (Sel.wa lo j - x.regs.gpr .rsp).toNat ≤ (e.imp k).stack → Q x :=
    fun x hx => by
      have := toNat_sub_le (Sel.wa lo N) (Sel.wa lo j) (x.regs.gpr .rsp)
      show _ ≤ _; omega
  have hQj : ∀ x : MState Regs, x.regs.gpr .rsp = Sel.wa lo j → Q x := fun x hx =>
    hQ x (by rw [hx]; simp)
  have hstkI : e.sig.stack ≤ (e.imp k).stack := by simp only [Export.imp]; omega
  have L1 : Sel.Leg (A := arch) linux oracle Q m t al.length t₁ :=
    Sel.Leg.of_run hrunA (hallA.mono fun x hx => hQj x (hx.trans hM.sp))
  have L2 : Sel.Leg (A := arch) linux oracle Q t₁ (t + al.length) 1 t₂ :=
    Sel.Leg.one hst2 (hQj _ (hsp1.trans hM.sp)) (hQ _ (by
      rw [← hsp28, show t₂.regs.gpr .rsp + 8 - t₂.regs.gpr .rsp = 8 by grind]
      simp only [Export.imp]; show 8 ≤ _; omega))
  obtain ⟨hc3n, L3⟩ := calleeLeg (Q := Q) (t + al.length + 1) hrun3 hstk3
    (fun y hy => hQ y (by rw [← hsp28]; omega))
  have L123 := (L1.trans L2).trans L3
  -- every state before the end runs the call block or is a state of the import's run
  have hEA : Sel.RunBefore (A := arch) linux oracle
      (fun x => Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false) (m, t) al.length :=
    (Sel.Ops.run_ops_pcIn (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1).mono
      fun x hx => .inl (ownSite_of_pcIn hM.hfn hM.hf hM.addr hC.blk (o := 0)
        (len := Asm.seqSize arch (al.map (selOps k c mb {}).op)) (by
        have h1 := hL.xfer_len g; have := hL.xfer_pos
        simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
        rw [Asm.seqSize_append, Asm.seqSize_append]; omega) (by simpa using hx))
  have hE123 : Sel.RunBefore (A := arch) linux oracle
      (fun x => Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false) (m, t)
      (al.length + 1 + c₃) :=
    (hEA.add hrunA (Sel.RunBefore.one (.inl hsite))).add (L1.trans L2).run fun r hr y hy => by
      obtain ⟨z, hz, hz1⟩ := run_shift_fst hy
      rw [hz1]; exact .inr (Bool.or_eq_false_iff.1 (hq3A r z (by omega) hz)).1
  have hcnt : (counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) =
      ((abiOps k c mb {}).callOps c d gf.ret.length al).length + 1 + (fpEntry.length + 1 + min k gf.frame) := by
    have h := hal'
    simp only [conv_k, conv_c, conv_live] at h
    simp only [counts, instrs, hgf, h]
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil] at hcnt
  have hcf : Sel.calleeFrame P g = gf.frame := by simp [Sel.calleeFrame, hgf]
  rw [hcf]
  -- the import's outcome in Lin is the machine's, because both read the same lent bytes
  have hon := hok.onLent oracle _ t₂.mem.bytes s.mem s.world (argWords_length _ _ _) hagree
    (hw2' ▸ hpreM) hpreL
  have hov := hok.overLe oracle (argWords k e.sig vs) s.mem s.world
  rw [hw2'] at hpost3 hcost3
  rw [hon.2.2.2] at hcost3
  simp only [Imp.exec, Export.imp]
  split at hpost3
  · -- the callee halted
    rename_i hh
    refine ⟨al.length + 1 + c₃, t₃, L123.run, by omega, by omega, Or.inr ⟨by rw [← hon.2.1]; exact hh,
      by rw [hpost3, hon.2.1], by omega⟩, L123.all,
      Sel.machRun_state_add hR.state L123.run, hcntN _ (by omega), hE123⟩
  · -- the callee returned to the end of the `call` with its results in `rax` and `rdx`
    rename_i hh
    have hP := hpost3
    have hsp3 : t₃.regs.gpr .rsp = Sel.wa lo j := hP.sp.trans hsp28
    have hF03 : Memory.Frame m.mem t₃.mem := hF02.trans hP.frame
    have hwx3 : t₃.mem.WxorX := hF03.wxorx hM.wx
    have hR3 : Sel.Region t₃.mem lo N := Sel.region_frame hM.region hF03
    have hh3 : t₃.world.halted = false := by rw [hP.world]; simpa using hh
    have hrip3 := hP.pc
    rw [hsp2, Sel.readWord_wa hR2 (by omega), hra2, Option.some.injEq] at hrip3
    have hrets : ∃ gf', P.funs[g]? = some gf' ∧ gf'.ret.length = e.sig.rets := hok.rets
    obtain ⟨gf', hgf', hgr⟩ := hrets
    rw [hgf] at hgf'; cases hgf'
    -- the preserved registers below `k` hold what they held before the call
    have hc := hL.nArg_le
    have hCk : C.k = k := rfl
    have hCc : C.c = c := rfl
    have hCk' : (conv k c mb {} bt lf).k = k := rfl
    have hCc' : (conv k c mb {} bt lf).c = c := rfl
    have hCw : (conv k c mb {} bt lf).fw fn = C.fw fn := rfl
    have hCo : (conv k c mb {} bt lf).off fn = C.off fn := rfl
    have hreg₀ := hL.argLd_keeps hO
      (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hother1
    have hkeep3 : ∀ y, y < C.k → C.reg t₃.regs y = C.reg m.regs y := fun y hy => by
      rw [← hreg₀ y hy]
      show t₃.regs.gpr (loc k y) = t₁.regs.gpr (loc k y)
      rw [show loc k y = preg y from ite_eq_left hy]
      exact (hP.saved _ (preg_mem_saved (by have := hk.1; simp only [maxK] at this; omega))).trans
        (hg2 _ (preg_ne_rsp y))
    have hB1 := Sel.runIs_regOk hst1 hrun1 hM.regOk
    have hB3 : C.regOk symTab t₃.regs := KeepsCaller.of_eq (fun y _ h2 =>
      (hP.saved _ (preg_mem_saved (by simp only [maxK] at h2; omega))).trans
        (hg2 _ (preg_ne_rsp y))) hB1
    -- the result moves
    obtain ⟨m₄, hr₄, hs₄, hlen₄, hS₄, hsp₄, hslot₄, hq₄, hp₄⟩ := hL.res.run_retW (oracle := oracle) (a := a) hO hE
      (List.mem_of_getElem? hM.hfn) hok'
      (Nat.le_trans (Nat.add_le_add_left (C.fw_call fn _ _ _ (List.mem_of_getElem? hi)) j) hM.room) hdst
      (Nat.le_of_not_lt hnr) hrw hR3 hsp3 trivial hh3 trivial
    dsimp only [Sel.AbiOps.res] at hp₄ hslot₄ hlen₄
    obtain ⟨hrunS, -, hpcS, hallS⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws
      (t + (al.length + 1 + c₃))
      (by obtain ⟨i1, i2, i3, i4, i5⟩ := hc₃; exact ⟨i1, i2, i3, i4, Sel.codeAt_frame hM.wx hF03 _ _ i5⟩)
      hrip3.symm hwx3 hs₄ hr₄
    have L4 : Sel.Leg (A := arch) linux oracle Q t₃ (t + (al.length + 1 + c₃)) rw.length m₄ :=
      Sel.Leg.of_run hrunS (hallS.mono fun x hx => hQj x (hx.trans hsp3))
    have L := L123.trans L4
    have hES := (Sel.Ops.run_ops_pcIn (oracle := oracle) hO asmLaws laws
      (t + (al.length + 1 + c₃))
      (by obtain ⟨i1, i2, i3, i4, i5⟩ := hc₃; exact ⟨i1, i2, i3, i4, Sel.codeAt_frame hM.wx hF03 _ _ i5⟩)
      hrip3.symm hwx3 hs₄ hr₄).mono (E' := fun x : MState Regs =>
        Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false)
      fun x hx => .inl (ownSite_of_pcIn hM.hfn hM.hf hM.addr hC.blk
        (o := Asm.seqSize arch (al.map (selOps k c mb {}).op) + Asm.seqSize arch [(abiOps k c mb {}).xfer g])
        (len := Asm.seqSize arch (rw.map (selOps k c mb {}).op))
        (by
          simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
          rw [Asm.seqSize_append, Asm.seqSize_append]; omega)
        (by simp only [UInt64.ofNat_add, UInt64.add_assoc] at hx ⊢; exact hx))
    -- the memory after the call holds Lin's heap after the call
    obtain ⟨hblk₁, hkeep₁⟩ := importHeap (owned := e.sig.Owned (argWords k e.sig vs))
      (h' := (e.mean oracle (argWords k e.sig vs) s.mem s.world).bytes) hN64 hF03 hBk hpl (fun y hy => hLent.place y (.inl hy))
      (fun y hy => (hP.owned y hy).trans (hon.2.2.1 y hy))
      (fun y hno hy => by
        rw [hP.other y hno (fun hs => by
          have := scratch_range hsp2 (by omega) hN64 (by omega) y hs; omega)]
        exact hup2 y hy)
      (fun y hno => hok.keeps oracle _ s.mem s.world y hno)
    have hM₁ := matchAt_heap
      (s' := { s with mem := (e.mean oracle (argWords k e.sig vs) s.mem s.world).bytes
                      blocks := { s.blocks with calls := s.blocks.calls + 1 } })
      (m' := { m with mem := t₃.mem })
      hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hwx3 hF03 hblk₁ hkeep₁
    have hsv := hL.saves_result hgf hM.hfn hi hdst
    have hroom := hM.room
    have hsB : C.slotB = k + c := rfl
    have hsB' : C.saveB fn = saveBase k c fn := rfl
    have hod := C.off_data fn
    have hod := C.off_data fn
    have hres : ∀ i, i < gf.ret.length → (selOps k c mb {}).get t₃.regs (abiRes i) =
        (e.mean oracle (argWords k e.sig vs) s.mem s.world).rets.getD i 0 := fun i hi => by
      have h2 : i < 2 := by have := hok.fits.2; omega
      have hl := hP.len
      have := hP.rets i (by omega)
      rw [← hon.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        ← this]
      match i, h2 with
      | 0, _ => rfl
      | 1, _ => rfl
    have hlo : (e.mean oracle (argWords k e.sig vs) s.mem s.world).rets.length = gf.ret.length := by
      rw [← hon.1, hP.len, hgr]
    -- the call block's result moves leave the next frame in every location the call does not kill
    let sN : Lin.State :=
      { s with pc := s.pc + 1
               frame := s.frame.writes d (e.mean oracle (argWords k e.sig vs) s.mem s.world).rets
               mem := (e.mean oracle (argWords k e.sig vs) s.mem s.world).bytes
               world := (e.mean oracle (argWords k e.sig vs) s.mem s.world).world
               clock := s.clock + (e.sig.cost oracle (argWords k e.sig vs) s.mem s.world - e.over)
               blocks := { s.blocks with calls := s.blocks.calls + 1 } }
    obtain ⟨s'', hRR, hM''⟩ := Sel.sim_leg_kill (s' := sN) hM₁ hi hsel.clobOk hC.blk
      (hsp₄.trans (hsp3.trans hM.sp.symm)) hS₄.frame
      (by
        rw [hpcS]
        simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
        rw [Asm.seqSize_append, Asm.seqSize_append]
        simp only [UInt64.ofNat_add, UInt64.add_assoc]
        rfl)
      (Sel.runIs_regOk hs₄ hr₄ hB3) (by rw [hS₄.world, hP.world, hon.2.1])
      (by simp only [sN]; rw [← hon.2.1]; simpa using hh) rfl rfl rfl rfl rfl
      (fun i h1 h2 => hq₄ i (by omega) fun x h1' _ _ e => by
        have := C.slot_word fn x (by omega) h1'; simp only [conv_slotB] at e; omega)
      (fun y hy hky => by
        have hcl := hM₁.locs y hy
        simp only [Sel.locVal, sN]
        rw [Sel.writes_apply, hlo]
        by_cases hyc : y < C.k + C.c
        · rw [ite_eq_left hyc] at hcl ⊢
          rw [hO.reg_get _ _ hyc, hp₄ y hyc]
          by_cases hd : d ≤ y ∧ y < d + gf.ret.length
          · rw [ite_eq_left hd, ite_eq_left hd]; exact hres _ (by omega)
          · rw [ite_eq_right hd, ite_eq_right hd]
            have hyk : y < C.k := by
              rcases hky with h | h
              · refine Nat.lt_of_not_le fun hky => ?_
                rw [hL.kill_call _ _ _ y hky hyc] at h
                cases h
              · simp [RegAlloc.Live.defs, RegAlloc.retLen, hgf] at h; omega
            rw [← hO.reg_get _ _ (by omega), hkeep3 y hyk]; exact hcl
        · rw [ite_eq_right hyc] at hcl ⊢
          have hyN : j + y - C.slotB < N := by
            have := C.slot_word fn y hy (by omega); omega
          by_cases hd : d ≤ y ∧ y < d + gf.ret.length
          · rw [ite_eq_left hd, hslot₄ y (by omega) hd.1 hd.2]; exact hres _ (by omega)
          · rw [ite_eq_right hd, hq₄ _ hyN fun x h1 h2 h3 e => hd ⟨by simp only [conv_slotB] at e; omega,
              by simp only [conv_slotB] at e; omega⟩]; exact hcl)
      (fun x h1 h2 => hq₄ _ (by omega) fun x' h1' _ _ e => by
        have := C.save_ne_slot fn x x' h1 h1' (by omega); simp only [conv_slotB] at e; omega)
      (fun i h1 h2 => hq₄ i h2 fun x h1' _ _ e => by
        have := C.slot_word fn x (by omega) h1'; simp only [conv_slotB] at e; omega)
      (fun x hx hs => by
        have hd : ¬ (d ≤ x ∧ x < d + gf.ret.length) := fun hd => by
          rw [hsv x hx hd.1 hd.2] at hs; cases hs
        rw [hO.reg_get _ _ (by omega), hp₄ x (by omega), ite_eq_right hd, ← hO.reg_get _ _ (by omega)]
        exact hkeep3 x hx)
      (fun h => by rw [C.lra_call _ _ _ _ (List.mem_of_getElem? hi)] at h; cases h)
    -- the run counts one entry, the `call`
    have hRA := runAt_oneEntry (s' := sN) (n₁ := al.length) hR L.run (by omega) hrunA hentry1
      (fun i y hi hne hy => by
        by_cases h1 : i < al.length
        · exact Sel.quiet_of_keep laws hrunA hallA i h1 _ hy
        by_cases h2 : i < al.length + 1 + c₃
        · obtain ⟨r, rfl⟩ : ∃ r, i = al.length + 1 + r := ⟨i - al.length - 1, by omega⟩
          rw [Sem.run_add_of (L1.trans L2).run] at hy
          obtain ⟨z, hz, hz1⟩ := run_shift_fst hy
          have := hq3 r z (by omega) hz
          simp only at hz1; rw [hz1]; exact this
        · obtain ⟨r, rfl⟩ : ∃ r, i = al.length + 1 + c₃ + r := ⟨i - al.length - 1 - c₃, by omega⟩
          rw [Sem.run_add_of L123.run] at hy
          exact Sel.quiet_of_keep laws hrunS hallS r (by omega) _ hy)
      rfl rfl
    have hb := (C.flex P).blocks hRR
    have hpre0 : ((abiOps k c mb {}).resPre d).length = 0 := rfl
    have hlen₅ : rw.length ≤ Sel.CallOps.resFuel e.sig.rets := by rw [← hgr]; omega
    refine ⟨al.length + 1 + c₃ + rw.length, m₄, L.run, by omega, by omega,
      Or.inl ⟨⟨s'', hRR, ⟨hRA.state, hb ▸ hRA.oracle, hb ▸ hRA.calls⟩, fn, f, a, j, hM''⟩, ?_, ?_⟩, L.all,
      Sel.machRun_state_add hR.state L.run, hcntN _ (by omega), hE123.add L123.run hES⟩
    · rw [← hon.1]; exact hP.len
    -- the bytes outside the region: the result moves store only inside the region, so each is
    -- the import's return byte, which is the meaning's byte when the import owns it, and which the
    -- `call` and the import keep otherwise
    have h34 : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m₄.mem.bytes y = t₃.mem.bytes y := by
      intro y hy
      have hyo := outside_region hN64 hy
      -- the result moves run from the memory with write permission kept only on the region too
      have hnR := Memory.restrict_narrow t₃.mem (footW lo N)
      have hR3N : Sel.Region (t₃.mem.restrict (footW lo N)) lo N := by
        refine ⟨fun i hi => ⟨by rw [hnR.readable]; exact (hR3.rw i hi).1, ?_⟩, hR3.top⟩
        simp only [Memory.restrict_writable, (hR3.rw i hi).2, Bool.true_and, footW,
          decide_eq_true_eq, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨m₄N, hr₄N, hs₄N, -⟩ := hL.res.run_retW (oracle := oracle) (a := a) hO hE
        (List.mem_of_getElem? hM.hfn) hok'
        (Nat.le_trans (Nat.add_le_add_left (C.fw_call fn _ _ _ (List.mem_of_getElem? hi)) j) hM.room) hdst
        (Nat.le_of_not_lt hnr) hrw (t := { t₃ with mem := t₃.mem.restrict (footW lo N) }) hR3N hsp3
        trivial hh3 trivial
      obtain ⟨hrunSN, -⟩ := Sel.Ops.run_ops (oracle := oracle) (t := { t₃ with mem := t₃.mem.restrict (footW lo N) })
        hO asmLaws laws (t + (al.length + 1 + c₃))
        (by obtain ⟨i1, i2, i3, i4, i5⟩ := hc₃
            exact ⟨i1, i2, i3, i4, hnR.codeAt _ _ (Sel.codeAt_frame hM.wx hF03 _ _ i5)⟩)
        hrip3.symm (Memory.restrict_wx hwx3 _) hs₄N hr₄N
      obtain ⟨m', hrw', hn'⟩ := run_narrow _ hnR hrunSN
      have heq := hrunS.symm.trans hrw'
      have h4 : m₄.mem = m' := by
        injection heq with h; injection h with h1; rw [h1]
      rw [h4]
      show m'.bytes y = t₃.mem.bytes y
      rw [← congrFun hn'.bytes y, (run_frame _ _ _ hrunSN).2.2 y (by
        simp only [Memory.restrict_writable, footW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr (by omega))]
      rfl
    refine ⟨fun y hy hno => ?_, fun y hy ho => ?_⟩
    · rw [h34 y hy, hP.other y hno (fun hs => by
          have := outside_region hN64 hy
          have := scratch_range hsp2 (by omega) hN64 (by omega) y hs; omega)]
      exact hout2 y hy
    · rw [h34 y hy, hP.owned y ho]; exact hon.2.2.1 y ho


open Millipede.X64 in
/-- At a call of an import from a Lin state related to the module's machine run, the blocks stay
apart after the push of any block no larger than the import's stack, and the machine run passes the
call's counted entry; the call need not meet the import's precondition. The argument moves reach
the `call`, which is the run's next counted entry, so Lin's next fill is the one read there. Its gap
is 0, because no own function of positive size sits at the import's symbol, which `avoid` marks,
so the pushed block ends at the running block's `below`, the running frame's word. The open stack
bound puts the import's stack below that word, inside the stack region. -/
theorem callSym_push {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {es : List Export} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} (hk : KC k c) (hsel : SelectedWith k c mb lf P AP) (hwf : P.Wf)
    (hNB : (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
      ((conv k c mb {} bt lf).root P) 0 ≤ 8 * N)
    (hsiteI : ∀ g e, es[g]? = some e → ∀ a, symTab (Sel.fnSym g) = some a →
      Sel.ownSite P AP symTab a = false)
    (hsized : Sel.CodeSized P AP)
    (hstub : ∀ (g : Nat) (gf : Lin.Fn), P.funs[g]? = some gf → gf.code = [] → gf.data = 0)
    {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {m : MState Regs} {t : Nat} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j g : Nat} {args : List Flat.Operand} {d : Nat} {e : Export}
    (hM : Sel.MatchAt (conv k c mb {} bt lf) P AP symTab lo N s m fn f a j)
    (hR : Sel.RunAt linux (Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀) s (m, t))
    (hi : fn.code[s.pc]? = some (.call g args d)) (he : es[g]? = some e)
    (hdep : odepth (conv k c mb {} bt lf).frameModel P (es.map (Export.imp k)) s ≤
      (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
        ((conv k c mb {} bt lf).root P) 0) :
    (∀ dr, dr ≤ (e.imp k).stack → (s.blocks.push dr).Sep) ∧
      ∃ n y, (Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀).state (t + n) = some y ∧
        s.blocks.calls < (Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀).entryCount (t + n) := by
  have hL := abiOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf) (P := P)
    (ms := Sel.fnSym P.main)
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk platOk_linux
  have himp : impAt P (es.map (Export.imp k)) s = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn, g, hM.hfn, hi, by simp [he]⟩
  -- the call block's argument moves reach the `call`
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, -, hdst⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [Sel.AbiOps.callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hok' := hC.sel.ok
  obtain ⟨_, _, _, hk', -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  have hnr : ¬ (abiOps k c mb {}).maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf hsfg.ok)
  obtain ⟨t₁, hrun1, hst1, hmem1, hw1, hsp1, -, -, -⟩ := hL.run_argLd (oracle := oracle) hO hE hM
    hok' (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hal'
  have hcode := hC.code
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  obtain ⟨hc₂, -⟩ := Sel.seqAt_append asmLaws hc₂
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1
  -- the import's stack lies below the running frame's word
  have hdep' : s.depth (conv k c mb {} bt lf).frameModel P + (e.imp k).stack ≤
      (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
        ((conv k c mb {} bt lf).root P) 0 := by
    simpa only [odepth, himp] using hdep
  have hdl := hM.depth_le
  have htop := hM.region.top
  have hjN := (Sel.matchAt_room hM).1
  have hjS : (e.imp k).stack ≤ 8 * j := by omega
  have hj0 : 0 < j := by simp only [Export.imp] at hdep'; omega
  have hN64 : lo + 8 * N < 2 ^ 64 := by omega
  -- the `call` is a counted entry, whose fill has gap 0
  obtain ⟨ag, hag'⟩ := seqAt_callSym hc₂
  have hagS : symTab (Sel.fnSym g) = some ag := hag'
  obtain ⟨t₂, hst2, -⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := t + al.length) (lo := lo) (N := N) (i := j - 1)
      (hmem1 ▸ hc₂) hag' hpcA (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hM.sp) (by omega)
      (hmem1 ▸ hM.region) (by rw [hw1]; exact hM.halted)
  have hcallAt : arch.isa.callAt t₁ = some ag := callAt_callSym (hmem1 ▸ hc₂) hag' hpcA
  have hsite : Sel.ownSite P AP symTab (arch.isa.pc t₁.regs) = true := by
    rw [hpcA]; refine Sel.ownSite_of_block hM.hfn hM.hf hM.addr hC.blk ?_
    have h1 := hL.xfer_len g; have := hL.xfer_pos
    simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
    rw [Asm.seqSize_append, Asm.seqSize_append, h1]; omega
  have hentry1 : Sel.ownEntry P AP symTab t₁ = true := by
    simp only [Sel.ownEntry, hcallAt, hsite, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true', show t₁.world.halted = false by rw [hw1]; exact hM.halted, true_and]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by
      rw [List.getElem?_take, ite_eq_left (List.getElem?_eq_some_iff.1 hgf).1]; exact hfg⟩,
      by rw [hsfg.name]; exact hagS⟩
  let run := Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀
  have hst1R : run.state (t + al.length) = some (t₁, t + al.length) :=
    Sel.machRun_state_add hR.state hrunA
  have hent1 : run.entryAt (t + al.length) = true := (Sel.machRun_entryAt hst1R).trans hentry1
  have hcnt1 : run.entryCount (t + al.length) = s.blocks.calls := by
    rw [hR.calls]
    exact Sel.entryCount_none _ fun i hi => by
      obtain ⟨y, hy⟩ := Sel.M_run_mid hrunA (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add hR.state hy)).trans
        (Sel.quiet_of_keep laws hrunA hallA i hi _ hy)
  have hgap : (s.blocks.oracle s.blocks.calls).gap = 0 := by
    rw [hR.oracle, ← hcnt1, MachineRun.oracle_at _ hent1 hst1R]
    exact ownFill_gap_zero hcallAt (hsiteI g e he ag hagS) hsized hstub
  -- the pushed block ends at the running block's `below`
  obtain ⟨blk, rest, hbs, hbelow⟩ := Sel.framesB_head hM.frames
  have hcur : s.blocks.cur = blk := (List.cons.inj hbs).1
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  refine ⟨fun dr hdr => ?_, al.length + 1, (t₂, t + (al.length + 1)), ?_, ?_⟩
  · obtain ⟨-, hnest⟩ := Sel.MatchAt.nested hM
    exact push_sep_of_fits hnest (by omega) hM.lent
      (by simp only [clampGap, gapCap, hgap, hcur, hbelow, hwaj]; omega)
  · refine Sel.machRun_state_add hR.state ?_
    rw [Sem.run_add_of hrunA 1]; exact Sem.run_one hst2
  · have := run.entryCount_succ_of_entry hent1
    rw [hcnt1] at this; rw [← Nat.add_assoc, this]; omega

open Millipede.X64 in
/-- At a call of an import from a Lin state related to the module's machine run, the block Lin
pushes for the import, of any size no larger than the import's stack, lies in the stack region.
The proof is `callSym_push`'s: the fill read at the call has gap 0, so the block ends at the
running block's `below`, and the open stack bound puts its start inside the region. -/
theorem callSym_place {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {es : List Export} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} (hk : KC k c) (hsel : SelectedWith k c mb lf P AP) (hwf : P.Wf)
    (hNB : (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
      ((conv k c mb {} bt lf).root P) 0 ≤ 8 * N)
    (hsiteI : ∀ g e, es[g]? = some e → ∀ a, symTab (Sel.fnSym g) = some a →
      Sel.ownSite P AP symTab a = false)
    (hsized : Sel.CodeSized P AP)
    (hstub : ∀ (g : Nat) (gf : Lin.Fn), P.funs[g]? = some gf → gf.code = [] → gf.data = 0)
    {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {m : MState Regs} {t : Nat} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j g : Nat} {args : List Flat.Operand} {d : Nat} {e : Export}
    (hM : Sel.MatchAt (conv k c mb {} bt lf) P AP symTab lo N s m fn f a j)
    (hR : Sel.RunAt linux (Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀) s (m, t))
    (hi : fn.code[s.pc]? = some (.call g args d)) (he : es[g]? = some e)
    (hdep : odepth (conv k c mb {} bt lf).frameModel P (es.map (Export.imp k)) s ≤
      (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
        ((conv k c mb {} bt lf).root P) 0) :
    ∀ dr, dr ≤ (e.imp k).stack →
      lo ≤ (s.blocks.calleeBase dr).toNat ∧ (s.blocks.calleeBase dr).toNat + dr ≤ lo + 8 * N := by
  have hL := abiOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf) (P := P)
    (ms := Sel.fnSym P.main)
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk platOk_linux
  have himp : impAt P (es.map (Export.imp k)) s = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn, g, hM.hfn, hi, by simp [he]⟩
  -- the call block's argument moves reach the `call`
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, -, hdst⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [Sel.AbiOps.callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hok' := hC.sel.ok
  obtain ⟨_, _, _, hk', -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  have hnr : ¬ (abiOps k c mb {}).maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf hsfg.ok)
  obtain ⟨t₁, hrun1, hst1, hmem1, hw1, hsp1, -, -, -⟩ := hL.run_argLd (oracle := oracle) hO hE hM
    hok' (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hal'
  have hcode := hC.code
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  obtain ⟨hc₂, -⟩ := Sel.seqAt_append asmLaws hc₂
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1
  -- the import's stack lies below the running frame's word
  have hdep' : s.depth (conv k c mb {} bt lf).frameModel P + (e.imp k).stack ≤
      (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
        ((conv k c mb {} bt lf).root P) 0 := by
    simpa only [odepth, himp] using hdep
  have hdl := hM.depth_le
  have htop := hM.region.top
  have hjN := (Sel.matchAt_room hM).1
  have hjS : (e.imp k).stack ≤ 8 * j := by omega
  have hj0 : 0 < j := by simp only [Export.imp] at hdep'; omega
  have hN64 : lo + 8 * N < 2 ^ 64 := by omega
  -- the `call` is a counted entry, whose fill has gap 0
  obtain ⟨ag, hag'⟩ := seqAt_callSym hc₂
  have hagS : symTab (Sel.fnSym g) = some ag := hag'
  obtain ⟨t₂, hst2, -⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := t + al.length) (lo := lo) (N := N) (i := j - 1)
      (hmem1 ▸ hc₂) hag' hpcA (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hM.sp) (by omega)
      (hmem1 ▸ hM.region) (by rw [hw1]; exact hM.halted)
  have hcallAt : arch.isa.callAt t₁ = some ag := callAt_callSym (hmem1 ▸ hc₂) hag' hpcA
  have hsite : Sel.ownSite P AP symTab (arch.isa.pc t₁.regs) = true := by
    rw [hpcA]; refine Sel.ownSite_of_block hM.hfn hM.hf hM.addr hC.blk ?_
    have h1 := hL.xfer_len g; have := hL.xfer_pos
    simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
    rw [Asm.seqSize_append, Asm.seqSize_append, h1]; omega
  have hentry1 : Sel.ownEntry P AP symTab t₁ = true := by
    simp only [Sel.ownEntry, hcallAt, hsite, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true', show t₁.world.halted = false by rw [hw1]; exact hM.halted, true_and]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by
      rw [List.getElem?_take, ite_eq_left (List.getElem?_eq_some_iff.1 hgf).1]; exact hfg⟩,
      by rw [hsfg.name]; exact hagS⟩
  let run := Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀
  have hst1R : run.state (t + al.length) = some (t₁, t + al.length) :=
    Sel.machRun_state_add hR.state hrunA
  have hent1 : run.entryAt (t + al.length) = true := (Sel.machRun_entryAt hst1R).trans hentry1
  have hcnt1 : run.entryCount (t + al.length) = s.blocks.calls := by
    rw [hR.calls]
    exact Sel.entryCount_none _ fun i hi => by
      obtain ⟨y, hy⟩ := Sel.M_run_mid hrunA (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add hR.state hy)).trans
        (Sel.quiet_of_keep laws hrunA hallA i hi _ hy)
  have hgap : (s.blocks.oracle s.blocks.calls).gap = 0 := by
    rw [hR.oracle, ← hcnt1, MachineRun.oracle_at _ hent1 hst1R]
    exact ownFill_gap_zero hcallAt (hsiteI g e he ag hagS) hsized hstub
  -- the pushed block ends at the running block's `below`
  obtain ⟨blk, rest, hbs, hbelow⟩ := Sel.framesB_head hM.frames
  have hcur : s.blocks.cur = blk := (List.cons.inj hbs).1
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  -- with gap 0 the block starts `dr` below the running block's `below`, the running frame's word
  intro dr hdr
  have hbel : s.blocks.cur.below.toNat = lo + 8 * j := by rw [hcur, hbelow, hwaj]
  have hcb : (s.blocks.calleeBase dr).toNat = lo + 8 * j - dr := by
    simp only [Blocks.calleeBase, Fill.calleeBase, clampGap, gapCap, hgap]
    rw [UInt64.toNat_sub_of_le, UInt64.toNat_ofNat_of_lt'] <;>
      first | omega | (simp only [UInt64.size] at *; omega) |
        (rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt'] <;>
          first | omega | (simp only [UInt64.size] at *; omega))
  omega

end Millipede.Comp.X64
