module

public import Millipede.Target.X64.AbiFoot

@[expose] public section

/-!
# The relation of a running Lin state with lent blocks to a machine state

A call from outside the program may lend the callee ranges of the caller's memory, which Lin's run
holds as lent blocks beside the live activation blocks. The selection's relation `MatchAt` asks
that no block be lent, because the stack holds every block it relates. The relation `MatchL` of this
module keeps `MatchAt` for the Lin state with its lent blocks removed (`strip`), which describes the
stack exactly as before, and adds `LentOk` for the lent blocks: the machine holds Lin's bytes there,
every lent byte is readable, every byte of a writable lent range is writable, and each lent block
lies apart from the stack region, on either side of it, and below `2 ^ 47`.

`MatchAt` reads memory only through its bytes, its permissions on the stack region and the facts
that the code is loaded and no byte is both writable and executable, so it moves to any memory
that agrees on those (`matchAt_perm`). In particular it moves to the memory with write permission
kept only on the stack region (`matchAt_restrict`), from which a machine run can store nowhere
else; that is how a step of the old simulation is shown to keep every lent byte.

Theorem map: `blockOk_perm` gives `framesB_perm`, which gives `matchAt_perm`; `loaded_restrict` and
`matchAt_perm` give `matchAt_restrict`. `holds_strip_or` splits an allowed access into one of a live block,
which `MatchAt.access` finds on the stripped state, or one of a lent block, which `LentOk` relates.
-/

namespace Millipede.Sel

open Flat (Heap)

variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat}

/-! ## Moving `MatchAt` to a memory with other permissions -/

/-- A related block stays related in a memory with the same bytes where its bytes are readable and
writable. -/
theorem blockOk_perm {m m' : Memory} {h : Heap} {base : UInt64} {n : Nat} (hB : BlockOk m h base n)
    (hb : m'.bytes = m.bytes)
    (hrw : ∀ t, t < n → m'.readable (base + UInt64.ofNat t) = true ∧
      m'.writable (base + UInt64.ofNat t) = true) :
    BlockOk m' h base n :=
  fun t ht => ⟨(hrw t ht).1, (hrw t ht).2, by rw [hb]; exact (hB t ht).2.2⟩

/-- The stack holds the same activations in a memory with the same bytes whose stack region is
readable and writable, because the frames read only bytes and the blocks, which lie in the region,
read their permissions there. -/
theorem framesB_perm {m m' : Memory} {h : Heap} (hb : m'.bytes = m.bytes) (hR : Region m' lo N) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat} {rv : RegView}
    {r : UInt64}, FramesB C P AP symTab lo N m h g fr st bs j rv r →
    FramesB C P AP symTab lo N m' h g fr st bs j rv r := by
  have hw : ∀ i, word m' lo i = word m lo i := fun i => word_congr fun _ _ => by rw [hb]
  -- a block of the activation at word `j` lies in the region
  have hblk : ∀ g j, j + C.fw (calleeFn P g) ≤ N → ∀ t, t < (calleeFn P g).data →
      m'.readable (wa lo (j + C.off (calleeFn P g)) + UInt64.ofNat t) = true ∧
      m'.writable (wa lo (j + C.off (calleeFn P g)) + UInt64.ofNat t) = true := by
    intro g j hj t ht
    have := C.off_data (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have h1 := hR.rw (8 * (j + C.off (calleeFn P g)) + t) (by omega)
    rwa [wa_add, Nat.add_assoc]
  intro st
  induction st with
  | nil =>
    intro g fr bs j rv r hFr
    have hle := (framesB_le _ _ _ _ _ _ _ hFr).1
    obtain ⟨hbs, hB, hbot, hl⟩ := hFr
    exact ⟨hbs, blockOk_perm hB hb (hblk g j hle), hbot.congr fun i _ _ => hw i,
      locsOk_congr (fun _ _ _ => hw _) hl⟩
  | cons a st ih =>
    intro g fr bs j rv r hFr
    have hle := (framesB_le _ _ _ _ _ _ _ hFr).1
    obtain ⟨rest, hbs, hB, hl, hret, rv₀, hv, hF'⟩ := hFr
    refine ⟨rest, hbs, blockOk_perm hB hb (hblk g j hle), locsOk_congr (fun _ _ _ => hw _) hl,
      by rw [retVal_congr fun i _ _ => hw i]; exact hret, rv₀, fun x hx => ?_, ih hF'⟩
    rw [hv x hx]; simp only [callerView, hw]

/-- `MatchAt` holds of a machine state with the same registers, world and bytes whose memory
keeps the program loaded, no byte writable and executable, the stack region readable and writable,
and the convention's facts about system calls. -/
theorem matchAt_perm {s : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hregs : m'.regs = m.regs) (hw : m'.world = m.world) (hb : m'.mem.bytes = m.mem.bytes)
    (hwx : m'.mem.WxorX) (hL : AP.Loaded symTab m'.mem) (hR : Region m'.mem lo N)
    (hsys : C.sys symTab m'.mem)
    (hscr : ∀ i y, C.scr symTab lo (wa lo i) y → y.toNat < lo + 8 * i ∧ m'.mem.writable y = true) :
    MatchAt C P AP symTab lo N s m' fn f a j where
  world := hw.trans hM.world
  run := hM.run
  wx := hwx
  loaded := hL
  region := hR
  hfn := hM.hfn
  hf := hM.hf
  addr := hM.addr
  ok := hM.ok
  pc := hM.pc
  rip := by rw [hregs]; exact hM.rip
  sp := by rw [hregs]; exact hM.sp
  frames := by rw [hregs]; exact framesB_perm hb hR hM.frames
  chain := hM.chain
  syms := hM.syms
  regOk := by rw [hregs]; exact hM.regOk
  sys := hsys
  scr := hscr
  lent := hM.lent

/-- A program loaded in memory `m` is loaded in `m` with write permission kept only where `W`
says, because restricting writes keeps code, constants and their permissions to read and execute. -/
theorem loaded_restrict {m : Memory} (hL : AP.Loaded symTab m) (W : UInt64 → Bool) :
    AP.Loaded symTab (m.restrict W) := by
  have hn := Memory.restrict_narrow m W
  refine ⟨fun f hf => ?_, fun d hd => ?_⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hL.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hL.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]

/-- `MatchAt` holds of the machine state whose memory keeps write permission only where `W` says,
when `W` accepts the stack region and the convention's facts about system calls hold there. -/
theorem matchAt_restrict {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (W : UInt64 → Bool)
    (hW : ∀ i, i < 8 * N → W (UInt64.ofNat (lo + i)) = true)
    (hsys : C.sys symTab (m.mem.restrict W))
    (hscr : ∀ i y, C.scr symTab lo (wa lo i) y → y.toNat < lo + 8 * i ∧
      (m.mem.restrict W).writable y = true) :
    MatchAt C P AP symTab lo N s { m with mem := m.mem.restrict W } fn f a j :=
  have hn := Memory.restrict_narrow m.mem W
  matchAt_perm hM rfl rfl rfl (Memory.restrict_wx hM.wx W) (loaded_restrict hM.loaded W)
    ⟨fun i hi => ⟨by rw [hn.readable]; exact (hM.region.rw i hi).1, by
      rw [Memory.restrict_writable, (hM.region.rw i hi).2, hW i hi]; rfl⟩, hM.region.top⟩
    hsys hscr

/-! ## The relation with lent blocks -/

/-- Lin state `s` with no lent blocks. -/
def strip (s : Lin.State) : Lin.State := { s with blocks := { s.blocks with lent := [] } }

@[simp] theorem strip_lent (s : Lin.State) : (strip s).blocks.lent = [] := rfl
@[simp] theorem strip_live (s : Lin.State) : (strip s).blocks.live = s.blocks.live := rfl
@[simp] theorem strip_mem (s : Lin.State) : (strip s).mem = s.mem := rfl

/-- The lent blocks of Lin state `s` are related to memory `m` outside the stack region of `N`
words from `lo`, where the caller lends the ranges `wr` writable. This is proof-only evidence. -/
structure LentOk (lo N : Nat) (wr : List (UInt64 × Nat)) (s : Lin.State) (m : Memory) : Prop where
  /-- every lent byte is readable and holds Lin's byte -/
  bytes : ∀ blk ∈ s.blocks.lent, ∀ t, t < blk.size →
    m.readable (blk.base + UInt64.ofNat t) = true ∧
      m.bytes (blk.base + UInt64.ofNat t) = s.mem (blk.base + UInt64.ofNat t)
  /-- every lent block lies below or above the stack region -/
  apart : ∀ blk ∈ s.blocks.lent, blk.base.toNat + blk.size ≤ lo ∨ lo + 8 * N ≤ blk.base.toNat
  /-- every lent block ends at or below `2 ^ 47` -/
  canon : ∀ blk ∈ s.blocks.lent, blk.base.toNat + blk.size ≤ 2 ^ 47
  /-- every byte of a writable lent range is writable -/
  writable : ∀ r ∈ wr, ∀ t, t < r.2 → m.writable (r.1 + UInt64.ofNat t) = true

/-- A running Lin state `s` with lent blocks is matched by the machine state `m`: `MatchAt` holds
of `s` without its lent blocks, and `LentOk` of the lent blocks, which the caller lends writable
where `wr` says. This is proof-only evidence. -/
structure MatchL (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64)
    (lo N : Nat) (wr : List (UInt64 × Nat)) (s : Lin.State) (m : MState A.isa.Regs) (fn : Lin.Fn)
    (f : Asm.Fn A) (a : UInt64) (j : Nat) : Prop where
  /-- the stack is related as without lent blocks -/
  base : MatchAt C P AP symTab lo N (strip s) m fn f a j
  /-- the lent blocks are related -/
  lent : LentOk lo N wr s m.mem

/-- An access that the blocks of a Lin state allow lies in a live block, so the state without lent
blocks allows it too, or in a lent block. -/
theorem holds_strip_or {s : Lin.State} {ad : UInt64} {n : Nat} (hh : s.blocks.holds ad n = true) :
    (strip s).blocks.holds ad n = true ∨
      ∃ blk ∈ s.blocks.lent, Lin.inDataN blk.base blk.size ad n = true := by
  simp only [Blocks.holds, Blocks.reach, List.any_append, Bool.or_eq_true, List.any_eq_true] at hh ⊢
  rcases hh with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

end Millipede.Sel
