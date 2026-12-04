module

public import Millipede.Target.X64.SelectCall

@[expose] public section

/-!
# Stack alignment at calls under the standard convention

System V requires `rsp` to be a multiple of 16 at every `call`. Under the standard convention
each x64 frame that is not empty is rounded so that the frame and the return address of a
function that returns, or the frame alone of `main`, are an even number of words. The frame
relation places each activation at a stack word below the top of the stack region, by the frame
words of the activations below it, so when the top is a multiple of 16 every activation that makes
a call starts its frame at a multiple of 16, which is where `rsp` is when it calls.
-/

namespace Millipede.X64

open Sel

variable {k c : Nat} {mb : Sel.Flags} {pl : Plat} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- A function that holds a `call` instruction or a call of a C function, so that it has a frame
and is entered with the stack as the standard convention aligns it. -/
def Calls (fn : Lin.Fn) : Prop :=
  (∃ (pc g : Nat) (args : List Flat.Operand) (d : Nat), fn.code[pc]? = some (.call g args d)) ∨
    ∃ (pc : Nat) (sym : String) (nr : Bool) (d : Nat) (args : List Flat.ExtArg) (n : Nat),
      fn.code[pc]? = some (.ext sym nr d args (some n))

/-- A function that makes a call has some instruction. -/
theorem Calls.code {fn : Lin.Fn} (h : Calls fn) : ∃ (pc : Nat) (ins : Lin.Instr), fn.code[pc]? = some ins := by
  rcases h with ⟨pc, _, _, _, h⟩ | ⟨pc, _, _, _, _, _, h⟩
  · exact ⟨pc, _, h⟩
  · exact ⟨pc, _, h⟩

/-- Every function that some `call` of `P` names and that itself makes a call returns. A function
without a call, such as the code-less stand-in of another module's function in a module's view,
needs nothing. -/
def CalleesReturn (P : Lin.Prog) : Prop :=
  ∀ (i : Nat) (fi : Lin.Fn) (pc g : Nat) (args : List Flat.Operand) (d : Nat), P.funs[i]? = some fi →
    fi.code[pc]? = some (.call g args d) → Calls (calleeFn P g) →
    returns (calleeFn P g) = true

theorem frameless_of_calls {fn : Lin.Fn} (h : Calls fn) : frameless k c fn = false := by
  rcases h with ⟨pc, g, args, d, h⟩ | ⟨pc, sym, nr, d, args, n, h⟩
  · exact frameless_call (List.mem_of_getElem? h)
  · cases hf : frameless k c fn with
    | false => rfl
    | true =>
      simp only [frameless, Bool.and_eq_true, List.all_eq_true] at hf
      simpa using (hf.2 _ (List.mem_of_getElem? h)).1

/-- The parity of the bottom activation's words: `main` does not return, so its frame alone is an
even number of words, while a function an outside caller entered returns, so its frame and its
return address are. -/
def BotParity (P : Lin.Prog) : Sel.Bottom → Prop
  | .main => returns (calleeFn P P.main) = false
  | .ext g _ _ => returns (calleeFn P g) = true

/-- Under the standard convention, in a program whose callees return, with a bottom activation of
the parity `BotParity` gives, the frame relation puts an activation that makes a call at an even
number of stack words below the top `N`. -/
theorem frames_even {bt : Sel.Bottom} (hcr : CalleesReturn P)
    (hbot : BotParity P bt) {mem : Memory} {heap : Flat.Heap} :
    ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (bs : List Block) (j : Nat) (rv : RegView)
      (r : UInt64),
      FramesB (conv k c mb pl bt lf) P A symTab lo N mem heap g fr st bs j rv r →
      Lin.BChain (frameModel.words k c) P ((conv k c mb pl bt lf).root P) g st →
      Calls (calleeFn P g) → j ≤ N ∧ (N - j) % 2 = 0
  | [], g, fr, bs, j, rv, r, hF, hC, hcall => by
    simp only [Lin.BChain] at hC; subst hC
    have he := abiW_even k c (calleeFn P ((conv k c mb pl bt lf).root P)) (frameless_of_calls hcall)
    cases bt with
    | main =>
      have hlast : j + (conv k c mb pl).last (calleeFn P P.main) = N := hF.2.2.1
      simp only [BotParity] at hbot
      simp only [Conv.root, conv, hbot, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at hlast he
      omega
    | ext g' ra regs =>
      have hnext : j + (conv k c mb pl (.ext g' ra regs)).next (calleeFn P g') = N := hF.2.2.1.1
      simp only [BotParity] at hbot
      simp only [Conv.root, conv, hbot, ↓reduceIte] at hnext he
      omega
  | a :: st, g, fr, bs, j, rv, r, hF, hC, hcall => by
    obtain ⟨rest, -, -, -, ⟨fa, args, f, addr, hfa, -, hpc, -⟩, rv', -, hF'⟩ := hF
    have hret := hcr _ _ _ _ _ _ hfa hpc hcall
    have ih := frames_even hcr hbot st a.fn a.frame rest _ rv' 0 hF' hC.2
      (.inl ⟨_, _, _, _, by rw [calleeFn_eq hfa]; exact hpc⟩)
    have he := abiW_even k c (calleeFn P g) (frameless_of_calls hcall)
    simp only [conv, hret, ↓reduceIte] at ih he
    omega

/-- Under the standard convention `rsp` is a multiple of 16 at every call: at a machine state
related to a Lin state in a function that makes a `call` or a call of a C function, in a program whose callees all return, with a
bottom activation of the parity `BotParity` gives and a stack region whose top is a multiple of
16. With `main` at the bottom the top is the stack's top; with an outside caller at the bottom it
is 8 above the return address, which System V puts at 8 more than a multiple of 16. -/
theorem abi_align {bt : Sel.Bottom} (htop : (lo + 8 * N) % 16 = 0)
    (hcr : CalleesReturn P) (hbot : BotParity P bt) {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat} (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P A symTab lo N s m fn f a j)
    (hcall : Calls fn) :
    (m.regs.gpr .rsp).toNat % 16 = 0 := by
  obtain ⟨hj, hev⟩ := frames_even hcr hbot s.stack s.fn s.frame _ j _ _ hM.frames hM.chain
    (by rw [calleeFn_eq hM.hfn]; exact hcall)
  have hsp : m.regs.gpr .rsp = wa lo j := hM.sp
  have htop' := hM.region.top
  have hw : (wa lo j).toNat = lo + 8 * j := by simp only [wa, UInt64.toNat_ofNat']; omega
  rw [hsp, hw]; omega

/-- A function that makes a call is one that `makesCall` accepts. -/
theorem makesCall_of_calls {fn : Lin.Fn} (h : Calls fn) : makesCall fn = true := by
  rcases h with ⟨pc, g, args, d, h⟩ | ⟨pc, sym, nr, d, args, n, h⟩
  · exact List.any_eq_true.2 ⟨_, List.mem_of_getElem? h, rfl⟩
  · exact List.any_eq_true.2 ⟨_, List.mem_of_getElem? h, rfl⟩

/-- A program that passes `alignOk` meets `abi_align`'s whole-program hypotheses with `main` at
the bottom: every callee that makes a call returns, and `main` does not. -/
theorem align_of_alignOk {P : Lin.Prog} (h : alignOk P = true) :
    CalleesReturn P ∧ BotParity P .main := by
  simp only [alignOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨fun i fi pc g args d hi hpc hcall => ?_, h.2⟩
  have hf := List.all_eq_true.1 h.1 fi (List.mem_of_getElem? hi)
  have hins := List.all_eq_true.1 hf _ (List.mem_of_getElem? hpc)
  simpa [makesCall_of_calls hcall] using hins

/-- A selected call of a C function on a platform whose check of alignment is `alignOk` means the
program meets `abi_align`'s whole-program hypotheses with `main` at the bottom, because the
selector accepts a C call only in a program that passes the platform's check. -/
theorem align_of_selInstr {lvo : Option RegAlloc.LiveSets} {i pc : Nat} {fn : Lin.Fn}
    {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    {r : List SI × List (String × List UInt8)}
    (hpl : pl.align = alignOk)
    (h : selInstr k c mb lvo P i pc fn (.ext sym nr d args (some n)) pl = .ok r) :
    CalleesReturn P ∧ BotParity P .main :=
  align_of_alignOk (hpl ▸ alignOk_of_selInstr h)

/-- Under the standard convention `rsp` is a multiple of 16 at a selected call of a C function
with `main` at the bottom of the stack, when the stack region's top is a multiple of 16:
`abi_align` with its whole-program hypotheses from `align_of_selInstr`, on a platform whose check
of alignment is `alignOk`. -/
theorem abi_align_cCall (htop : (lo + 8 * N) % 16 = 0) (hpl : pl.align = alignOk)
    (hsel : SelectedWith k c mb lf P A pl) (hwf : P.Wf) {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : MatchAt (bt := .main) (lf := lf) k c mb pl P A symTab lo N s m fn f a j)
    {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    (m.regs.gpr .rsp).toNat % 16 = 0 := by
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨dd, hsi, -⟩ := hC.instr
  have hsi' : selInstr k c mb (lf.live P) P s.fn s.pc fn (.ext sym nr d args (some n)) pl =
      .ok (b, dd) := hsi
  obtain ⟨hcr, hbot⟩ := align_of_selInstr hpl hsi'
  exact abi_align htop hcr hbot hM (.inr ⟨_, _, _, _, _, _, hi⟩)

end Millipede.X64
