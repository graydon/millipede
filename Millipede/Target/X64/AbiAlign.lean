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

/-- A function that holds a `call` instruction. -/
def Calls (fn : Lin.Fn) : Prop :=
  ∃ (pc g : Nat) (args : List Flat.Operand) (d : Nat), fn.code[pc]? = some (.call g args d)

/-- Every function that some `call` of `P` names and that itself makes a call returns. A function
without a call, such as the code-less stand-in of another module's function in a module's view,
needs nothing. -/
def CalleesReturn (P : Lin.Prog) : Prop :=
  ∀ (i : Nat) (fi : Lin.Fn) (pc g : Nat) (args : List Flat.Operand) (d : Nat), P.funs[i]? = some fi →
    fi.code[pc]? = some (.call g args d) → Calls (calleeFn P g) →
    returns (calleeFn P g) = true

theorem frameless_of_calls {fn : Lin.Fn} (h : Calls fn) : frameless k c fn = false := by
  obtain ⟨pc, g, args, d, h⟩ := h
  exact frameless_call (List.mem_of_getElem? h)

/-- The parity of the bottom activation's words: `main` does not return, so its frame alone is an
even number of words, while a function an outside caller entered returns, so its frame and its
return address are. -/
def BotParity (P : Lin.Prog) : Sel.Bottom → Prop
  | .main => returns (calleeFn P P.main) = false
  | .ext g _ _ => returns (calleeFn P g) = true

/-- Under the standard convention, in a program whose callees return, with a bottom activation of
the parity `BotParity` gives, the frame relation puts an activation that makes a call at an even
number of stack words below the top `N`. -/
theorem frames_even {bt : Sel.Bottom} (ha : mb.abi = true) (hcr : CalleesReturn P)
    (hbot : BotParity P bt) {mem : Memory} :
    ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (j : Nat) (rv : RegView) (r : UInt64),
      Frames (conv k c mb pl bt lf) P A symTab lo N mem g fr st j rv r →
      BChain (frameModel.words k c) P ((conv k c mb pl bt lf).root P) g st →
      Calls (calleeFn P g) → j ≤ N ∧ (N - j) % 2 = 0
  | [], g, fr, j, rv, r, hF, hC, hcall => by
    simp only [BChain] at hC; subst hC
    have he := abiW_even k c (calleeFn P ((conv k c mb pl bt lf).root P)) (frameless_of_calls hcall)
    cases bt with
    | main =>
      have hlast : j + (conv k c mb pl).last (calleeFn P P.main) = N := hF.1
      simp only [BotParity] at hbot
      simp only [Conv.root, conv, fwX_abi ha, hbot, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at hlast he
      omega
    | ext g' ra regs =>
      have hnext : j + (conv k c mb pl (.ext g' ra regs)).next (calleeFn P g') = N := hF.1.1
      simp only [BotParity] at hbot
      simp only [Conv.root, conv, fwX_abi ha, hbot, ↓reduceIte] at hnext he
      omega
  | a :: st, g, fr, j, rv, r, hF, hC, hcall => by
    obtain ⟨-, ⟨fa, args, f, addr, hfa, -, hpc, -⟩, rv', -, hF'⟩ := hF
    have hret := hcr _ _ _ _ _ _ hfa hpc hcall
    have ih := frames_even ha hcr hbot st a.fn a.frame _ rv' 0 hF' hC.2
      ⟨_, _, _, _, by rw [calleeFn_eq hfa]; exact hpc⟩
    have he := abiW_even k c (calleeFn P g) (frameless_of_calls hcall)
    simp only [conv, fwX_abi ha, hret, ↓reduceIte] at ih he
    omega

/-- Under the standard convention `rsp` is a multiple of 16 at every call: at a machine state
related to a Lin state about to run a `call`, in a program whose callees all return, with a
bottom activation of the parity `BotParity` gives and a stack region whose top is a multiple of
16. With `main` at the bottom the top is the stack's top; with an outside caller at the bottom it
is 8 above the return address, which System V puts at 8 more than a multiple of 16. -/
theorem abi_align {bt : Sel.Bottom} (ha : mb.abi = true) (htop : (lo + 8 * N) % 16 = 0)
    (hcr : CalleesReturn P) (hbot : BotParity P bt) {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat} (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P A symTab lo N s m fn f a j)
    (hcall : ∃ g args d, fn.code[s.pc]? = some (.call g args d)) :
    (m.regs.gpr .rsp).toNat % 16 = 0 := by
  obtain ⟨g, args, d, hc⟩ := hcall
  obtain ⟨hj, hev⟩ := frames_even ha hcr hbot s.stack s.fn s.frame j _ _ hM.frames hM.chain
    ⟨_, _, _, _, by rw [calleeFn_eq hM.hfn]; exact hc⟩
  have hsp : m.regs.gpr .rsp = wa lo j := hM.sp
  have htop' := hM.region.top
  have hw : (wa lo j).toNat = lo + 8 * j := by simp only [wa, UInt64.toNat_ofNat']; omega
  rw [hsp, hw]; omega

end Millipede.X64
