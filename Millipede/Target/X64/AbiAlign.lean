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
  {σ : String → Option UInt64} {lo N : Nat}

/-- Every function that some `call` of `P` names returns. -/
def CalleesReturn (P : Lin.Prog) : Prop :=
  ∀ (i : Nat) (fi : Lin.Fn) (pc g : Nat) (args : List Flat.Operand) (d : Nat), P.funs[i]? = some fi →
    fi.code[pc]? = some (.call g args d) →
    returns (calleeFn P g) = true

/-- A function that holds a `call` instruction. -/
def Calls (fn : Lin.Fn) : Prop :=
  ∃ (pc g : Nat) (args : List Flat.Operand) (d : Nat), fn.code[pc]? = some (.call g args d)

theorem frameless_of_calls {fn : Lin.Fn} (h : Calls fn) : frameless k c fn = false := by
  obtain ⟨pc, g, args, d, h⟩ := h
  exact frameless_call (List.mem_of_getElem? h)

/-- Under the standard convention, in a program whose callees return and whose `main` does not,
the frame relation puts an activation that makes a call at an even number of stack words below
the top `N`. -/
theorem frames_even (ha : mb.abi = true) (hcr : CalleesReturn P)
    (hmain : returns (calleeFn P P.main) = false) {mem : Memory} :
    ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (j : Nat) (rv : RegView) (r : UInt64),
      Frames (conv k c mb pl) P A σ lo N mem g fr st j rv r → BChain (φ.words k c) P P.main g st →
      Calls (calleeFn P g) → j ≤ N ∧ (N - j) % 2 = 0
  | [], g, fr, j, rv, r, hF, hC, hcall => by
    have hlast : j + (conv k c mb pl).last (calleeFn P g) = N := hF.1
    simp only [BChain] at hC; subst hC
    have he := abiW_even k c (calleeFn P P.main) (frameless_of_calls hcall)
    simp only [conv, fwX_abi ha, hmain, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlast he
    omega
  | a :: st, g, fr, j, rv, r, hF, hC, hcall => by
    obtain ⟨-, ⟨fa, args, f, addr, hfa, -, hpc, -⟩, rv', -, hF'⟩ := hF
    have hret := hcr _ _ _ _ _ _ hfa hpc
    have ih := frames_even ha hcr hmain st a.fn a.frame _ rv' 0 hF' hC.2
      ⟨_, _, _, _, by rw [calleeFn_eq hfa]; exact hpc⟩
    have he := abiW_even k c (calleeFn P g) (frameless_of_calls hcall)
    simp only [conv, fwX_abi ha, hret, ↓reduceIte] at ih he
    omega

/-- Under the standard convention `rsp` is a multiple of 16 at every call: at a machine state
related to a Lin state about to run a `call`, in a program whose callees all return and whose
`main` does not, with a stack region whose top is a multiple of 16. -/
theorem abi_align (ha : mb.abi = true) (htop : (lo + 8 * N) % 16 = 0) (hcr : CalleesReturn P)
    (hmain : returns (calleeFn P P.main) = false) {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat} (hM : MatchAt (bt := .main) k c mb pl P A σ lo N s m fn f a j)
    (hcall : ∃ g args d, fn.code[s.pc]? = some (.call g args d)) :
    (m.regs.gpr .rsp).toNat % 16 = 0 := by
  obtain ⟨g, args, d, hc⟩ := hcall
  obtain ⟨hj, hev⟩ := frames_even ha hcr hmain s.stack s.fn s.frame j _ _ hM.frames hM.chain
    ⟨_, _, _, _, by rw [calleeFn_eq hM.hfn]; exact hc⟩
  have hsp : m.regs.gpr .rsp = wa lo j := hM.sp
  have htop' := hM.region.top
  have hw : (wa lo j).toNat = lo + 8 * j := by simp only [wa, UInt64.toNat_ofNat']; omega
  rw [hsp, hw]; omega

end Millipede.X64
