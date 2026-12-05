module

public import Millipede.Object.ModuleLock

@[expose] public section

/-!
# The modules' passes on the program the modules make together

Each module runs the identity operations, the branch pass and the allocation on its own
functions. Renumbered into the program the modules make together, the modules' functions after
each pass form a program. `Run.f1` says that the renumbered functions after the identity operations
are the program the modules make together after them, and `Run.lens_q` and `Run.lens_p` that each
pass keeps the block lengths of the modules.
-/

namespace Millipede.Mod

open Lin (Instr)

/-! ## The identity operations -/

theorem idOp_ren (renumbering : Nat → Nat) (i : Instr) :
    RegAlloc.idOp (i.ren renumbering) = (RegAlloc.idOp i).ren renumbering := by
  cases i with
  | bin op x a b =>
    cases b with
    | imm w => simp only [Lin.Instr.ren, RegAlloc.idOp]; split <;> rfl
    | slot _ => rfl
  | _ => rfl

theorem idOpsFn_renN (renumbering : Nat → Nat) (n : String) (f : Lin.Fn) :
    RegAlloc.idOpsFn (f.renN renumbering n) = (RegAlloc.idOpsFn f).renN renumbering n := by
  simp [RegAlloc.idOpsFn, Lin.Fn.renN, idOp_ren]

/-- Renumbering commutes with a map of each function that commutes with renaming. -/
theorem renumber_map (srcs : List Src) (fns : List (List Lin.Fn)) (g : Lin.Fn → Lin.Fn)
    (hg : ∀ f renumbering n, g (f.renN renumbering n) = (g f).renN renumbering n) :
    (renumber srcs (fns.map (·.map g))).1 = (renumber srcs fns).1.map g := by
  have h0 := renumber_fst srcs fns id
  rw [List.map_id] at h0
  rw [renumber_fst srcs fns (·.map g), h0, List.map_flatMap]
  congr 1; funext x
  simp only [renBlock, id, List.map_map]
  rw [List.zip_map_left, List.map_map]
  exact List.map_congr_left fun y _ => (hg _ _ _).symm

/-- Two maps of lists of one length agree when they agree position by position. -/
theorem map_eq_map {α β γ : Type} {as : List α} {bs : List β} {f : α → γ} {g : β → γ}
    (hl : as.length = bs.length) (h : ∀ (m : Nat) a b, as[m]? = some a → bs[m]? = some b → f a = g b) :
    as.map f = bs.map g := by
  apply List.ext_getElem?
  intro m
  simp only [List.getElem?_map]
  cases ha : as[m]? with
  | none =>
    have : bs[m]? = none := by
      rw [List.getElem?_eq_none_iff] at ha ⊢; omega
    simp [this]
  | some a =>
    obtain ⟨b, hb⟩ : ∃ b, bs[m]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 ha).1; omega)⟩
    simp [hb, h m a b ha hb]

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The module, compile and passes at number `m`, with the facts of the passes. -/
theorem Run.at (R : Run T o srcs outs pss) {m : Nat} {s : Src} (hs : srcs[m]? = some s) :
    ∃ out ps, outs[m]? = some out ∧ pss[m]? = some ps ∧ ModRun T o s out ps ∧
      PassFacts T o (out.imports.toArray[·]?) out.imports.length s.lin ps := by
  obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  obtain ⟨ps, hp⟩ : ∃ ps, pss[m]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  have M := R.run m s out ps hs ho hp
  exact ⟨out, ps, ho, hp, M, PassFacts.of M.passes⟩

theorem Run.ps_at (R : Run T o srcs outs pss) {m : Nat} {s : Src} {ps : Passes}
    (hs : srcs[m]? = some s) (hp : pss[m]? = some ps) :
    ∃ out, outs[m]? = some out ∧ ModRun T o s out ps ∧
      PassFacts T o (out.imports.toArray[·]?) out.imports.length s.lin ps := by
  obtain ⟨out, ps', ho, hp', M, F⟩ := R.at hs
  rw [hp] at hp'; cases hp'
  exact ⟨out, ho, M, F⟩

theorem Run.lens (R : Run T o srcs outs pss) (sel : Passes → List Lin.Fn)
    (h : ∀ {own : List Lin.Fn} {ps : Passes} {sigs : Nat → Option Sig} {base : Nat},
      PassFacts T o sigs base own ps → (sel ps).length = own.length) : Lens srcs pss sel := by
  intro m s ps hs hp
  obtain ⟨out, -, -, F⟩ := R.ps_at hs hp
  exact h F

/-- The functions after the identity operations, renumbered, are the program the modules make
together after the identity operations. -/
theorem Run.f1 (R : Run T o srcs outs pss) :
    (renumber srcs (pss.map (·.f1))).1 =
      if o.idOps then (renumber srcs (srcs.map (·.lin))).1.map RegAlloc.idOpsFn
      else (renumber srcs (srcs.map (·.lin))).1 := by
  have hm : pss.map (·.f1) =
      srcs.map fun s => if o.idOps then s.lin.map RegAlloc.idOpsFn else s.lin :=
    map_eq_map R.pss_len (fun m ps s hp hs => by
      obtain ⟨_, _, _, F⟩ := R.ps_at hs hp; exact F.f1)
  rw [hm]
  split
  · rw [← renumber_map _ _ _ (fun f renumbering n => idOpsFn_renN renumbering n f), List.map_map]; rfl
  · simp

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

theorem Run.lens_q (R : Run T o srcs outs pss) : Lens srcs pss (·.q) :=
  R.lens _ fun F => F.lengths.2.1

theorem Run.lens_p (R : Run T o srcs outs pss) : Lens srcs pss (·.p) :=
  R.lens _ fun F => F.lengths.2.2.1

/-- Function `j` of a module after allocation has code. -/
theorem PassFacts.code_p {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} {f : Lin.Fn} (hf : ps.p[j]? = some f) :
    f.code ≠ [] := by
  obtain ⟨a, ha⟩ : ∃ a, ps.q[j]? = some a := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j a f ha hf
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1.1.1.1.1

/-- Function `j` of a module after allocation is well formed in the module's view. -/
theorem PassFacts.wf_p {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn} {ps : Passes}
    (F : PassFacts T o sigs base own ps) {j : Nat} {f : Lin.Fn} (hf : ps.p[j]? = some f) :
    wfFn ((view base (stubAt sigs (·.frame)) ps.p).funs.toArray[·]?) (base + j) f = true := by
  obtain ⟨a, ha⟩ : ∃ a, ps.q[j]? = some a := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j a f ha hf
  simp only [Bool.and_eq_true, Nat.zero_add, List.getElem?_toArray] at h
  simpa only [List.getElem?_toArray] using h.1.1.2

end Millipede.Mod

namespace Millipede.Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

theorem Run.length_f1 (R : Run T o srcs outs pss) :
    (renumber srcs (pss.map (·.f1))).1.length = (combined srcs).1.funs.length := by
  rw [R.f1]; split <;> simp [combined]

/-! ## The entry copies and zeros -/

end Millipede.Mod
