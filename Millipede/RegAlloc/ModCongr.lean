module

public import Millipede.RegAlloc.Branch
public import Millipede.Object.Renumber

@[expose] public section

/-!
# The checks of one function under renumbering

A module checks each of its functions in a view, where the function's number and its callees'
numbers are the module's own, and the program the modules make together holds the same function
under other numbers, with its calls renamed. A check that reads nothing of its callees passes for
the renamed function when it passes for the function, given the same facts at its positions.
`Branch.fnOk_ren` shows this for the branch checker, whose check of a function reads only the
function's own code and the facts of its positions. The allocation checker reads of a callee its
entry map and its number of returned words, so `fnOk_ren` carries its check of a function when the
renamed callees keep those.
-/

namespace Millipede.RegAlloc

open Lin (Instr)

/-- A check of two lists position by position carries over to the lists mapped by `g` when the
check of each pair does. -/
theorem all2_map_imp {α β : Type} {F : Nat → α → α → Bool} {G : Nat → β → β → Bool} (g : α → β)
    (h : ∀ k a b, F k a b = true → G k (g a) (g b) = true) :
    ∀ (k : Nat) (as bs : List α), all2 F k as bs = true → all2 G k (as.map g) (bs.map g) = true
  | _, [], [], _ => rfl
  | k, a :: as, b :: bs, hab => by
    simp only [all2, Bool.and_eq_true, List.map_cons] at hab ⊢
    exact ⟨h k a b hab.1, all2_map_imp g h (k + 1) as bs hab.2⟩
  | _, [], _ :: _, hab | _, _ :: _, [], hab => by simp [all2] at hab

namespace Branch

variable {renumbering : Nat → Nat}

theorem walk_ren (code : Nat → Option Instr) :
    ∀ (fuel : Nat) (F : List Fact) (k : Taken) (l l' : Nat),
      walk (fun l => (code l).map (Instr.ren renumbering)) F k fuel l l' = walk code F k fuel l l'
  | 0, _, _, _, _ => rfl
  | fuel + 1, F, k, l, l' => by
    simp only [walk]
    cases code l with
    | none => rfl
    | some i =>
      cases i <;> simp only [Option.map_some, Instr.ren, walk_ren code fuel]

theorem reaches_ren (code : Nat → Option Instr) (G : Nat → List Fact) (F : List Fact) (k : Taken)
    (fuel l l' : Nat) :
    reaches (fun l => (code l).map (Instr.ren renumbering)) G F k fuel l l' = reaches code G F k fuel l l' := by
  simp only [reaches, walk_ren]

theorem instrRw_ren {code : Nat → Option Instr} {G : Nat → List Fact} {pc : Nat} {ins ins' : Instr}
    (h : instrRw code G pc ins ins' = true) :
    instrRw (fun l => (code l).map (Instr.ren renumbering)) G pc (ins.ren renumbering) (ins'.ren renumbering) = true := by
  cases ins <;> cases ins' <;> simp_all [instrRw, Instr.ren, reaches_ren]
  obtain ⟨⟨⟨rfl, -⟩, -⟩, h⟩ := h; exact h

theorem clean_ren {F : List Fact} {ret : List Flat.Operand} {ins : Instr} :
    clean F ret (ins.ren renumbering) = clean F ret ins := by
  cases ins <;> rfl

theorem succOk_ren {FS FS' : Array (Array (List Fact))} {i j pc : Nat} {ins' : Instr}
    (hrow : ∀ l, factsOf FS' j l = factsOf FS i l) :
    succOk FS' j pc (ins'.ren renumbering) = succOk FS i pc ins' := by
  cases ins' <;> simp [succOk, transfer, dest, Instr.ren, hrow]

theorem succOkN_ren {FS FS' : Array (Array (List Fact))} {i j pc : Nat} {ins' : Instr}
    (hrow : ∀ l, factsOf FS' j l = factsOf FS i l) :
    succOkN FS' j pc (ins'.ren renumbering) = succOkN FS i pc ins' := by
  simp only [succOkN, succOk_ren hrow, hrow]

/-- The branch checker's check of one function passes for the function renamed by `renumbering`,
under any name for both, at a number whose facts are those of its own number. -/
theorem fnOk_ren {FS FS' : Array (Array (List Fact))} {i j : Nat} {fn fn' : Lin.Fn} (n : String)
    (hrow : ∀ l, factsOf FS' j l = factsOf FS i l) (h : fnOk FS i fn fn' = true) :
    fnOk FS' j (fn.renN renumbering n) (fn'.renN renumbering n) = true := by
  simp only [fnOk, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨-, hfr⟩, hdata⟩, hret⟩, h0⟩, hall⟩ := h
  refine ⟨⟨⟨⟨⟨rfl, hfr⟩, hdata⟩, hret⟩, by rw [hrow]; exact h0⟩, ?_⟩
  simp only [Lin.Fn.renN]
  refine all2_map_imp (Instr.ren renumbering) (fun pc a b hab => ?_) 0 fn.code fn'.code hall
  simp only [Bool.and_eq_true] at hab ⊢
  refine ⟨⟨?_, by rw [clean_ren, hrow]; exact hab.1.2⟩, by rw [succOkN_ren hrow]; exact hab.2⟩
  rw [show factsOf FS' j = factsOf FS i from funext hrow]
  have := instrRw_ren (renumbering := renumbering) hab.1.1
  simpa only [List.getElem?_map] using this

end Branch

/-- The allocation checker's check of one instruction carries over to the instructions renamed by
`renumbering`, checked at a function number whose maps are those of the source's, when a call's
callee has under its new number the entry map and the number of returned words it had. -/
theorem instrOk_ren {renumbering : Nat → Nat} {rl rl' : Nat → Nat} {maps maps' : Array (Array LocMap)}
    {i j pc : Nat} {ret ret' : List Flat.Operand} {ins ins' : Instr}
    (hrow : ∀ q, mapOf maps' j q = mapOf maps i q)
    (hcall : ∀ g a d, ins = .call g a d → mapOf maps' (renumbering g) 0 = mapOf maps g 0 ∧ rl' (renumbering g) = rl g)
    (h : instrOk rl maps i pc ret ret' ins ins' = true) :
    instrOk rl' maps' j pc ret ret' (ins.ren renumbering) (ins'.ren renumbering) = true := by
  cases ins with
  | call g a d =>
    cases ins' <;> simp only [instrOk, Bool.false_eq_true, Instr.ren] at h ⊢
    obtain ⟨he, hr⟩ := hcall g a d rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨⟨rfl, by rw [hrow, he]; exact h1⟩, by rw [hrow, hrow, hr]; exact h2⟩
  | _ =>
    cases ins' <;> simp only [instrOk, Instr.ren, hrow, Bool.and_eq_true, beq_iff_eq] at h ⊢ <;>
      (try obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := h) <;> (try obtain ⟨rfl, _⟩ := h) <;> simp_all

/-- The allocation checker's check of one function carries over to the function and its
allocation renamed by `renumbering`, under any names, as `instrOk_ren` says. -/
theorem fnOk_ren {renumbering : Nat → Nat} {rl rl' : Nat → Nat} {maps maps' : Array (Array LocMap)}
    {i j : Nat} {fn fn' : Lin.Fn} (n n' : String)
    (hrow : ∀ q, mapOf maps' j q = mapOf maps i q)
    (hcall : ∀ g a d, Instr.call g a d ∈ fn.code →
      mapOf maps' (renumbering g) 0 = mapOf maps g 0 ∧ rl' (renumbering g) = rl g)
    (h : fnOk rl maps i fn fn' = true) :
    fnOk rl' maps' j (fn.renN renumbering n) (fn'.renN renumbering n') = true := by
  simp only [fnOk, Bool.and_eq_true, beq_iff_eq] at h ⊢
  refine ⟨by simpa [Lin.Fn.renN] using h.1, ?_⟩
  simp only [Lin.Fn.renN]
  have key : ∀ (code code' : List Instr) (pc : Nat), (∀ x ∈ code, x ∈ fn.code) →
      all2 (fun pc ins ins' => instrOk rl maps i pc fn.ret fn'.ret ins ins') pc code code' = true →
      all2 (fun pc ins ins' => instrOk rl' maps' j pc fn.ret fn'.ret ins ins') pc
        (code.map (Instr.ren renumbering)) (code'.map (Instr.ren renumbering)) = true := by
    intro code
    induction code with
    | nil => intro code' pc _ h; cases code' <;> simp_all [all2]
    | cons x xs ih =>
      intro code' pc hsub h
      cases code' with
      | nil => simp [all2] at h
      | cons y ys =>
        simp only [all2, Bool.and_eq_true, List.map_cons] at h ⊢
        exact ⟨instrOk_ren hrow (fun g a d he => hcall g a d (he ▸ hsub x List.mem_cons_self)) h.1,
          ih ys (pc + 1) (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) h.2⟩
  exact key fn.code fn'.code 0 (fun _ h => h) h.2

end Millipede.RegAlloc
