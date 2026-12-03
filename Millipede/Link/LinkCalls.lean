module

public import Millipede.Link.EntryStack
public import Millipede.Link.ModuleReturns

@[expose] public section

/-!
# Closed calls that end

A module of a link calls exports of the modules before it, and the link shows that each such call
lies in the callee's domain from the facts that this file proves about the closed run of the
program the linked modules make together. `LinEnds` says that a closed call ends, and `CallsEnd`
that every call that a closed run makes ends. A closed run from a call state is the callee's run
with the caller's activations added under its own until the callee ends (`run_lift_ends`), so a
call ends when the run that makes it later reaches a state with nothing suspended
(`LinEnds.of_call`). That gives `CallsEnd` of every call that ends (`LinEnds.callsEnd`) and of a
run that reaches such states arbitrarily late (`CallsEnd.of_boundaries`). An open call that reaches
a state that ends returns (`oreturns_of_final`), and `argsAt_exists` gives a frame that holds an
export's argument words.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-! ## Calls of a closed run end -/

/-- The closed Lin call of function `g` of `Q` from frame `f`, heap `h` and world `w` ends: its run
reaches a halted world or `ret` of the function it entered with nothing suspended. -/
def LinEnds (costModel : CostModel) (Q : Lin.Prog) (oracle : Oracle) (g : Nat) (f : Frame)
    (h : Heap) (w : World) (b : Blocks) : Prop :=
  ∃ n s, (Lin.sem costModel Q).run oracle (linEntry g f h w b) n = some s ∧ OFinal Q s

/-- Every call that the closed run of `Q` from `s₀` makes in a running world ends. -/
def CallsEnd (costModel : CostModel) (Q : Lin.Prog) (oracle : Oracle) (s₀ : State) : Prop :=
  ∀ m u fn G args d, (Lin.sem costModel Q).run oracle s₀ m = some u → u.world.halted = false →
    Q.funs[u.fn]? = some fn → fn.code[u.pc]? = some (.call G args d) →
    LinEnds costModel Q oracle G (Frame.ofList (args.map (Operand.eval u.frame)))
      (u.blocks.enterHeap u.mem ((Q.funs[G]?.map (·.data)).getD 0)) u.world (u.blocks.push ((Q.funs[G]?.map (·.data)).getD 0))

/-- A halted Lin state stays where it is. -/
theorem lin_run_halted {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle} {u : State}
    (hh : u.world.halted = true) : ∀ n, (Lin.sem costModel Q).run oracle u n = some u
  | 0 => rfl
  | n + 1 => by
    rw [Sem.run_succ, show (Lin.sem costModel Q).step oracle u = some u from Lin.step_halted costModel Q oracle u hh,
      Option.bind_some]
    exact lin_run_halted hh n

/-- A running state at `ret` with nothing suspended takes no Lin step. -/
theorem lin_step_ret {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle} {s : State}
    {fn : Lin.Fn} (hw : s.world.halted = false) (hst : s.stack = []) (hf : Q.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some .ret) : Lin.step costModel Q oracle s = none := by
  rw [Lin.step_fetch hw hf hi rfl]
  simp [Lin.exec, hst]

/-- A closed run from a state that ends stays there: a halted state stutters, and `ret` with
nothing suspended takes no step. -/
theorem lin_run_from_final {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle} {z u : State}
    (hz : OFinal Q z) {e : Nat} (h : (Lin.sem costModel Q).run oracle z e = some u) : u = z := by
  rcases hz with hh | ⟨fn, hst, hf, hi⟩
  · rw [lin_run_halted hh] at h; exact (Option.some.inj h).symm
  by_cases hh : z.world.halted = true
  · rw [lin_run_halted hh] at h; exact (Option.some.inj h).symm
  cases e with
  | zero => exact (Option.some.inj h).symm
  | succ e =>
    rw [Sem.run_succ] at h
    change (Lin.step costModel Q oracle z).bind _ = _ at h
    rw [lin_step_ret (Bool.eq_false_iff.2 hh) hst hf hi] at h
    cases h

/-- A state that has not ended steps with activations added under its own as it steps without
them. Only `ret` with nothing suspended steps differently, and it ends the state. -/
theorem step_lift_of_not_final {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle}
    {x : State} (st : List Act) (c : Nat) (hx : ¬ OFinal Q x) :
    Lin.step costModel Q oracle (lift st c x) = (Lin.step costModel Q oracle x).map (lift st c) := by
  cases hs : Lin.step costModel Q oracle x with
  | some x' => exact step_lift st c hs
  | none =>
    have hw : x.world.halted = false := Bool.eq_false_iff.2 fun h => hx (.inl h)
    rw [Option.map_none]
    cases hz : Lin.step costModel Q oracle (lift st c x) with
    | none => rfl
    | some z =>
      -- the lifted state steps, so the state itself steps unless it is at `ret` with an empty stack
      exfalso
      obtain ⟨fn, i, hf, hi, hm, -⟩ := step_inv (s := lift st c x) hw hz
      have he := Lin.step_fetch (costModel := costModel) (oracle := oracle) hw hf hi hm
      rw [hs] at he
      cases i <;> simp [Lin.exec] at he
      cases hst : x.stack with
      | nil => exact hx (.inr ⟨fn, hst, hf, hi⟩)
      | cons a st' => simp [hst] at he

/-- The run from a state with the activations `st` added under its own is the run without them
until it ends. When the run with them reaches a state with nothing suspended, or a halted one, the
run without them has reached a state that ends: a halted one or `ret` with nothing suspended. -/
theorem run_lift_ends {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle} (st : List Act)
    (c : Nat) (hst : st ≠ []) :
    ∀ (n : Nat) (x z : State), (Lin.sem costModel Q).run oracle (lift st c x) n = some z →
      (z.stack = [] ∨ z.world.halted = true) →
      ∃ k y, (Lin.sem costModel Q).run oracle x k = some y ∧ OFinal Q y
  | 0, x, z, h, hz => by
    cases h
    refine ⟨0, x, rfl, .inl ?_⟩
    rcases hz with hz | hz
    · exact absurd (List.append_eq_nil_iff.1 hz).2 hst
    · exact hz
  | n + 1, x, z, h, hz => by
    by_cases hx : OFinal Q x
    · exact ⟨0, x, rfl, hx⟩
    rw [Sem.run_succ] at h
    change (Lin.step costModel Q oracle (lift st c x)).bind _ = _ at h
    rw [step_lift_of_not_final st c hx] at h
    cases hs : Lin.step costModel Q oracle x with
    | none => rw [hs] at h; cases h
    | some x' =>
      rw [hs, Option.map_some, Option.bind_some] at h
      obtain ⟨k, y, hk, hy⟩ := run_lift_ends st c hst n x' z h hz
      refine ⟨k + 1, y, ?_, hy⟩
      rw [Sem.run_succ]
      change (Lin.step costModel Q oracle x).bind _ = _
      rw [hs, Option.bind_some]
      exact hk

/-- A call that a closed run makes ends when the run later reaches a state with nothing suspended,
or a halted one. After the call's step the run is the callee's run with the caller's activations
under it, which reach the empty stack only through the callee's `ret`. -/
theorem LinEnds.of_call {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle} {s₀ u z : State}
    {m N : Nat} {fn : Lin.Fn} {G : Nat} {args : List Operand} {d : Nat}
    (hu : (Lin.sem costModel Q).run oracle s₀ m = some u) (hw : u.world.halted = false)
    (hf : Q.funs[u.fn]? = some fn) (hc : fn.code[u.pc]? = some (.call G args d))
    (hz : (Lin.sem costModel Q).run oracle s₀ N = some z) (hmN : m < N)
    (hb : z.stack = [] ∨ z.world.halted = true) :
    LinEnds costModel Q oracle G (Frame.ofList (args.map (Operand.eval u.frame)))
      (u.blocks.enterHeap u.mem ((Q.funs[G]?.map (·.data)).getD 0)) u.world (u.blocks.push ((Q.funs[G]?.map (·.data)).getD 0)) := by
  let act : Act := ⟨u.fn, u.pc + 1, u.frame, d⟩
  have h1 : Lin.step costModel Q oracle u =
      some (lift (act :: u.stack) u.clock
        (linEntry G (Frame.ofList (args.map (Operand.eval u.frame)))
          (u.blocks.enterHeap u.mem ((Q.funs[G]?.map (·.data)).getD 0)) u.world (u.blocks.push ((Q.funs[G]?.map (·.data)).getD 0)))) := by
    rw [Lin.step_fetch hw hf hc rfl]
    simp [Lin.exec, lift, linEntry, act]
  have hrest : (Lin.sem costModel Q).run oracle (lift (act :: u.stack) u.clock
      (linEntry G (Frame.ofList (args.map (Operand.eval u.frame)))
        (u.blocks.enterHeap u.mem ((Q.funs[G]?.map (·.data)).getD 0)) u.world (u.blocks.push ((Q.funs[G]?.map (·.data)).getD 0)))) (N - m - 1) =
      some z := by
    rw [show N = m + (1 + (N - m - 1)) by omega, Sem.run_add_of hu, Sem.run_add,
      Sem.run_one h1, Option.bind_some] at hz
    exact hz
  exact run_lift_ends _ _ (List.cons_ne_nil _ _) _ _ _ hrest hb

/-- Every call that a closed run makes ends when the run reaches states with nothing suspended, or
halted ones, arbitrarily late. -/
theorem CallsEnd.of_boundaries {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle}
    {s₀ : State}
    (hb : ∀ N, ∃ m z, N ≤ m ∧ (Lin.sem costModel Q).run oracle s₀ m = some z ∧
      (z.stack = [] ∨ z.world.halted = true)) :
    CallsEnd costModel Q oracle s₀ := by
  intro m u fn G args d hu hw hf hc
  obtain ⟨N, z, hN, hz, hzb⟩ := hb (m + 1)
  exact LinEnds.of_call hu hw hf hc hz (by omega) hzb

/-- Every call that a closed call that ends makes ends. The run reaches its end after every call
it makes, because from a halted state it stays halted and from `ret` with nothing suspended it
takes no step. -/
theorem LinEnds.callsEnd {costModel : CostModel} {Q : Lin.Prog} {oracle : Oracle} {g : Nat}
    {f : Frame} {h : Heap} {w : World} {b : Blocks} (hE : LinEnds costModel Q oracle g f h w b) :
    CallsEnd costModel Q oracle (linEntry g f h w b) := by
  obtain ⟨N, z, hz, hfin⟩ := hE
  intro m u fn G args d hu hw hf hc
  have hzb : z.stack = [] ∨ z.world.halted = true := by
    rcases hfin with h | ⟨-, h, -⟩
    · exact .inr h
    · exact .inl h
  refine LinEnds.of_call hu hw hf hc hz ?_ hzb
  -- the call comes before the end: after the end the run is halted or stuck
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Sem.run_add_of hz] at hu
  obtain rfl := lin_run_from_final hfin hu
  rcases hfin with hh | ⟨fnz, -, hfz, hiz⟩
  · rw [hh] at hw; cases hw
  · rw [hfz] at hf; cases hf
    rw [hiz] at hc; cases hc

/-- An open call whose run reaches a state that ends returns, with that state's memory, world and
clock and, when it has not halted, the words its `ret` returns. -/
theorem oreturns_of_final {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {b : Blocks} {n : Nat} {s : State}
    (hn : (osem costModel P I).run oracle (linEntry g f h w b) n = some s) (hs : OFinal P s) :
    ∃ o, OReturns costModel P I oracle g f h w b o s.clock := by
  rcases hs with hh | ⟨fn, hst, hf, hi⟩
  · exact ⟨⟨[], s.mem, s.world⟩, n, s, hn, rfl, rfl, rfl, .inl hh⟩
  · exact ⟨⟨fn.ret.map (·.eval s.frame), s.mem, s.world⟩, n, s, hn, rfl, rfl, rfl,
      .inr ⟨fn, hst, hf, hi, rfl⟩⟩

/-! ## Argument frames -/

/-- Some frame holds up to six argument words in their pinned locations, because the six argument
locations are distinct. -/
theorem argsAt_exists (k : Nat) (ws : List UInt64) (hl : ws.length ≤ 6) : ∃ f, ArgsAt k ws f := by
  have hinj : ∀ i, i < 6 → ∀ j, j < 6 → Compile.x64Args.getD i 0 = Compile.x64Args.getD j 0 →
      i = j := by decide
  refine ⟨fun x => ws.getD (((List.range ws.length).find?
    fun i => k + Compile.x64Args.getD i 0 == x).getD 0) 0, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, (List.range ws.length).find?
      (fun i => k + Compile.x64Args.getD i 0 == k + Compile.x64Args.getD j 0) = some i :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_range.2 hj, by simp⟩)
  have hil : i < ws.length := List.mem_range.1 (List.mem_of_find?_eq_some hi)
  have hij : i = j := hinj i (by omega) j (by omega) (by simpa using List.find?_some hi)
  subst hij
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  simp only [hi, Option.getD_some, List.getElem?_eq_getElem hj]

end Millipede.Comp.X64
