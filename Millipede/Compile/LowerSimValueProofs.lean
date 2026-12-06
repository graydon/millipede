module

public import Millipede.Compile.LowerSimCopy
public import Millipede.Compile.LowerSimValue

/-!
# Proofs of the simulation of values

A term that computes a value runs some code that changes only temporaries, then code that stores
the value at the destination. `TermStart.prefixed` moves what the term starts from across the first
part, so `stored_finish` gives the store's finish, and `Finish.after` makes it the term's.

`atom_sim` proves that an atom simulates: `atomSrc_found` finds the atom, and `copy_stored` copies
it to the destination.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## A term that stores a value -/

/-- What a term of type `ty` that stores a value starts from, after its tick: the states are
related, the destination may receive the value, and the data block holds what the term allocates.
This is proof-only evidence. -/
structure TermStart {width : Width} (run : Run width) (scope : Scope) (alloc after : Alloc)
    (st : Core.State) (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) (target : Target) :
    Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst ty dest target
  /-- the data block holds what the term allocates -/
  fits : after.dataMax ≤ run.dataBytes

/-- A term with a type starts, after its tick, as `TermStart` says. -/
theorem Before.start {width : Width} {run : Run width} {low : Lowered} {chk : Checked} {e : Exp}
    {target : Target} {st : Core.State} {fst : Flat.State width.bits} {ty : Ty}
    (before : Before run low chk e target st fst) (typed : chk.ty = some ty) :
    TermStart run low.scope low.before low.after st.tick { fst with cost := fst.cost + 1 } ty
      low.dest target :=
  ⟨before.inv.tick 1, ((before.dest ty typed).keep (ty' := none) (fst' := { fst with cost := fst.cost + 1 })
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (Alloc.Grows.refl _)).1, before.fits⟩

/-- Code that changes only temporaries, lowered from `alloc` to `mid`, leaves a state from which
the rest of the term can store its value, and is a `Prefix` of the term's code. -/
theorem TermStart.prefixed {width : Width} {run : Run width} {scope : Scope}
    {alloc mid after : Alloc} {st : Core.State} {fst fst' : Flat.State width.bits} {ty : Ty}
    {dest : Dest} {target : Target} (start : TermStart run scope alloc after st fst ty dest target)
    (fresh : OnlyFresh alloc fst fst') (first : Alloc.Grows alloc mid)
    (rest : Alloc.Grows mid after) :
    StoreReady run scope mid st fst' ty dest target ∧
      Prefix run scope alloc mid (some ty) dest fst fst' := by
  have keep := start.dest.keep (fresh.keeps (ty := none)) first
  exact ⟨⟨(fresh.inv start.inv).realloc (start.inv.allocated.grow first), keep.1,
      Nat.le_trans rest.size start.fits⟩,
    ⟨fresh.keeps, first, start.inv.allocated, fun _ _ => keep.2⟩⟩

/-- A run that reaches a state from the state after a tick ends there from the state before it. -/
theorem finish_after_tick {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {target : Target} {fst fst' : Flat.State width.bits}
    {out : Core.Outcome} {rest : Flat.Stmt}
    (reach : Reaches run.flat rest { fst with cost := fst.cost + 1 } fst')
    (finish : Finish run scope alloc ty dest target { fst with cost := fst.cost + 1 } out
      (.normal fst')) :
    ∃ fuel, Finish run scope alloc ty dest target fst out
      (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  obtain ⟨fuel, ran⟩ := (Reaches.tick (ctx := run.flat) fst 1).seq reach
  exact ⟨fuel, by rw [ran]; exact finish.restart rfl rfl⟩

/-! ## Atoms -/

/-- How `lower` lowers an atom: the code that finds it, then a copy to the destination. -/
theorem lowered_atom {a : Atom} {low : Lowered}
    (h : lowerExp low.scope (.atom a) low.dest low.before = .ok (low.code, low.after)) :
    ∃ code src ty mid copyCode, atomSrc low.scope a low.before = .ok ((code, src, ty), mid) ∧
      copy low.scope.width ty src low.dest mid = .ok (copyCode, low.after) ∧
      low.code = .seq (.tick 1) (.seq code copyCode) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, copyCode, after, copyOk, eq, rfl⟩ := h
  exact ⟨code, src, ty, mid, copyCode, srcOk, copyOk, eq.symm⟩

/-- The checker gives an atom term the atom's type. -/
theorem typed_atom {ctx : Check.Ctx} {a : Atom} {ty : Option Ty}
    (h : Check.typeOf ctx (.atom a) = .ok ty) : ∃ t, ty = some t ∧ Check.atomTy ctx a = .ok t := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨t, typed, eq⟩ := h
  exact ⟨t, by simpa [pure, Except.pure] using eq.symm, typed⟩

/-- The type `atomSrc` gives an atom is the type the checker gives it. -/
theorem atomSrc_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) {a : Atom}
    {t : Ty} (typed : Check.atomTy ctx a = .ok t) {alloc mid : Alloc} {code : Flat.Stmt}
    {src : Src} {ty : Ty} (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid)) :
    ty = t := by
  cases a with
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    simp only [Check.atomTy, Except.ok.injEq] at typed
    rw [← lowered.1.2.2, typed]
  | lit s n =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    simp only [Check.atomTy] at typed
    split at typed
    · simp only [Except.ok.injEq] at typed; rw [← lowered.1.2.2, typed]
    · cases typed
  | var idx =>
    cases hc : ctx.vars[idx]? with
    | none => simp [Check.atomTy, Check.Ctx.var, hc, bind, Except.bind] at typed
    | some cvar =>
      simp only [Check.atomTy, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at typed
      have same := congrArg (·[idx]?) agrees.vars
      simp only [List.getElem?_map, hc, Option.map_some] at same
      cases hv : scope.vars[idx]? with
      | none => simp [hv] at same
      | some var =>
        simp only [hv, Option.map_some, Option.some.injEq] at same
        have vty : var.ty = t := by rw [← same, typed]
        simp only [atomSrc, varSrc, hv] at lowered
        cases home : var.home with
        | none =>
          simp only [home, M.pure_ok, Prod.mk.injEq] at lowered; rw [← lowered.1.2.2, vty]
        | slot m =>
          cases hty : var.ty <;>
            (simp only [home, hty, M.pure_ok, Prod.mk.injEq] at lowered
             rw [← lowered.1.2.2, ← hty, vty])
        | frame off =>
          simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at lowered
          obtain ⟨_, _, -, ⟨-, -, rfl⟩, -⟩ := lowered
          exact vty

/-- A value of `Unit` that a source holds is `()`. -/
theorem SrcAt.unit {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {v : Val} {src : Src} (h : SrcAt homeOf fst .unit v src) : v = .unit := by
  cases src with
  | none => exact h.2
  | word op =>
    obtain ⟨admits, -⟩ := h
    simpa [Ty.admits] using admits
  | pair n => simp [SrcAt, Holds] at h
  | mem a o =>
    obtain ⟨bytes, enc, -⟩ := h
    cases v <;> simp [Ty.encodeIn] at enc
    rfl

/-- An atom simulates: the code that finds it changes only temporaries, and the copy to the
destination stores its value there. -/
theorem atom_sim (width : Width) (a : Atom) : ExpSim width (.atom a) := by
  intro run low chk target st fst out before eval
  obtain ⟨code, src, ty, mid, copyCode, srcOk, copyOk, lowCode⟩ := lowered_atom before.lowered
  obtain ⟨t, chkTy, typed⟩ := typed_atom before.typed
  have same := atomSrc_ty before.agrees typed srcOk
  subst same
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have start := before.start chkTy
  -- the atom's code, then the copy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk value
  have growsSrc := grows_atomSrc _ _ _ _ _ srcOk
  have growsCopy := grows_copy _ _ _ _ _ _ _ copyOk
  obtain ⟨ready, pre⟩ := start.prefixed found.fresh growsSrc growsCopy
  rw [before.inv.scopeWidth] at copyOk
  obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (found.copyReady ready) copyOk
  have finish := (stored_finish ready stored fun unit => (unit ▸ found.holds).unit).after pre
  rw [lowCode, chkTy]
  exact finish_after_tick (found.reach.seq reach) finish

end Millipede.Lower.Sim
