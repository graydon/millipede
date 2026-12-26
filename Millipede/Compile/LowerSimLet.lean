module

public import Millipede.Compile.LowerSimLoop
import Millipede.Meta.ProofTactics

/-!
# The simulation of a `let`

`letIn_sim` proves that a `let` simulates when its bound term and its body do. Its value holds
no reference to its variable, which `Before.sound` gives at the `let`'s own visit, from the borrow
variable for the body, and `LetBound.body` drops it from the body's finish. -/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {run : Run width} {scope : Scope} {nv : Var} {dest : Dest}
  {fst₀ fst fstB : Flat.State width.bits}

/-! ## The lowered `let` -/

/-- How the type checker sees a `let`: the bound term's type, which is the variable's whenever it
is some type, and the body's type in the context with the variable, which is the `let`'s. -/
public theorem typed_let {ctx : Check.Ctx} {ty : Ty} {bound body : Exp} {t : Option Ty}
    (h : Check.typeOf ctx (.letIn ty bound body) = .ok t) :
    ∃ tyBound,
      Check.typeOf ctx bound = .ok tyBound ∧
        (tyBound = none → t = none) ∧
        ∀ tb, tyBound = some tb → tb = ty ∧ Check.typeOf (ctx.push ty .local) body = .ok t := by
  simp only [Check.typeOf] at h
  (split at h <;> (try split at h)) <;>
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at h
  cases ht : Check.typeOf ctx bound <;> rw [ht] at h
  · simp only [reduceCtorEq] at h
  · exact
      ⟨_, rfl, fun hb => by
        subst hb; simpa [pure, Except.pure] using h.symm, fun tb hb => by
        subst hb; dsimp only at h; split at h
        · exact ⟨beq_iff_eq.1 ‹_›, h⟩
        · cases h⟩

/-! ## The new variable's home -/

/-- The homes `homeFor` and `homeDest` give a variable of type `ty`: nowhere for `Unit`, a new
slot for a word, two new slots for a slice, or new bytes of the data block whose address the
code puts in a new slot. This is proof-only evidence. -/
public inductive HomeShape (width : Width) (ty : Ty) (alloc : Alloc) :
    Home → Flat.Stmt → Dest → Alloc → Prop where
  /-- a variable of `Unit` lives nowhere -/
  | none : ty = .unit → HomeShape width ty alloc .none .skip .none alloc
  /-- a word lives in a new slot -/
  |
  slot :
    Ty.isWord width ty = true →
      Ty.isWide width ty = false →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.slot alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 1 }
  /-- a wide scalar lives in two new slots -/
  |
  wide :
    Ty.isWide width ty = true →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.pair alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 2 }
  /-- a slice lives in two new slots -/
  |
  pair (exclusive : Bool) (elem : Ty) :
    ty = .slice exclusive elem →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.pair alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 2 }
  /-- anything else but a slice lives in new bytes of the data block -/
  |
  frame (off : Nat) (a : Alloc) :
    (∀ e x, ty ≠ .slice e x) →
      ty ≠ .unit →
      allocData width ty alloc = .ok (off, a) →
      HomeShape width ty alloc (.frame off) (.frameAddr a.nextSlot off) (.mem a.nextSlot 0)
        { a with nextSlot := a.nextSlot + 1 }

/-- `homeFor` and `homeDest` give one of the homes `HomeShape` lists. -/
public theorem homeShape {width : Width} {ty : Ty} {borrowed : Bool} {alloc a₁ a₂ : Alloc} {home : Home}
    {hc : Flat.Stmt} {hd : Dest} (homeOk : homeFor width ty borrowed alloc = .ok (home, a₁))
    (destOk : Lower.homeDest width ty home a₁ = .ok ((hc, hd), a₂)) :
    HomeShape width ty alloc home hc hd a₂ := by
  cases ty with
  | scalar s =>
    simp only [homeFor] at homeOk
    by_cases hb : borrowed = true
    · simp only [hb, ↓reduceIte, M.bind_ok, M.pure_ok] at homeOk
      obtain ⟨_, _, data, rfl, rfl⟩ := homeOk
      simp only [Lower.homeDest, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at destOk
      obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := destOk
      exact .frame _ _ (by simp) (by simp) data
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at homeOk
      by_cases hw : width.bytes < s.bytes width
      · simp only [hw, ↓reduceIte, M.bind_ok, M.pure_ok, freshSlot_ok] at homeOk
        obtain ⟨n, a', ⟨hn, ha'⟩, _, b', ⟨_, hb'⟩, hhome, hb⟩ := homeOk
        subst hhome hb hb' ha'
        have hwide : Ty.isWide width (.scalar s) = true := by simpa [Ty.isWide] using hw
        simp only [Lower.homeDest, hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at destOk
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := destOk
        simpa [hn] using HomeShape.wide hwide
      · simp only [hw, ↓reduceIte, M.bind_ok, M.pure_ok, freshSlot_ok] at homeOk
        obtain ⟨n, a', ⟨hn, ha'⟩, hhome, ha⟩ := homeOk
        subst hhome ha ha'
        have hnot : Ty.isWide width (.scalar s) = false := by simpa [Ty.isWide] using hw
        simp only [Lower.homeDest, hnot, Bool.false_eq_true, ↓reduceIte, M.pure_ok,
          Prod.mk.injEq] at destOk
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := destOk
        simpa [hn] using HomeShape.slot (by simpa [Ty.isWord] using hw) hnot
  | _ =>
    simp only [homeFor] at homeOk <;> (try split at homeOk) <;>
      simp only [M.bind_ok, M.pure_ok, freshSlot_ok] at homeOk
    all_goals
      first
      | obtain ⟨rfl, rfl⟩ := homeOk
      | obtain ⟨_, _, (⟨rfl, rfl⟩ : _ ∧ _), rfl, rfl⟩ := homeOk
      | obtain ⟨_, _, (⟨rfl, rfl⟩ : _ ∧ _), _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := homeOk
      | obtain ⟨_, _, data, rfl, rfl⟩ := homeOk
    all_goals
      simp only [Lower.homeDest, Ty.isWide, Bool.false_eq_true, ↓reduceIte, M.bind_ok, M.pure_ok,
        freshSlot_ok, Prod.mk.injEq] at destOk
    all_goals
      first
      | obtain ⟨⟨rfl, rfl⟩, rfl⟩ := destOk
      | obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := destOk
    all_goals
      first
      | exact .none rfl
      | exact .slot (by simp [Ty.isWord]) (by simp [Ty.isWide])
      | exact .pair _ _ rfl
      | exact .frame _ _ (by simp) (by simp) ‹_›

/-- What a new variable's home gives, once the code that computes its destination's address has
run to `fst`: the destination is fresh storage for a value of the variable's type, a value held
there is held by the variable's cell as long as the address slot is kept, the home is a
`FreshHome` from `alloc` to any later allocation state that fits, and the destination's storage
lies above `alloc`. This is proof-only evidence. -/
public structure LetHome {width : Width} (run : Run width) (scope : Scope) (alloc a₂ : Alloc) (nv : Var)
    (hd : Dest) (fst : Flat.State width.bits) : Prop where
  /-- the destination is fresh storage for the variable's value -/
  dest : DestOk run scope a₂ fst nv.ty hd
  /-- a value held at the destination is held by the variable's cell -/
  holds :
    ∀ (homeOf : Path → Option PathHome) (fstB : Flat.State width.bits) (v : Val),
      (∀ n ∈ destReads hd, fstB.frame.slots n = fst.frame.slots n) →
        (nv.ty = .unit → v = .unit) →
        (∀ cell, destCell fstB nv.ty hd = some cell → Holds width homeOf fstB cell v) →
        Holds width homeOf fstB (varCell width run.dataAddr nv) v
  /-- the home is new storage -/
  fresh : ∀ a₃, Alloc.Grows a₂ a₃ → a₃.dataMax ≤ run.dataBytes → FreshHome run alloc a₃ nv
  /-- the destination's slots are new -/
  slotsAbove : ∀ n ∈ destSlots hd, alloc.nextSlot ≤ n
  /-- the destination's bytes are new -/
  bytesAbove :
    ∀ cell,
      destCell fst nv.ty hd = some cell →
        ∀ s, cell.span width = some s → 0 < s.len → run.dataAddr + alloc.dataTop ≤ s.addr

/-- A home in slots or nowhere: its code does nothing, and a home in the data block: its code puts
the address of the home's bytes in a new slot. Either way the home is a `LetHome`. -/
public theorem letHome {alloc : Alloc} {st : State} (inv : Inv run scope alloc st fst) {hc : Flat.Stmt}
    {hd : Dest} {a₂ : Alloc} (shape : HomeShape scope.width nv.ty alloc nv.home hc hd a₂)
    (fits : a₂.dataMax ≤ run.dataBytes) :
    ∃ fst',
      Reaches run.flat hc fst fst' ∧
        OnlyFresh alloc fst fst' ∧ LetHome run scope alloc a₂ nv hd fst' := by
  have newSlot :
    ∀ n,
      alloc.nextSlot ≤ n → (∀ cell ∈ cellsOf run scope, n ∉ cell.slots) ∧ n ∉ hiddenSlots scope :=
    fun n le =>
    ⟨fun cell hc hn => by
      have := (inv.allocated.slots n (List.mem_flatMap.2 ⟨cell, hc, hn⟩)).1; omega, fun hn => by
      have := inv.allocated.hidden n hn; omega⟩
  generalize homeEq : nv.home = home at shape
  rw [inv.scopeWidth] at shape
  cases shape with
  | none unit =>
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        { dest := ⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩
          holds := fun _ _ _ _ isUnit _ => by
            simp only [varCell, homeEq, Holds]; exact ⟨unit, isUnit unit⟩
          fresh := fun _ grows fitsAll =>
            ⟨grows, fitsAll, by simp [varCell, homeEq, Cell.slots], by simp [homeEq]⟩
          slotsAbove := by simp [destSlots], bytesAbove := by simp [destCell] }⟩
  | slot hword hnot =>
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        { dest :=
            ⟨fun n hn =>
              ⟨by
                simp [destSlots] at hn ⊢; omega,
                (newSlot n
                    (by
                      simp [destSlots] at hn; omega)).2⟩,
              by simpa only [destFits] using hword,
              ⟨fun n hn =>
                (newSlot n
                    (by
                      simp [destSlots] at hn; omega)).1,
                by simp [destCell, Cell.span]⟩,
              by simp⟩
          holds := fun _ _ _ _ _ h => by
            have :=
              h _
                (by
                  simp only [destCell]; rfl)
            cases hty : nv.ty <;> simp only [hty, Ty.isWord, Bool.false_eq_true] at hword
            all_goals
              simp only [hty] at hnot
              simp only [varCell, homeEq, hty, hnot, Bool.false_eq_true, ↓reduceIte, Holds] at this ⊢
              exact this
          fresh := fun a₃ grows fitsAll => by
            have hslots : alloc.nextSlot + 1 ≤ a₃.nextSlot := grows.slots
            refine
              ⟨⟨by omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll,
                fun n hn => ?_, by simp [homeEq]⟩
            cases hty : nv.ty <;> simp only [hty, Ty.isWord, Bool.false_eq_true] at hword
            all_goals
              simp only [hty] at hnot
              simp only [varCell, homeEq, hty, hnot, Bool.false_eq_true, ↓reduceIte, Cell.slots,
                List.mem_cons, List.not_mem_nil, or_false] at hn
              omega
          slotsAbove := by simp [destSlots], bytesAbove := by simp [destCell, Cell.span] }⟩
  | wide hwide =>
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        { dest :=
            ⟨fun n hn =>
              ⟨by simp [destSlots] at hn ⊢; omega,
                (newSlot n (by simp [destSlots] at hn; omega)).2⟩,
              by
                cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
                simpa [destFits, hty, Ty.isWide] using hwide,
              ⟨fun n hn => (newSlot n (by simp [destSlots] at hn; omega)).1,
                by simp [destCell, Cell.span]⟩,
              by simp⟩
          holds := fun _ _ _ _ _ h => by
            have h' := h _ (by simp only [destCell]; rfl)
            cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
            simpa [varCell, homeEq, hty, Ty.isWide, hwide, Holds] using h'
          fresh := fun a₃ grows fitsAll => by
            have hslots : alloc.nextSlot + 2 ≤ a₃.nextSlot := grows.slots
            refine
              ⟨⟨by omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll,
                fun n hn => ?_, by simp [homeEq]⟩
            cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
            simp only [varCell, homeEq, hty, Ty.isWide, hwide, ↓reduceIte, Cell.slots,
              List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
            omega
          slotsAbove := by simp [destSlots], bytesAbove := by simp [destCell, Cell.span] }⟩
  | pair _ _ heq =>
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        { dest :=
            ⟨fun n hn =>
              ⟨by
                simp [destSlots] at hn ⊢; omega,
                (newSlot n
                    (by
                      simp [destSlots] at hn; omega)).2⟩,
              heq ▸ rfl,
              ⟨fun n hn =>
                (newSlot n
                    (by
                      simp [destSlots] at hn; omega)).1,
                by simp [destCell, Cell.span]⟩,
              by simp⟩
          holds := fun _ _ _ _ _ h => by
            have h' :=
              h _
                (by
                  simp only [destCell]; rfl);
            simp only [varCell, homeEq, heq, Ty.isWide, Bool.false_eq_true, ↓reduceIte, Holds] at h' ⊢
            exact h'
          fresh := fun a₃ grows fitsAll => by
            have hslots : alloc.nextSlot + 2 ≤ a₃.nextSlot := grows.slots
            exact
              ⟨⟨by omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll,
                fun n hn => by
                simp [varCell, homeEq, heq, Cell.slots] at hn; omega, by simp [homeEq]⟩
          slotsAbove := by simp [destSlots], bytesAbove := by simp [destCell, Cell.span] }⟩
  | frame off a notSlice notUnit alloc' =>
    obtain ⟨offLe, top, tSlot⟩ := allocData_ok alloc'
    have growsA := grows_allocData _ _ _ _ _ alloc'
    have dataTop : a.dataTop ≤ a.dataMax := growsA.fit inv.allocated.top
    have dataMax : a.dataMax ≤ run.dataBytes := fits; have blockEnd := inv.runOk.blockEnd;
    have dataAddr := inv.dataAddr
    have below : run.dataAddr + off + nv.ty.size width ≤ 2 ^ width.bits := by omega
    have vc : varCell width run.dataAddr nv = ⟨nv.ty, .mem (run.dataAddr + off), nv.writable⟩ := by
      simp [varCell, homeEq]
    let fst' : Flat.State width.bits :=
      { fst with
        frame := fst.frame.set a.nextSlot (BitVec.ofNat width.bits (fst.frame.dataAddr + off)) }
    have eff :
      ∀ fstB : Flat.State width.bits,
        fstB.frame.slots a.nextSlot = fst'.frame.slots a.nextSlot →
          0 < nv.ty.size width →
          effectiveAddr (fstB.frame.slots a.nextSlot) 0 = run.dataAddr + off :=
      fun fstB same pos =>
      same ▸
        effectiveAddr_ofNat (base := run.dataAddr + off) (by omega)
          (by
            simp [fst', dataAddr,
              Nat.mod_eq_of_lt (show run.dataAddr + off < 2 ^ width.bits by omega)])
    have home :
      ∀ a₃,
        Alloc.Grows { a with nextSlot := a.nextSlot + 1 } a₃ →
          a₃.dataMax ≤ run.dataBytes → FreshHome run alloc a₃ nv :=
      fun a₃ grows fitsAll => by
      have := grows.slots; have := grows.top; simp only at this
      exact
        ⟨growsA.trans
            ⟨by
              simp only at *; omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩,
          fitsAll, by simp [vc, Cell.slots], fun off' h => by
          simp only [homeEq, Home.frame.injEq] at h; omega⟩
    have span :=
      (home _ (Alloc.Grows.refl _) fits).span inv (s :=
        ⟨run.dataAddr + off, nv.ty.size width, nv.writable⟩)
        (by
          rw [vc]; rfl)
    have tFresh := newSlot a.nextSlot (by omega)
    exact
      ⟨fst', Reaches.frameAddr fst a.nextSlot off, OnlyFresh.set (by omega) _,
        { dest :=
            ⟨by simpa [destSlots] using tFresh.2, by
              cases hty : nv.ty <;> simp only [destFits] <;>
                first
                | rfl
                | exact absurd hty notUnit
                | exact absurd hty (notSlice _ _),
              ⟨by simpa [destSlots] using tFresh.1, fun cell hc s hs pos => by
                cases hc; cases hs; rw [eff fst' rfl pos];
                exact
                  ⟨by simp, by
                    simp; omega, span.1⟩⟩,
              fun a' o hd pos => by
              cases hd;
              simp [fst', dataAddr,
                Nat.mod_eq_of_lt (show run.dataAddr + off < 2 ^ width.bits by omega)];
              omega⟩
          holds := fun homeOf fstB v same _ h => by
            rw [vc]; obtain ⟨bytes, enc, read⟩ := h _ rfl; refine ⟨bytes, enc, ?_⟩
            have len := Ty.encodeIn_length width homeOf nv.ty v bytes enc
            by_cases pos : 0 < nv.ty.size width
            · rwa [eff fstB (same a.nextSlot (by simp [destReads])) pos] at read
            · rw [show bytes.length = 0 by omega] at read ⊢; simpa [Memory.readBytes] using read
          fresh := home,
          slotsAbove := by
            simp [destSlots]; omega
          bytesAbove := fun cell hc s hs pos => by
            cases hc; cases hs; rw [eff fst' rfl pos]; simp only; omega }⟩

/-! ## Moving between the scopes of a `let` -/

/-- What a term that writes a fresh destination above `a` leaves alone, from a later allocation
state, it leaves alone as a term that writes no destination, from `a`. -/
public theorem Keeps.fromFresh {a b : Alloc} {ty : Option Ty} (h : Keeps run scope b ty dest fst₀ fst)
    (grows : Alloc.Grows a b) (slots : ∀ n ∈ destSlots dest, a.nextSlot ≤ n)
    (bytes :
      ∀ t cell,
        ty = some t →
          destCell fst₀ t dest = some cell →
          ∀ s, cell.span width = some s → 0 < s.len → run.dataAddr + a.dataTop ≤ s.addr) :
    Keeps run scope a none .none fst₀ fst
    where
  slots n below cells _ :=
    h.slots n (Nat.lt_of_lt_of_le below grows.slots) cells fun hn => by
      have :=
        slots n
          (by
            cases dest <;>
              simp only [destWrites, destSlots, List.mem_cons, List.not_mem_nil] at hn ⊢ <;>
              exact hn);
      omega
  bytes addr lo hi cells _ :=
    h.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left grows.top _)) cells
      fun t' cell ht hc s hs => by
      simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt]
      by_cases pos : 0 < s.len
      · have := bytes t' cell ht hc s hs pos; omega
      · omega

public theorem Keeps.push {a : Alloc} {ty : Option Ty} (h : Keeps run scope a ty dest fst₀ fst) :
    Keeps run (scope.push nv) a ty dest fst₀ fst
    where
  slots n below cells :=
    h.slots n below fun c hc => cells c (cellsOf_push .. ▸ List.mem_cons_of_mem _ hc)
  bytes addr lo hi cells :=
    h.bytes addr lo hi fun c hc => cells c (cellsOf_push .. ▸ List.mem_cons_of_mem _ hc)

public theorem DestOk.push {a b : Alloc} {ty : Ty} (h : DestOk run scope a fst ty dest)
    (home : FreshHome run a b nv) : DestOk run (scope.push nv) a fst ty dest
    where
  below := h.below; fits := h.fits; noWrap := h.noWrap
  fresh := by
    obtain ⟨freeSlots, freeBytes⟩ := h.fresh;
    simp only [cellsOf_push, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun n hn => ⟨fun inCell => ?_, freeSlots n hn⟩, fun cell hc s hs pos => ?_⟩
    · have := (home.slots n inCell).1; have := (h.below n hn).1; omega
    obtain ⟨lo, hi, apart⟩ := freeBytes cell hc s hs pos
    refine ⟨lo, hi, fun t ht => ?_, apart⟩
    obtain ⟨off, hh, rfl⟩ := varCell_span ht; have := (home.bytes off hh).1
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

/-! ## Leaving a `let` -/

/-- What the body of a `let`, or an arm of a `match`, starts from once the code before it, from
the state `fst` to the body's `fstB`, has put the value `v` in its variable's new home: that code
kept what every term keeps, the cells lie in storage allocated before it, the variable's storage
is new, the states are related, and the variable's cell holds `v`. This is proof-only evidence. -/
public structure LetBound {width : Width} (run : Run width) (scope : Scope) (before inBody : Alloc)
    (nv : Var) (st : State) (v : Val) (fst fstB : Flat.State width.bits) : Prop where
  /-- the code kept what every term keeps -/
  keeps : Keeps run scope before none .none fst fstB
  /-- the cells lie in storage allocated before the `let` -/
  allocated : Allocated run scope before
  /-- the variable's storage is new -/
  fresh : FreshHome run before inBody nv
  /-- the states are related -/
  inv : Inv run scope before st fstB
  /-- the variable's cell holds the value -/
  holds : Holds width (homeIn run scope) fstB (varCell width run.dataAddr nv) v

/-- The body of a `let` or an arm of a `match`, run in the scope with its variable by `Inv.push`,
finishes as the term around it once the variable is dropped, when its value holds no reference to
the variable. `mk` gives the body's `Before` from its states and destination. -/
public theorem LetBound.body {before inBody after : Alloc} {st : State} {v : Val} {e : Exp}
    {code : Flat.Stmt} {chk chkB : Checked} {out : Core.Outcome}
    (b : LetBound run scope before inBody nv st v fst fstB) (sim : ExpSim width e)
    (sound : ∀ visit ∈ Borrow.NoAlias.visits run.core e (st.push v), VisitOk width run.core visit)
    (mk :
      Inv run (scope.push nv) inBody (st.push v) fstB →
        (∀ t, chkB.ty = some t → DestOk run (scope.push nv) inBody fstB t dest) →
        Before run ⟨scope.push nv, dest, inBody, after, code⟩ chkB e (st.push v) fstB)
    (destOk : ∀ t, chk.ty = some t → DestOk run scope before fst t dest)
    (same : ∀ t, chkB.ty = some t → chk.ty = some t)
    (escape :
      ∀ v',
        out.signal = .normal v' → Borrow.NoAlias.pointsBelow (cellsOf run scope).length v' = true)
    (eval : e.eval run.core (st.push v) = some out) :
    ∃ fuel,
      Finish run scope before chk.ty dest fst out.pop (Flat.exec run.flat fuel code fstB) := by
  have destBody := fun t ht => ((destOk t (same t ht)).push b.fresh).keep b.keeps.push b.fresh.grows
  have down := ((Bool.and_eq_true _ _).mp (sound _ (visits_self _ _ _)).1).1
  obtain ⟨fuel, fin⟩ :=
    sim run _ chkB _ fstB out (mk (b.inv.push b.fresh b.holds down) fun t ht => (destBody t ht).1)
      eval
  refine ⟨fuel, Finish.retype ?_ same⟩
  have keeps :
    ∀ {fstE : Flat.State width.bits},
      Keeps run (scope.push nv) inBody chkB.ty dest fstB fstE →
        Keeps run scope before chkB.ty dest fst fstE :=
    fun k => b.keeps.trans (k.pop b.fresh) (Alloc.Grows.refl _) fun t ht => (destBody t ht).2
  have popInv :
    ∀ {st : State} {fstE : Flat.State width.bits},
      Inv run (scope.push nv) inBody st fstE → Inv run scope before st.pop fstE :=
    fun inv => inv.pop.realloc b.allocated
  generalize Flat.exec run.flat fuel code fstB = o at fin
  match o, fin with
  | .normal fstE, ⟨k, rest⟩ =>
    refine ⟨keeps k, ?_⟩; revert rest; simp only [Outcome.pop]
    cases signal : out.signal with
    | normal v =>
      rintro ⟨tyOk, inv, holds⟩;
      exact
        ⟨tyOk, popInv inv, fun t cell ht hc =>
          (holds t cell ht hc).congrHome
            (fun path lt => by simp only [homeIn, cellsOf_push, pathHome_cons _ lt])
            (escape v signal)⟩
    | _ => exact id
  | .branch depth fstE, ⟨k, signal, inv⟩ => exact ⟨keeps k, signal, popInv inv⟩
  | .ret vals fstE, ⟨v, signal, returns, inv⟩ => exact ⟨v, signal, returns, popInv inv⟩

/-- A term whose code, after its tick, computes a new home's address and runs a part into the
home: the home is a `LetHome` in the state `fstH` after its code; when the part does not finish
normally, neither does the term; otherwise the code runs on to `fstB`, keeping what every term
keeps, and the home holds the part's value. The part's run is followed from the state charged
ahead with `run.work` units, which the term's step pays for, so that `fstB`'s cost leaves room
for the word loops of code after the part. `mk` gives the part's `Before` from its state. -/
public theorem Before.intoHome {low : Lowered} {chk : Checked} {st : State} {e part : Exp}
    {a aPart aEnd : Alloc} {hc partCode y : Flat.Stmt} {ys : List Flat.Stmt} {hd : Dest}
    {chkP : Checked} {outP : Core.Outcome} (before : Before run low chk e st fst)
    (g₀ : Alloc.Grows low.before a) (shape : HomeShape low.scope.width nv.ty a nv.home hc hd aPart)
    (fits : aPart.dataMax ≤ run.dataBytes)
    (code : low.code = seqs (.tick 1 :: hc :: partCode :: y :: ys))
    (tyIs : ∀ t, chkP.ty = some t → t = nv.ty)
    (mk :
      ∀ fstH,
        Inv run low.scope aPart st.tick fstH →
          (∀ t, chkP.ty = some t → DestOk run low.scope aPart fstH t hd) →
          Before run ⟨low.scope, hd, aPart, aEnd, partCode⟩ chkP part st.tick fstH)
    (sim : ExpSim width part) (eval : part.eval run.core st.tick = some outP) :
    ∃ fstH,
      LetHome run low.scope a aPart nv hd fstH ∧
        ((∀ v, outP.signal ≠ .normal v) →
          ∃ fuel,
            Finish run low.scope low.before chk.ty low.dest fst outP
              (Flat.exec run.flat fuel low.code fst)) ∧
        ∀ v,
          outP.signal = .normal v →
            ∃ fstB,
              (∀ {o}, Ends run.flat (seqs (y :: ys)) fstB o → Ends run.flat low.code fst o) ∧
                Keeps run low.scope low.before none .none fst fstB ∧
                Inv run low.scope aPart outP.state fstB ∧
                fstB.cost + run.work ≤ (run.work + 1) * outP.state.steps ∧
                chkP.ty = some nv.ty ∧
                (nv.ty = .unit → v = .unit) ∧
                (∀ n ∈ destReads hd, fstB.frame.slots n = fstH.frame.slots n) ∧
                ∀ cell,
                  destCell fstB nv.ty hd = some cell →
                    Holds width (homeIn run low.scope) fstB cell v := by
  have invT := (before.inv.tick).realloc (before.inv.allocated.grow g₀)
  obtain ⟨fstH, reachH, freshH, home⟩ := letHome invT shape fits
  have gH := (home.fresh aPart (Alloc.Grows.refl _) fits).grows
  have keeps :
    ∀ {fstB : Flat.State width.bits},
      Keeps run low.scope aPart chkP.ty hd fstH fstB →
        Keeps run low.scope low.before none .none fst fstB :=
    fun k =>
    (Keeps.tick.then (freshH.mono g₀.slots).keeps).then
      (k.fromFresh (g₀.trans gH) (fun n h => Nat.le_trans g₀.slots (home.slotsAbove n h))
        fun t cell ht hc s hs pos => by
        obtain rfl := tyIs t ht; have := home.bytesAbove cell hc s hs pos; have := g₀.top; omega)
  have invV : Inv run low.scope aPart st.tick { fstH with cost := fstH.cost + run.work } :=
    ((freshH.inv invT).realloc (before.inv.allocated.grow (g₀.trans gH))).withCost
      (by simpa [freshH.cost, State.tick] using charge_le before.inv.cost (Nat.le_refl run.work))
  obtain ⟨fuel, ahead⟩ :=
    sim run _ chkP st.tick _ outP
      (mk _ invV fun t ht => by
        obtain rfl := tyIs t ht;
        exact ⟨home.dest.below, home.dest.fits, home.dest.fresh, home.dest.noWrap⟩)
      eval
  rw [exec_addCost] at ahead
  generalize exec : Flat.exec run.flat fuel partCode fstH = o at ahead
  have fin : Finish run low.scope aPart chkP.ty hd fstH outP o := ahead.uncharge.restart rfl rfl
  have pre :
    ∀ {o}, Ends run.flat (seqs (partCode :: y :: ys)) fstH o → Ends run.flat low.code fst o :=
    fun h => code ▸ Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons reachH h)
  refine ⟨fstH, home, fun stops => ?_, fun v sig => ?_⟩
  · have notNormal : ∀ mid, o ≠ .normal mid := fun mid h => by
      subst h; obtain ⟨-, r⟩ := fin; split at r
      · exact absurd ‹_› (stops _)
      · exact r.elim
    obtain ⟨-, fuel', exec'⟩ :=
      pre (Ends.seqs_stop (ys := y :: ys) ⟨fin.fueled, fuel, exec⟩ notNormal)
    refine ⟨fuel', exec' ▸ ?_⟩
    match o, fin with
    | .branch _ _, ⟨k, signal, inv⟩ =>
      exact ⟨(keeps k).weaken, signal, inv.realloc before.inv.allocated⟩
    | .ret _ _, ⟨v', signal, returns, inv⟩ =>
      exact ⟨v', signal, returns, inv.realloc before.inv.allocated⟩
    | .normal mid, _ => exact False.elim (notNormal mid rfl)
  · match o, fin, ahead with
    | .normal fstB, ⟨k, r⟩,
      ⟨_, rAhead⟩ =>
      obtain ⟨⟨t, ht, unit⟩, inv, holds⟩ := by simpa only [sig] using r
      obtain ⟨-, invAhead, -⟩ := by simpa only [sig] using rAhead
      obtain rfl := tyIs t ht
      exact
        ⟨fstB, fun h => pre (Ends.seqs_cons ⟨fuel, exec⟩ h), keeps k, inv, invAhead.cost, ht, unit,
          k.reads home.dest, (holds _ · ht)⟩
    | .branch _ _, ⟨_, signal, _⟩, _ => simp [sig] at signal
    | .ret _ _, ⟨_, signal, _⟩, _ => simp [sig] at signal

/-! ## The `let` -/

/-- A `let` simulates when its bound term and its body do; its value holds no reference to its
variable by `Visit.valueBelow` at its visit. The bound term runs into the variable's home, a fresh
destination by `letHome`; when it does not finish normally, neither does the `let`. Otherwise the
home holds the bound value, `Inv.push` binds the variable, the body runs in the scope with it, and
`LetBound.body` drops the variable from the body's finish. -/
public theorem letIn_sim (width : Width) {ty : Ty} {bound body : Exp} (simBound : ExpSim width bound)
    (simBody : ExpSim width body) : ExpSim width (.letIn ty bound body) := by
  intro run low chk st fst out before eval
  obtain ⟨_, inner, after⟩ := withinScope_ok (by simpa only [lowerExp_letIn] using before.lowered)
  obtain
    ⟨vhome, aHome, homeOk, ⟨_, _⟩, aBound, destOk, boundCode, aBody, boundOk, bodyCode, aAfter,
      bodyOk, pureOk⟩ :=
    by simpa only [M.bind_ok] using inner
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
  let nv : Var := ⟨ty, vhome, true⟩
  obtain ⟨tyBound, typedBound, _, someBound⟩ := typed_let before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨targets, borrowBound, _, borrowBody, -⟩ := by
    simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  have growsBound := lowerExp_grows _ _ _ _ _ _ boundOk;
  have growsBody := lowerExp_grows _ _ _ _ _ _ bodyOk
  have fitsAll : aAfter.dataMax ≤ run.dataBytes := by simpa [after] using before.fits
  have workAll : aAfter.work ≤ run.work := by simpa [after] using before.workFits
  have soundLet :
    ∀
      visit ∈
        (⟨.letIn ty bound body, st⟩ ::
          (Borrow.NoAlias.visits run.core bound st.tick ++
            match bound.eval run.core st.tick with
            | some ⟨.normal v, st'⟩ => Borrow.NoAlias.visits run.core body (st'.push v)
            | _ => [])),
      VisitOk width run.core visit :=
    fun visit mem =>
    before.sound visit
      (by
        rw [Borrow.NoAlias.visits.eq_def]; exact mem)
  simp only [Exp.eval] at eval
  cases evalBound : bound.eval run.core st.tick with
  | none => simp [evalBound] at eval
  | some
    outB =>
    obtain ⟨fstH, home, stops, normal⟩ :=
      before.intoHome (nv := nv) (Alloc.Grows.refl _) (homeShape homeOk destOk)
        (Nat.le_trans (growsBound.trans growsBody).size fitsAll) codeEq.symm (chkP :=
        ⟨chk.ctx, tyBound, chk.loans,
          chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body⟩)
        (fun t ht => (someBound t ht).1)
        (fun fstH inv dest =>
          { lowered := boundOk, fits := Nat.le_trans growsBody.size fitsAll, typed := typedBound,
            workFits := Nat.le_trans growsBody.work workAll
            borrowed := ⟨targets, borrowBound⟩, agrees := before.agrees,
            callees := before.callees.mono (by sites_within), inv, dest
            sound := fun v m => soundLet v (List.mem_cons_of_mem _ (List.mem_append_left _ m)) })
        simBound evalBound
    rw [evalBound] at eval soundLet
    obtain ⟨signal, stB⟩ := outB
    cases signal with
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval; exact eval ▸ stops (by simp)
    | normal
      v =>
      obtain ⟨fstB, cont, keepsB, invB, -, tyB, unitImp, kept, holdsB⟩ := normal v rfl
      have typedBody := (someBound _ tyB).2
      simp only at eval;
      cases evalBody : body.eval run.core (stB.push v) with
      | none => simp [evalBody] at eval
      | some outBody =>
        simp only [evalBody, Option.map_some, Option.some.injEq] at eval; subst eval
        have noEscape :
          ∀ v',
            outBody.signal = .normal v' →
              Borrow.NoAlias.pointsBelow (cellsOf run low.scope).length v' = true :=
          fun v' sig => by
          rw [← before.inv.cells.1];
          exact
            (soundLet _ List.mem_cons_self).2 v' outBody.state.pop
              (by simp [Exp.eval, evalBound, evalBody, Outcome.pop, sig])
        obtain ⟨fuelBody, fin⟩ :=
          LetBound.body (after := aAfter) (code := bodyCode) (chkB :=
            ⟨chk.ctx.push ty .local, chk.ty,
              targets.map (⟨(chk.ctx.push ty .local).vars.length - 1, ·⟩) ++ chk.loans,
              chk.liveAfter⟩)
            ⟨keepsB, before.inv.allocated,
              home.fresh aBody growsBound (Nat.le_trans growsBody.size fitsAll),
              invB.realloc before.inv.allocated, home.holds _ fstB v kept unitImp holdsB⟩
            simBody (fun v m => soundLet v (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
            (fun inv dest =>
              { lowered := bodyOk, fits := fitsAll, workFits := workAll, typed := typedBody,
                borrowed := ⟨_, borrowBody⟩
                agrees := before.agrees.push ty vhome rfl,
                callees := before.callees.mono (by sites_within), inv, dest
                sound := fun v m =>
                  soundLet v (List.mem_cons_of_mem _ (List.mem_append_right _ m)) })
            before.dest (fun _ h => h) noEscape evalBody
        obtain ⟨-, fuel, exec⟩ := cont ⟨fin.fueled, fuelBody, rfl⟩;
        exact
          ⟨fuel, by
            rw [exec]; exact fin⟩

/-- A convention gives the parameters the classes of their types and the result its class. -/
public theorem ofSig_parts {width : Width} {sig : Sig} {conv : Convention}
    (h : Convention.ofSig width sig = .ok conv) :
    paramClasses width 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy width sig.result = .ok conv.result := by
  simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, h₁, _, h₂, rfl⟩ := h; exact ⟨h₁, h₂⟩

end Millipede.Lower.Sim
