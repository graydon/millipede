module

public import Millipede.Core.Safe

@[expose] public section

/-!
# Weakening atoms and places

`Atom.shift` and `Place.shift` move an atom or a place under one more binder, so that a term built
under a `let` or a `match` arm can name the variables bound outside it. Reading a shifted place in
the extended environment gives what the place gives in the original one (`Place.get_shift`), and
the same holds of its obligation (`Place.ok_shift`).
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs}

/-- Weakens an atom under one more binder. -/
def Atom.shift {varTypes : List Ty} {s t : Ty} : Atom varTypes t → Atom (s :: varTypes) t
  | .var m => .var (.there m)
  | .lit v => .lit v

@[simp] theorem Atom.denote_shift {varTypes : List Ty} {s t : Ty} (a : Atom varTypes t) (x : s.carrier)
    (env : Env varTypes) : a.shift.denote (.cons x env) = a.denote env := by
  cases a <;> rfl

/-- Weakens a place under one more binder. -/
def Place.shift {varTypes : List Ty} {s : Ty} : {t : Ty} → Place varTypes t → Place (s :: varTypes) t
  | _, .var m => .var (.there m)
  | _, .field p l => .field p.shift l
  | _, .index (dflt := _) p i => .index p.shift i.shift
  | _, .slot (dflt := _) p i => .slot p.shift i.shift
  | _, .range p lo len => .range p.shift lo.shift len.shift
  | _, .pair2 (dflt := _) p i j => .pair2 p.shift i.shift j.shift
  | _, .rangeS m lo len => .rangeS (.there m) lo.shift len.shift
  | _, .pair2S (dflt := _) m i j => .pair2S (.there m) i.shift j.shift

@[simp] theorem Place.get_shift {varTypes : List Ty} {s t : Ty} (p : Place varTypes t) (x : s.carrier)
    (env : Env varTypes) : p.shift.get (.cons x env) = p.get env := by
  induction p with
  | var => rfl
  | field p l ih => simp [Place.shift, Place.get, ih]
  | index p i ih => simp [Place.shift, Place.get, ih]
  | slot p i ih => simp [Place.shift, Place.get, ih]
  | range p lo len ih => simp only [Place.shift, Place.get, Atom.denote_shift, ih]
  | pair2 p i j ih => simp [Place.shift, Place.get, ih]
  | rangeS m lo len => simp only [Place.shift, Place.get, Atom.denote_shift]; rfl
  | pair2S m i j => simp only [Place.shift, Place.get, Atom.denote_shift]; rfl

@[simp] theorem Place.ok_shift {varTypes : List Ty} {s t : Ty} (p : Place varTypes t) (x : s.carrier)
    (env : Env varTypes) : p.shift.ok (.cons x env) ↔ p.ok env := by
  induction p with
  | var => simp [Place.shift, Place.ok]
  | field p l ih => simp [Place.shift, Place.ok, ih]
  | index p i ih => simp [Place.shift, Place.ok, ih]
  | slot p i ih => simp [Place.shift, Place.ok, ih]
  | range p lo len ih => simp [Place.shift, Place.ok, ih]
  | pair2 p i j ih => simp [Place.shift, Place.ok, ih]
  | rangeS m lo len => simp only [Place.shift, Place.ok, Atom.denote_shift]; rfl
  | pair2S m i j => simp only [Place.shift, Place.ok, Atom.denote_shift]; rfl

/-! ## Guards -/

/-! ## The checked read -/

end Millipede
