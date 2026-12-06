module

public import Std.Tactic.Do

/-!
# Composing parts in order

A program is compiled one part at a time, where a part is a function of a module, and each part
is proved to realise the declaration of its symbol assuming only that the symbols it calls
realise theirs. To realise a declaration is to behave at the machine level as the declaration
says, which `X64.Realises` makes precise for x86-64. This file holds the step that joins those
theorems: when every symbol a part calls is defined by an earlier part or is a C function whose
realisation is trusted, every part realises its declaration.

`realise_parts` is that theorem, for parts in any order of definition. `realise_modules` applies
it to modules, each a list of parts that may call parts of earlier modules, so the theorem of a
module and the linker's theorem have the same shape. Both are generic in what realisation means,
so they serve every level at which the program is composed.
-/

@[expose] public section

namespace Millipede.Link

/-- What composition needs to know of a part: the symbol it defines and the symbols it calls.
This is data. -/
structure PartInfo where
  /-- the symbol the part defines -/
  sym : String
  /-- the symbols the part calls -/
  calls : List String
  deriving DecidableEq, Repr, Inhabited

/-- The parts are in order: every symbol a part calls is defined by an earlier part or is
trusted. -/
def InOrder (trusted : String → Prop) (parts : List PartInfo) : Prop :=
  ∀ (index : Nat) (part : PartInfo), parts[index]? = some part →
    ∀ sym ∈ part.calls, trusted sym ∨ ∃ earlier < index, (parts[earlier]?.map PartInfo.sym) = some sym

/-- What composing parts assumes, for a notion `Realises` of a symbol realising its
declaration. This is proof-only evidence. -/
structure PartsCompose (Realises : String → Prop) (trusted : String → Prop)
    (parts : List PartInfo) : Prop where
  /-- every symbol a part calls is defined earlier or trusted -/
  inOrder : InOrder trusted parts
  /-- each part realises its declaration when the symbols it calls realise theirs -/
  part : ∀ part ∈ parts, (∀ sym ∈ part.calls, Realises sym) → Realises part.sym
  /-- each trusted symbol realises its declaration -/
  trustedRealise : ∀ sym, trusted sym → Realises sym

/-- Every part of a list in order realises its declaration, when each realises it assuming its
callees do and the trusted symbols do. The proof is by strong induction on a part's position:
each callee is trusted or defined at an earlier position, where the induction hypothesis
applies. -/
theorem realise_parts {Realises : String → Prop} {trusted : String → Prop}
    {parts : List PartInfo} (compose : PartsCompose Realises trusted parts) :
    ∀ part ∈ parts, Realises part.sym := by
  -- every part at a position below `bound` realises its declaration
  have below : ∀ (bound index : Nat) (part : PartInfo), index < bound →
      parts[index]? = some part → Realises part.sym := by
    intro bound
    induction bound with
    | zero => intro _ _ lt; omega
    | succ bound ih =>
      intro index part lt found
      apply compose.part part (List.mem_of_getElem? found)
      intro sym called
      rcases compose.inOrder index part found sym called with isTrusted | ⟨earlier, lt', defines⟩
      · exact compose.trustedRealise sym isTrusted
      · cases hEarlier : parts[earlier]? with
        | none => simp [hEarlier] at defines
        | some other =>
          simp only [hEarlier, Option.map_some, Option.some.injEq] at defines
          exact defines ▸ ih earlier other (by omega) hEarlier
  intro part member
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  exact below (index + 1) index part (by omega) found

/-- Every part of every module realises its declaration, when the modules' parts in link order
are in order. A module's theorem assumes that its imports realise their declarations, and
linking the modules in order discharges each import by the theorem of an earlier module or by
trust in a C function. -/
theorem realise_modules {Realises : String → Prop} {trusted : String → Prop}
    {modules : List (List PartInfo)} (compose : PartsCompose Realises trusted modules.flatten) :
    ∀ module ∈ modules, ∀ part ∈ module, Realises part.sym :=
  fun _ moduleMember _ partMember =>
    realise_parts compose _ (List.mem_flatten.mpr ⟨_, moduleMember, partMember⟩)

end Millipede.Link
