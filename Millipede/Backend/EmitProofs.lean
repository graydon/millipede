module

public import Millipede.Backend.Emit
public import Millipede.Object.LinkProofs

/-!
# Where an object places its functions

`placeObject_fn` says where the object of assembled functions holds one of them: its symbol is
global and defined at its offset in the one `.text` section, the section holds its bytes there,
and the object's relocations are the function's own, moved to its offset, between relocations
that patch no byte of it. The linker patches the section, so these facts give the function's
bytes as the linker patches them, which `Link.LoadedLink.fn_placed` reads off.

The functions are placed in order, each at or after the end of the one before, as `PlacedFrom`
says, so their bytes do not overlap and `textBytes_slice` finds each at its offset.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Obj Millipede.Linker

/-- Placed functions in increasing order from `pos`, each at or after the end of the one before.
This is proof-only evidence. -/
def PlacedFrom : Nat → List PlacedFn → Prop
  | _, [] => True
  | pos, fn :: rest => pos ≤ fn.offset ∧ PlacedFrom (fn.offset + fn.asm.bytes.length) rest

/-- A function placed after `pos`, in order, starts at or after `pos`. -/
theorem PlacedFrom.le : ∀ {pos : Nat} {placed : List PlacedFn}, PlacedFrom pos placed →
    ∀ fn ∈ placed, pos ≤ fn.offset
  | _, [], _, _, member => by cases member
  | _, first :: rest, inOrder, fn, member => by
    rcases List.mem_cons.mp member with rfl | inRest
    · exact inOrder.1
    · have := PlacedFrom.le inOrder.2 fn inRest
      have := inOrder.1
      omega

/-- `placeFns` places functions in order from `start`, when the alignment is positive. -/
theorem placeFns_from {fnAlign : Nat} (positive : 0 < fnAlign) :
    ∀ (start : Nat) (items : List (String × AsmOut)),
      PlacedFrom start (placeFns fnAlign start items)
  | _, [] => trivial
  | start, (name, asm) :: rest => by
    refine ⟨?_, placeFns_from positive _ rest⟩
    have := Nat.div_add_mod (start + fnAlign - 1) fnAlign
    have := Nat.mod_lt (start + fnAlign - 1) positive
    show start ≤ (start + fnAlign - 1) / fnAlign * fnAlign
    rw [Nat.mul_comm]
    omega

/-- `placeFns` places each function at a multiple of the alignment. -/
theorem placeFns_aligned (fnAlign : Nat) :
    ∀ (start : Nat) (items : List (String × AsmOut)), ∀ fn ∈ placeFns fnAlign start items,
      fnAlign ∣ fn.offset
  | _, [], _, member => by cases member
  | start, (name, asm) :: rest, fn, member => by
    rcases List.mem_cons.mp member with rfl | inRest
    · exact ⟨_, Nat.mul_comm _ _⟩
    · exact placeFns_aligned fnAlign _ rest fn inRest

/-- `placeFns` keeps each function's name and code, in order. -/
theorem placeFns_items (fnAlign : Nat) :
    ∀ (start : Nat) (items : List (String × AsmOut)),
      (placeFns fnAlign start items).map (fun fn => (fn.name, fn.asm)) = items
  | _, [] => rfl
  | start, (name, asm) :: rest => by
    simp [placeFns, placeFns_items fnAlign _ rest]

/-- The step of `textBytes` that appends one function after padding. -/
abbrev textStep (padByte : UInt8) (bytes : List UInt8) (fn : PlacedFn) : List UInt8 :=
  bytes ++ List.replicate (fn.offset - bytes.length) padByte ++ fn.asm.bytes

/-- Appending functions placed in order after the bytes so far keeps those bytes, and holds each
function's bytes at its offset. -/
theorem foldl_textStep (padByte : UInt8) :
    ∀ (placed : List PlacedFn) (bytes : List UInt8), PlacedFrom bytes.length placed →
      bytes <+: placed.foldl (textStep padByte) bytes ∧
        ∀ fn ∈ placed, fn.offset + fn.asm.bytes.length ≤
            (placed.foldl (textStep padByte) bytes).length ∧
          (((placed.foldl (textStep padByte) bytes).drop fn.offset).take
            fn.asm.bytes.length) = fn.asm.bytes
  | [], _, _ => ⟨List.prefix_refl _, fun _ member => by cases member⟩
  | fn :: rest, bytes, inOrder => by
    have length : (textStep padByte bytes fn).length = fn.offset + fn.asm.bytes.length := by
      simp only [textStep, List.length_append, List.length_replicate]
      have := inOrder.1
      omega
    obtain ⟨⟨tail, grown⟩, later⟩ :=
      foldl_textStep padByte rest (textStep padByte bytes fn) (length ▸ inOrder.2)
    simp only [List.foldl_cons]
    refine ⟨(by simp [textStep, List.append_assoc] : bytes <+: textStep padByte bytes fn).trans
      ⟨tail, grown⟩, fun other member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · -- the function's bytes end the bytes after its step, which the later steps keep
      have padded : (bytes ++ List.replicate (other.offset - bytes.length) padByte).length =
          other.offset := by
        simp only [List.length_append, List.length_replicate]
        have := inOrder.1
        omega
      have shape : textStep padByte bytes other ++ tail =
          (bytes ++ List.replicate (other.offset - bytes.length) padByte) ++
            (other.asm.bytes ++ tail) := by
        simp [textStep]
      rw [← grown, shape]
      refine ⟨?_, by rw [List.drop_left' padded, List.take_left]⟩
      simp only [List.length_append, List.length_replicate] at padded ⊢
      omega
    · exact later other inRest

/-- In functions placed in order, those before one end at or before its offset, and those after
start at or after its end. -/
theorem PlacedFrom.apart {pos : Nat} {before after : List PlacedFn} {fn : PlacedFn}
    (inOrder : PlacedFrom pos (before ++ fn :: after)) :
    (∀ other ∈ before, other.offset + other.asm.bytes.length ≤ fn.offset) ∧
      ∀ other ∈ after, fn.offset + fn.asm.bytes.length ≤ other.offset := by
  induction before generalizing pos with
  | nil => exact ⟨by simp, PlacedFrom.le (placed := after) inOrder.2⟩
  | cons first rest ih =>
    obtain ⟨early, late⟩ := ih inOrder.2
    refine ⟨fun other member => ?_, late⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · have := inOrder.2.le fn (by simp)
      omega
    · exact early other inRest

/-- A `flatMapM` of an append that succeeds is the append of the two `flatMapM`s. -/
theorem flatMapM_append_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {front back : List α} {out : List β}, (front ++ back).flatMapM f = .ok out →
      ∃ first second, front.flatMapM f = .ok first ∧ back.flatMapM f = .ok second ∧
        out = first ++ second
  | [], back, out, ok => ⟨[], out, rfl, ok, rfl⟩
  | item :: rest, back, out, ok => by
    simp only [List.cons_append, List.flatMapM_cons, Bytes.bind_eq_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨mine, mineOk, later, laterOk, rfl⟩ := ok
    obtain ⟨first, second, firstOk, secondOk, rfl⟩ := flatMapM_append_ok laterOk
    exact ⟨mine ++ first, second, by simp [List.flatMapM_cons, mineOk, firstOk, bind,
      Except.bind, pure, Except.pure], secondOk, by simp⟩

/-- Each element of a successful `flatMapM` comes from the result of one item. -/
theorem flatMapM_ok_mem {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {items : List α} {out : List β}, items.flatMapM f = .ok out →
      ∀ b ∈ out, ∃ item ∈ items, ∃ part, f item = .ok part ∧ b ∈ part
  | [], out, ok, b, member => by
    simp only [List.flatMapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok; cases member
  | item :: rest, out, ok, b, member => by
    simp only [List.flatMapM_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨mine, mineOk, later, laterOk, rfl⟩ := ok
    rcases List.mem_append.mp member with own | inLater
    · exact ⟨item, List.mem_cons_self, mine, mineOk, own⟩
    · obtain ⟨other, otherMem, part, partOk, inPart⟩ := flatMapM_ok_mem laterOk b inLater
      exact ⟨other, List.mem_cons_of_mem _ otherMem, part, partOk, inPart⟩

/-- A relocation of a placed function patches `.text` at the function's offset plus the offset
of one of the function's own relocations, of that relocation's kind. -/
theorem fnRelocs_mem {symbols : List Obj.Symbol} {fn : PlacedFn} {relocs : List Obj.Reloc}
    (ok : fnRelocs symbols fn = .ok relocs) :
    ∀ reloc ∈ relocs, ∃ own ∈ fn.asm.relocs, reloc.sectionIdx = 0 ∧
      reloc.offset = fn.offset + own.offset ∧ reloc.kind = own.kind := by
  intro reloc member
  obtain ⟨own, ownMem, ownOk⟩ := mapM_ok_result ok reloc member
  refine ⟨own, ownMem, ?_⟩
  split at ownOk
  · cases ownOk
    exact ⟨rfl, rfl, rfl⟩
  · cases ownOk

/-- Where the object of placed functions holds one of them: its one section `.text` holds the
function's bytes at the function's offset, the function's symbol is global and defined there,
every symbol is global, and the object's relocations are the function's own between others that
patch no byte of it, all in `.text`. This is proof-only evidence. -/
structure FnPlaced (layout : TextLayout) (obj : Obj.Object) (fn : PlacedFn) : Prop where
  /-- the one section is `.text`, which holds the function's bytes at its offset -/
  text : ∃ bytes, obj.sections =
      [{ name := ".text", kind := .text, align := layout.fnAlign, bytes }] ∧
    fn.offset + fn.asm.bytes.length ≤ bytes.length ∧
      (bytes.drop fn.offset).take fn.asm.bytes.length = fn.asm.bytes
  /-- the function's offset is a multiple of the alignment -/
  aligned : layout.fnAlign ∣ fn.offset
  /-- the function's symbol is global and defined at its offset in `.text` -/
  symbol : Obj.Symbol.mk fn.name (some (0, fn.offset)) true fn.asm.bytes.length ∈ obj.symbols
  /-- every symbol is global -/
  global : ∀ sym ∈ obj.symbols, sym.global = true
  /-- the relocations are the function's own between others that patch no byte of it -/
  relocs : ∃ before own after, obj.relocs = before ++ own ++ after ∧
    fnRelocs obj.symbols fn = .ok own ∧ ∀ reloc ∈ before ++ after,
      reloc.offset + fieldWidth reloc.kind ≤ fn.offset ∨
        fn.offset + fn.asm.bytes.length ≤ reloc.offset
  /-- every relocation patches `.text` -/
  inText : ∀ reloc ∈ obj.relocs, reloc.sectionIdx = 0

/-- **The object of placed functions holds each of them as `FnPlaced` says**, when the alignment
is positive and each function's relocations patch its own bytes. The functions are placed in
order by `placeFns_from`, so `foldl_textStep` finds each one's bytes at its offset and the
relocations of the others lie outside them. -/
theorem placeObject_fn {layout : TextLayout} {assembled : List (String × AsmOut)}
    {externs : List String} {obj : Obj.Object}
    (ok : placeObject layout assembled externs = .ok obj) (positive : 0 < layout.fnAlign)
    (fits : ∀ item ∈ assembled, ∀ reloc ∈ item.2.relocs,
      reloc.offset + fieldWidth reloc.kind ≤ item.2.bytes.length)
    {name : String} {asm : AsmOut} (member : (name, asm) ∈ assembled) :
    ∃ fn : PlacedFn, fn.name = name ∧ fn.asm = asm ∧ FnPlaced layout obj fn := by
  simp only [placeObject, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨relocs, relocsOk, rfl⟩ := ok
  have items := placeFns_items layout.fnAlign 0 assembled
  have inOrder := placeFns_from positive 0 assembled
  have aligned := placeFns_aligned layout.fnAlign 0 assembled
  generalize placeFns layout.fnAlign 0 assembled = placed at items inOrder aligned relocsOk
  obtain ⟨fn, fnMem, same⟩ := List.mem_map.mp (items ▸ member)
  simp only [Prod.mk.injEq] at same
  refine ⟨fn, same.1, same.2, ?_⟩
  -- the relocations of a placed function patch its own bytes
  have fnFits : ∀ other ∈ placed, ∀ reloc ∈ other.asm.relocs,
      reloc.offset + fieldWidth reloc.kind ≤ other.asm.bytes.length :=
    fun other otherMem => fits _ (items ▸ List.mem_map_of_mem otherMem)
  obtain ⟨before, after, rfl⟩ := List.append_of_mem fnMem
  obtain ⟨early, late⟩ := inOrder.apart
  obtain ⟨front, back, frontOk, backOk, rfl⟩ := flatMapM_append_ok relocsOk
  simp only [List.flatMapM_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at backOk
  obtain ⟨own, ownOk, after', afterOk, rfl⟩ := backOk
  -- a relocation of another function lies in that function's bytes, outside this one's
  have outside : ∀ reloc ∈ front ++ after', reloc.offset + fieldWidth reloc.kind ≤ fn.offset ∨
      fn.offset + fn.asm.bytes.length ≤ reloc.offset := by
    intro reloc relocMem
    rcases List.mem_append.mp relocMem with inFront | inAfter
    · obtain ⟨other, otherMem, part, partOk, inPart⟩ := flatMapM_ok_mem frontOk reloc inFront
      obtain ⟨source, sourceMem, -, offset, kind⟩ := fnRelocs_mem partOk reloc inPart
      have := fnFits other (by simp [otherMem]) source sourceMem
      have := early other otherMem
      left; rw [offset, kind]; omega
    · obtain ⟨other, otherMem, part, partOk, inPart⟩ := flatMapM_ok_mem afterOk reloc inAfter
      have := late other otherMem
      obtain ⟨source, -, -, offset, -⟩ := fnRelocs_mem partOk reloc inPart
      right; omega
  have inText : ∀ reloc ∈ front ++ (own ++ after'), reloc.sectionIdx = 0 := by
    intro reloc relocMem
    obtain ⟨other, -, part, partOk, inPart⟩ := flatMapM_ok_mem relocsOk reloc relocMem
    obtain ⟨_, _, inSection, _⟩ := fnRelocs_mem partOk reloc inPart
    exact inSection
  obtain ⟨-, slices⟩ := foldl_textStep layout.padByte (before ++ fn :: after) [] inOrder
  exact { text := ⟨_, rfl, slices fn (by simp)⟩,
          aligned := aligned fn fnMem
          symbol := List.mem_append_left _ (List.mem_map_of_mem (by simp))
          global := by
            intro sym member
            simp only [moduleSymbols, List.mem_append, List.mem_map] at member
            rcases member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          relocs := ⟨front, own, after', by simp, ownOk, outside⟩
          inText }

end Millipede.Backend
