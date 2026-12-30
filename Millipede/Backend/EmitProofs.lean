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

namespace Millipede.Backend

open Millipede.Obj Millipede.Linker

/-- Placed functions in increasing order from `pos`, each at or after the end of the one before.
This is proof-only evidence. -/
public def PlacedFrom : Nat → List PlacedFn → Prop
  | _, [] => True
  | pos, fn :: rest => pos ≤ fn.offset ∧ PlacedFrom (fn.offset + fn.asm.bytes.length) rest

/-- A function placed after `pos`, in order, starts at or after `pos`. -/
public theorem PlacedFrom.le :
    ∀ {pos : Nat} {placed : List PlacedFn}, PlacedFrom pos placed → ∀ fn ∈ placed, pos ≤ fn.offset
  | _, [], _, _, member => nomatch member
  | _, _ :: _, inOrder, fn, member => by
    rcases List.mem_cons.mp member with rfl | inRest
    · exact inOrder.1
    · exact
        Nat.le_trans inOrder.1
          (Nat.le_trans (Nat.le_add_right _ _) (PlacedFrom.le inOrder.2 fn inRest))

/-- `placeFns` places functions in order from `start`, when the alignment is positive. -/
public theorem placeFns_from {fnAlign : Nat} (positive : 0 < fnAlign) :
    ∀ (start : Nat) (items : List (String × AsmOut)),
      PlacedFrom start (placeFns fnAlign start items)
  | _, [] => trivial
  | start, (_, _) :: rest =>
    ⟨by
      have hDiv := Nat.div_add_mod (start + fnAlign - 1) fnAlign
      have hMod := Nat.mod_lt (start + fnAlign - 1) positive
      change start ≤ (start + fnAlign - 1) / fnAlign * fnAlign
      rw [Nat.mul_comm]
      omega, placeFns_from positive _ rest⟩

/-- `placeFns` places each function at a multiple of the alignment. -/
private theorem placeFns_aligned (fnAlign : Nat) :
    ∀ (start : Nat) (items : List (String × AsmOut)),
      ∀ fn ∈ placeFns fnAlign start items, fnAlign ∣ fn.offset
  | _, [], _, member => nomatch member
  | _, _ :: rest, fn, member => by
    rcases List.mem_cons.mp member with rfl | inRest
    · exact ⟨_, Nat.mul_comm _ _⟩
    · exact placeFns_aligned fnAlign _ rest fn inRest

/-- `placeFns` keeps each function's name and code, in order. -/
private theorem placeFns_items (fnAlign : Nat) :
    ∀ (start : Nat) (items : List (String × AsmOut)),
      (placeFns fnAlign start items).map (fun fn => (fn.name, fn.asm)) = items
  | _, [] => rfl
  | _, (_, _) :: rest => congrArg (_ :: ·) (placeFns_items fnAlign _ rest)

/-- The step of `textBytes` that appends one function after padding. -/
public abbrev textStep (padByte : UInt8) (bytes : List UInt8) (fn : PlacedFn) : List UInt8 :=
  bytes ++ List.replicate (fn.offset - bytes.length) padByte ++ fn.asm.bytes

/-- Appending functions placed in order after the bytes so far keeps those bytes, and holds each
function's bytes at its offset. -/
public theorem foldl_textStep (padByte : UInt8) :
    ∀ (placed : List PlacedFn) (bytes : List UInt8),
      PlacedFrom bytes.length placed →
        bytes <+: placed.foldl (textStep padByte) bytes ∧
          ∀ fn ∈ placed,
            fn.offset + fn.asm.bytes.length ≤ (placed.foldl (textStep padByte) bytes).length ∧
              (((placed.foldl (textStep padByte) bytes).drop fn.offset).take fn.asm.bytes.length) =
                fn.asm.bytes
  | [], _, _ => ⟨List.prefix_refl _, fun _ member => nomatch member⟩
  | fn :: rest, bytes, inOrder => by
    have padded :
      (bytes ++ List.replicate (fn.offset - bytes.length) padByte).length = fn.offset := by
      rw [List.length_append, List.length_replicate, Nat.add_sub_of_le inOrder.1]
    have length : (textStep padByte bytes fn).length = fn.offset + fn.asm.bytes.length := by
      rw [textStep, List.length_append, padded]
    have inOrderRest : PlacedFrom (textStep padByte bytes fn).length rest := by
      rw [length]
      exact inOrder.2
    obtain ⟨⟨tail, grown⟩, later⟩ :=
      foldl_textStep padByte rest (textStep padByte bytes fn) inOrderRest
    simp only [List.foldl_cons]
    have hPrefix : bytes <+: textStep padByte bytes fn := by
      rw [textStep, List.append_assoc]
      exact List.prefix_append _ _
    refine ⟨hPrefix.trans ⟨tail, grown⟩, fun other member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · rw [← grown]
      have hLen :
        other.offset + other.asm.bytes.length ≤ (textStep padByte bytes other ++ tail).length := by
        rw [List.length_append, length]
        exact Nat.le_add_right _ _
      have hSlice :
        ((textStep padByte bytes other ++ tail).drop other.offset).take other.asm.bytes.length =
          other.asm.bytes := by
        rw [textStep, List.append_assoc, List.drop_left' padded, List.take_left]
      exact ⟨hLen, hSlice⟩
    · exact later other inRest

/-- In functions placed in order, those before one end at or before its offset, and those after
start at or after its end. -/
public theorem PlacedFrom.apart {pos : Nat} {before after : List PlacedFn} {fn : PlacedFn}
    (inOrder : PlacedFrom pos (before ++ fn :: after)) :
    (∀ other ∈ before, other.offset + other.asm.bytes.length ≤ fn.offset) ∧
      ∀ other ∈ after, fn.offset + fn.asm.bytes.length ≤ other.offset := by
  induction before generalizing pos with
  | nil => exact ⟨fun _ member => (nomatch member), PlacedFrom.le (placed := after) inOrder.2⟩
  | cons _ _ ih =>
    obtain ⟨early, late⟩ := ih inOrder.2
    refine ⟨fun other member => ?_, late⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · exact inOrder.2.le fn (List.mem_append_right _ List.mem_cons_self)
    · exact early other inRest

/-- Result of splitting a successful `flatMapM` on a cons list. This is proof-only evidence. -/
private structure FlatMapMConsOut {α β ε : Type} (f : α → Except ε (List β)) (head : α)
    (tail : List α) (mine later out : List β) : Prop where
  /-- `head` maps to `mine` -/
  headOk : f head = .ok mine
  /-- `tail` maps to `later` -/
  tailOk : tail.flatMapM f = .ok later
  /-- the combined output is `mine ++ later` -/
  outEq : out = mine ++ later

/-- Splitting a successful `flatMapM` on a cons list yields the head and tail outputs. -/
private theorem flatMapM_cons_ok {α β ε : Type} {f : α → Except ε (List β)} {head : α}
    {tail : List α} {out : List β} (ok : (head :: tail).flatMapM f = .ok out) :
    ∃ mine later, FlatMapMConsOut f head tail mine later out := by
  simp only [List.flatMapM_cons, bind, Except.bind, pure, Except.pure] at ok
  cases hHead : f head with
  | error _ => simp [hHead] at ok
  | ok mine =>
    cases hTail : tail.flatMapM f with
    | error _ => simp [hHead, hTail] at ok
    | ok later =>
      simp only [hHead, hTail, Except.ok.injEq] at ok
      exact ⟨mine, later, { headOk := hHead, tailOk := hTail, outEq := ok.symm }⟩

/-- Result of splitting a successful `flatMapM` across list concatenation. This is proof-only
evidence. -/
private structure FlatMapMAppendOut {α β ε : Type} (f : α → Except ε (List β)) (front back : List α)
    (first second out : List β) : Prop where
  /-- `front` maps to `first` -/
  frontOk : front.flatMapM f = .ok first
  /-- `back` maps to `second` -/
  backOk : back.flatMapM f = .ok second
  /-- the combined output is `first ++ second` -/
  outEq : out = first ++ second

/-- A `flatMapM` of an append that succeeds is the append of the two `flatMapM`s. -/
private theorem flatMapM_append_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {front back : List α} {out : List β},
      (front ++ back).flatMapM f = .ok out →
        ∃ first second, FlatMapMAppendOut f front back first second out
  | [], _, _, ok => ⟨[], _, { frontOk := rfl, backOk := ok, outEq := rfl }⟩
  | head :: tail, _, _, ok => by
    obtain ⟨mine, later, hCons⟩ := flatMapM_cons_ok ok
    obtain ⟨first, second, hSplit⟩ := flatMapM_append_ok hCons.tailOk
    have hFront : (head :: tail).flatMapM f = .ok (mine ++ first) := by
      simp [List.flatMapM_cons, hCons.headOk, hSplit.frontOk, bind, Except.bind, pure, Except.pure]
    exact
      ⟨mine ++ first, second,
        { frontOk := hFront
          backOk := hSplit.backOk
          outEq := by rw [hCons.outEq, hSplit.outEq, List.append_assoc] }⟩

/-- Evidence that an element of `items.flatMapM f` comes from a member `item` producing `part`.
This is proof-only evidence. -/
private structure FlatMapMMemOut {α β ε : Type} (f : α → Except ε (List β)) (items : List α) (b : β)
    (item : α) (part : List β) : Prop where
  /-- `item` belongs to `items` -/
  mem : item ∈ items
  /-- `f` maps `item` to `part` -/
  ok : f item = .ok part
  /-- `b` belongs to `part` -/
  inPart : b ∈ part

/-- Each element of a successful `flatMapM` comes from the result of one item. -/
private theorem flatMapM_ok_mem {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {items : List α} {out : List β},
      items.flatMapM f = .ok out → ∀ b ∈ out, ∃ item part, FlatMapMMemOut f items b item part
  | [], _, ok, _, member => by
    simp only [List.flatMapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    cases member
  | item :: _, _, ok, b, member => by
    obtain ⟨mine, later, hCons⟩ := flatMapM_cons_ok ok
    rw [hCons.outEq] at member
    rcases List.mem_append.mp member with own | inLater
    · exact ⟨item, mine, { mem := List.mem_cons_self, ok := hCons.headOk, inPart := own }⟩
    · obtain ⟨other, part, hPart⟩ := flatMapM_ok_mem hCons.tailOk b inLater
      exact
        ⟨other, part,
          { mem := List.mem_cons_of_mem _ hPart.mem, ok := hPart.ok, inPart := hPart.inPart }⟩

/-- Evidence that an object relocation produced by `fnRelocs` matches one of the function's own
relocations in `.text`. This is proof-only evidence. -/
public structure FnRelocMatch (fn : PlacedFn) (own : AsmReloc) (reloc : Obj.Reloc) : Prop where
  /-- the relocation targets `.text`, section index 0 -/
  sectionIdx : reloc.sectionIdx = 0
  /-- the relocation offset is the function's offset plus `own.offset` -/
  offset : reloc.offset = fn.offset + own.offset
  /-- the relocation kind matches `own.kind` -/
  kind : reloc.kind = own.kind

/-- A relocation of a placed function patches `.text` at the function's offset plus the offset
of one of the function's own relocations, of that relocation's kind. -/
public theorem fnRelocs_mem {symbols : List Obj.Symbol} {fn : PlacedFn} {relocs : List Obj.Reloc}
    (ok : fnRelocs symbols fn = .ok relocs) :
    ∀ reloc ∈ relocs, ∃ own ∈ fn.asm.relocs, FnRelocMatch fn own reloc := fun reloc member => by
  obtain ⟨own, ownMem, ownOk⟩ := mapM_ok_result ok reloc member
  split at ownOk <;> cases ownOk
  exact ⟨own, ownMem, { sectionIdx := rfl, offset := rfl, kind := rfl }⟩

/-- Where the object of placed functions holds one of them: its one section `.text` holds the
function's bytes at the function's offset, the function's symbol is global and defined there,
every symbol is global, and the object's relocations are the function's own between others that
patch no byte of it, all in `.text`. This is proof-only evidence. -/
public structure FnPlaced (layout : TextLayout) (obj : Obj.Object) (fn : PlacedFn) : Prop where
  /-- the one section is `.text`, which holds the function's bytes at its offset -/
  text :
    ∃ bytes,
      obj.sections = [{ name := ".text", kind := .text, align := layout.fnAlign, bytes }] ∧
        fn.offset + fn.asm.bytes.length ≤ bytes.length ∧
        (bytes.drop fn.offset).take fn.asm.bytes.length = fn.asm.bytes
  /-- the function's offset is a multiple of the alignment -/
  aligned : layout.fnAlign ∣ fn.offset
  /-- the function's symbol is global and defined at its offset in `.text` -/
  symbol : Obj.Symbol.mk fn.name (some (0, fn.offset)) true fn.asm.bytes.length ∈ obj.symbols
  /-- every symbol is global -/
  global : ∀ sym ∈ obj.symbols, sym.global = true
  /-- the relocations are the function's own between others that patch no byte of it -/
  relocs :
    ∃ before own after,
      obj.relocs = before ++ own ++ after ∧
        fnRelocs obj.symbols fn = .ok own ∧
        ∀ reloc ∈ before ++ after,
          reloc.offset + fieldWidth reloc.kind ≤ fn.offset ∨
            fn.offset + fn.asm.bytes.length ≤ reloc.offset
  /-- every relocation patches `.text` -/
  inText : ∀ reloc ∈ obj.relocs, reloc.sectionIdx = 0

/-- Evidence that `fn` is the placed entry for `(name, asm)` inside `obj`. This is proof-only
evidence. -/
public structure PlacedFnAt (layout : TextLayout) (obj : Obj.Object) (name : String) (asm : AsmOut)
    (fn : PlacedFn) : Prop where
  /-- `fn` has the requested function name -/
  nameEq : fn.name = name
  /-- `fn` has the requested assembled code -/
  asmEq : fn.asm = asm
  /-- `fn` is placed in `obj` according to `layout` -/
  placed : FnPlaced layout obj fn

/-- Inputs for checking that relocations outside `fn` do not overlap `fn`'s byte range. This is
data. -/
private structure RelocSplit where
  /-- the symbol table of the object -/
  symbols : List Obj.Symbol
  /-- placed functions before `fn` -/
  before : List PlacedFn
  /-- the placed function of interest -/
  fn : PlacedFn
  /-- placed functions after `fn` -/
  after : List PlacedFn
  /-- relocations emitted for `before` -/
  front : List Obj.Reloc
  /-- relocations emitted for `after` -/
  back : List Obj.Reloc

/-- Hypotheses showing that the relocations of `split.before` and `split.after` sit outside
`split.fn`'s byte range. This is proof-only evidence. -/
private structure RelocSplitOk (split : RelocSplit) : Prop where
  /-- `split.front` is the `flatMapM` of `fnRelocs` over `split.before` -/
  frontOk : split.before.flatMapM (fnRelocs split.symbols) = .ok split.front
  /-- `split.back` is the `flatMapM` of `fnRelocs` over `split.after` -/
  afterOk : split.after.flatMapM (fnRelocs split.symbols) = .ok split.back
  /-- every function in `split.before` ends at or before `split.fn.offset` -/
  early : ∀ other ∈ split.before, other.offset + other.asm.bytes.length ≤ split.fn.offset
  /-- every function in `split.after` starts at or after `split.fn`'s end -/
  late : ∀ other ∈ split.after, split.fn.offset + split.fn.asm.bytes.length ≤ other.offset
  /-- every relocation of every placed function fits inside that function's bytes -/
  fnFits :
    ∀ other ∈ split.before ++ split.fn :: split.after,
      ∀ reloc ∈ other.asm.relocs, reloc.offset + fieldWidth reloc.kind ≤ other.asm.bytes.length

/-- Relocations of functions placed before or after `split.fn` do not overlap its byte range. -/
private theorem relocs_outside_fn (split : RelocSplit) (ok : RelocSplitOk split) :
    ∀ reloc ∈ split.front ++ split.back,
      reloc.offset + fieldWidth reloc.kind ≤ split.fn.offset ∨
        split.fn.offset + split.fn.asm.bytes.length ≤ reloc.offset := by
  intro reloc relocMem
  rcases List.mem_append.mp relocMem with inFront | inAfter
  · obtain ⟨other, _, hPart⟩ := flatMapM_ok_mem ok.frontOk reloc inFront
    obtain ⟨source, sourceMem, hMatch⟩ := fnRelocs_mem hPart.ok reloc hPart.inPart
    rw [hMatch.offset, hMatch.kind, Nat.add_assoc]
    have hFit := ok.fnFits other (by simp [hPart.mem]) source sourceMem
    exact Or.inl (Nat.le_trans (Nat.add_le_add_left hFit _) (ok.early other hPart.mem))
  · obtain ⟨other, _, hPart⟩ := flatMapM_ok_mem ok.afterOk reloc inAfter
    obtain ⟨_, _, hMatch⟩ := fnRelocs_mem hPart.ok reloc hPart.inPart
    rw [hMatch.offset]
    exact Or.inr (Nat.le_trans (ok.late other hPart.mem) (Nat.le_add_right _ _))

/-- Inputs to `placeObject` and the resulting object file. This is data. -/
public structure PlacedObjectCtx where
  /-- the target text layout controlling alignment and padding -/
  layout : TextLayout
  /-- the assembled functions placed into the object -/
  assembled : List (String × AsmOut)
  /-- the external symbol names declared by the module -/
  externs : List String
  /-- the emitted object file -/
  obj : Obj.Object

/-- Evidence that `ctx.obj` is a valid output of `placeObject` with positive alignment and
in-bounds relocations on every assembled function. This is proof-only evidence. -/
public structure PlacedObjectOk (ctx : PlacedObjectCtx) : Prop where
  /-- `placeObject` succeeded with `ctx.obj` -/
  ok : placeObject ctx.layout ctx.assembled ctx.externs = .ok ctx.obj
  /-- the function alignment is positive -/
  positive : 0 < ctx.layout.fnAlign
  /-- every relocation of every assembled function fits within its bytes -/
  fits :
    ∀ item ∈ ctx.assembled,
      ∀ reloc ∈ item.2.relocs, reloc.offset + fieldWidth reloc.kind ≤ item.2.bytes.length

/-- The object of placed functions holds each of them as `FnPlaced` says, when the alignment is
positive and each function's relocations patch its own bytes. The functions are placed in order by
`placeFns_from`, so `foldl_textStep` finds each one's bytes at its offset and the relocations of
the others lie outside them. -/
public theorem placeObject_fn {ctx : PlacedObjectCtx} (placedOk : PlacedObjectOk ctx)
    {name : String} {asm : AsmOut} (member : (name, asm) ∈ ctx.assembled) :
    ∃ fn : PlacedFn, PlacedFnAt ctx.layout ctx.obj name asm fn := by
  have ok := placedOk.ok
  have positive := placedOk.positive
  have fits := placedOk.fits
  simp only [placeObject, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨relocs, relocsOk, hObj⟩ := ok
  cases ctx with
  | mk layout assembled externs
    obj =>
    dsimp only at hObj member positive fits relocsOk ⊢
    subst hObj
    have items := placeFns_items layout.fnAlign 0 assembled
    have inOrder := placeFns_from positive 0 assembled
    have aligned := placeFns_aligned layout.fnAlign 0 assembled
    generalize placeFns layout.fnAlign 0 assembled = placed at items inOrder aligned relocsOk
    have memberMap : (name, asm) ∈ placed.map (fun fn => (fn.name, fn.asm)) := by
      rw [items]
      exact member
    obtain ⟨fn, fnMem, same⟩ := List.mem_map.mp memberMap
    simp only [Prod.mk.injEq] at same
    have fnFits :
      ∀ other ∈ placed,
        ∀ reloc ∈ other.asm.relocs, reloc.offset + fieldWidth reloc.kind ≤ other.asm.bytes.length :=
      fun other otherMem => by
      have hIn : (other.name, other.asm) ∈ assembled := by
        rw [← items]
        exact List.mem_map_of_mem otherMem
      exact fits _ hIn
    obtain ⟨before, after, rfl⟩ := List.append_of_mem fnMem
    obtain ⟨early, late⟩ := inOrder.apart
    obtain ⟨front, back, hSplit⟩ := flatMapM_append_ok relocsOk
    obtain ⟨own, after', hCons⟩ := flatMapM_cons_ok hSplit.backOk
    have hRelocsEq : relocs = front ++ (own ++ after') := by rw [hSplit.outEq, hCons.outEq]
    let split : RelocSplit :=
      { symbols := moduleSymbols (before ++ fn :: after) externs, before, fn, after, front,
        back := after' }
    have outside :=
      relocs_outside_fn split
        { frontOk := hSplit.frontOk, afterOk := hCons.tailOk, early, late, fnFits }
    have inText : ∀ reloc ∈ relocs, reloc.sectionIdx = 0 := fun reloc relocMem => by
      obtain ⟨_, _, hPart⟩ := flatMapM_ok_mem relocsOk reloc relocMem
      obtain ⟨_, _, hMatch⟩ := fnRelocs_mem hPart.ok reloc hPart.inPart
      exact hMatch.sectionIdx
    obtain ⟨-, slices⟩ := foldl_textStep layout.padByte (before ++ fn :: after) [] inOrder
    refine ⟨fn, same.1, same.2, ?_⟩
    exact
      { text := ⟨_, rfl, slices fn (by simp)⟩
        aligned := aligned fn fnMem
        symbol := List.mem_append_left _ (List.mem_map_of_mem (by simp))
        global := fun _ symMem => by
          simp only [moduleSymbols, List.mem_append, List.mem_map] at symMem
          rcases symMem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        relocs := ⟨front, own, after', by rw [hRelocsEq, List.append_assoc], hCons.headOk, outside⟩
        inText }

end Millipede.Backend
