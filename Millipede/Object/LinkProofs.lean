module

public import Millipede.Object.Link

/-!
# Proofs about the linker

These are the proofs of where the linker places each section's bytes and what it patches into
them. `link_section` says that in the image `link` gives, a segment of a placed section's kind
holds the bytes the linker gives the section at the section's address, which are the section's
bytes patched by its fixes. `runSegment_slice` finds them in the segment of their run, using
`runBytes_slice`, and `link_ok` reads the image off `link`.

Each fix is computed from the address `resolve` gives the relocation's symbol, and
`resolve_find` says that for a global symbol or an import this is the address of the export of
the symbol's name, because an import resolves to the first export of its name and `resolve`
refuses a second export of a name. `relocField_holds` says what a fix's field holds for each kind
of relocation, and `window_patchAll` reads a part of patched bytes, such as one function's, as
that part patched by the fixes inside it.

When an image imports functions from shared libraries, `linkImports_ok` and `LinkedImports`
characterize `linkImports` in terms of `link` on the thunks object followed by the runtime and user
objects, placing every `.text` section and symbol of those objects past the thunks.
-/

@[expose] public section

namespace Millipede.Linker

open Millipede.Obj Millipede.Bytes

/-- A 32-bit field read as a signed number. -/
def signed32 (value : Nat) : Int :=
  if value < 2 ^ 31 then value else (value : Int) - 2 ^ 32

/-- The signed number a 26-bit two's complement field holds. -/
def signed26 (value : Nat) : Int :=
  if value < 2 ^ 25 then value else (value : Int) - 2 ^ 26

/-- The offset the J-type immediate of a RISC-V `jal` word holds, read from the upper 20 bits as
`jalImmBits` places it and sign-extended from 21 bits. -/
def jalOffset (word : Nat) : Int :=
  let imm : Nat := word / 2 ^ 31 % 2 * 2 ^ 20 + word / 2 ^ 21 % 2 ^ 10 * 2 +
    word / 2 ^ 20 % 2 * 2 ^ 11 + word / 2 ^ 12 % 2 ^ 8 * 2 ^ 12
  if imm < 2 ^ 20 then imm else (imm : Int) - 2 ^ 21

/-- The word `relocField` writes for a `jal` relocation holds `jal ra` in its low 12 bits and the
offset in its immediate. The proof splits the offset into the four groups of bits `jalImmBits`
moves, each of which `omega` reads back on its own. -/
theorem jal_word_reads {value : Int} (even : value % 2 = 0) (low : -2 ^ 20 ≤ value)
    (high : value < 2 ^ 20) :
    (0x0EF + jalImmBits (value % 2 ^ 21).toNat) % 256 ^ 4 % 2 ^ 12 = 0x0EF ∧
      jalOffset ((0x0EF + jalImmBits (value % 2 ^ 21).toNat) % 256 ^ 4) = value := by
  -- the offset held in 21 bits, and its four groups of bits
  generalize hImm : (value % 2 ^ 21).toNat = imm
  have immValue : value = if imm < 2 ^ 20 then (imm : Int) else (imm : Int) - 2 ^ 21 := by
    split <;> omega
  have immEven : imm % 2 = 0 := by omega
  have immLt : imm < 2 ^ 21 := by omega
  generalize hTop : imm / 2 ^ 20 % 2 = top
  generalize hMid : imm / 2 ^ 12 % 2 ^ 8 = mid
  generalize hEleven : imm / 2 ^ 11 % 2 = eleven
  generalize hLow : imm / 2 % 2 ^ 10 = lowBits
  have split : imm = top * 2 ^ 20 + mid * 2 ^ 12 + eleven * 2 ^ 11 + lowBits * 2 := by omega
  have topLt : top < 2 := by omega
  have midLt : mid < 2 ^ 8 := by omega
  have elevenLt : eleven < 2 := by omega
  have lowLt : lowBits < 2 ^ 10 := by omega
  -- the word, below 2^32, and its fields
  simp only [jalImmBits, hTop, hMid, hEleven, hLow]
  generalize hWord : 0x0EF + (top * 2 ^ 31 + lowBits * 2 ^ 21 + eleven * 2 ^ 20 + mid * 2 ^ 12) =
    word
  clear hTop hMid hEleven hLow hImm
  have wordMod : word % 256 ^ 4 = word := by omega
  rw [wordMod]
  have f31 : word / 2 ^ 31 % 2 = top := by clear immValue split; omega
  have f21 : word / 2 ^ 21 % 2 ^ 10 = lowBits := by clear immValue split; omega
  have f20 : word / 2 ^ 20 % 2 = eleven := by clear immValue split; omega
  have f12 : word / 2 ^ 12 % 2 ^ 8 = mid := by clear immValue split; omega
  refine ⟨by clear immValue split; omega, ?_⟩
  simp only [jalOffset, f31, f21, f20, f12]
  rw [immValue, split]
  split <;> split <;> omega

/-- What a relocation's field holds once it is patched, for `request`: a relative field holds, as
a signed 32-bit number, the target's address plus the addend less the field's address, and an
absolute field holds the target's address plus the addend. -/
def FieldHolds (request : FieldRequest) (field : List UInt8) : Prop :=
  match request.kind with
  | .pc32 => field.length = 4 ∧
      signed32 (leValue field) = request.target + request.addend - request.place
  | .abs64 => field.length = 8 ∧ (leValue field : Int) = request.target + request.addend
  | .call26 => field.length = 4 ∧ leValue field / 2 ^ 26 = call26Opcode / 2 ^ 26 ∧
      4 * signed26 (leValue field % 2 ^ 26) = request.target + request.addend - request.place
  | .jal => field.length = 4 ∧ leValue field % 2 ^ 12 = jalRaOpcode ∧
      jalOffset (leValue field) = request.target + request.addend - request.place

/-- The field `relocField` writes for a request holds what the request's kind asks for. The proof
reads the little-endian bytes back with `leValue_le` and checks the range by `omega`. -/
theorem relocField_holds {request : FieldRequest} {positionIndependent : Bool}
    {field : List UInt8} (written : relocField request positionIndependent = .ok field) :
    FieldHolds request field := by
  obtain ⟨kind, target, place, addend⟩ := request
  cases kind with
  | pc32 =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, signed32]
      split <;> omega
    · cases written
  | abs64 =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
    · split at written
      · cases written
        refine ⟨length_le 8 _, ?_⟩
        rw [leValue_le]
        omega
      · cases written
  | call26 =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, signed26, call26Opcode]
      constructor
      · omega
      · split <;> omega
    · cases written
  | jal =>
    simp only [relocField] at written
    simp only [FieldHolds]
    split at written
    · cases written
      refine ⟨length_le 4 _, ?_⟩
      rw [leValue_le, jalRaOpcode]
      rename_i fits
      exact jal_word_reads fits.1 fits.2.1 fits.2.2
    · cases written

/-! ## Patching -/

/-- A patch inside the bytes keeps their length. -/
theorem patch_length {bytes : List UInt8} {fix : Fix}
    (fits : fix.offset + fix.field.length ≤ bytes.length) :
    (patch bytes fix.offset fix.field).length = bytes.length := by
  simp [patch]
  omega

/-- After a patch inside the bytes, a byte in the patched range is the field's and any other is
the old byte. -/
theorem patch_getElem? {bytes : List UInt8} {fix : Fix}
    (fits : fix.offset + fix.field.length ≤ bytes.length) (index : Nat) :
    (patch bytes fix.offset fix.field)[index]? =
      if fix.offset ≤ index ∧ index < fix.offset + fix.field.length then
        fix.field[index - fix.offset]?
      else bytes[index]? := by
  simp only [patch, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop]
  repeat' split
  all_goals grind

/-- Fixes that lie inside bytes of length `length` keep it. -/
theorem patchAll_length {fixes : List Fix} {bytes : List UInt8}
    (fits : ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length) :
    (patchAll bytes fixes).length = bytes.length := by
  induction fixes generalizing bytes with
  | nil => rfl
  | cons fix rest ih =>
    have kept : (patch bytes fix.offset fix.field).length = bytes.length :=
      patch_length (fits fix (by simp))
    simp only [patchAll]
    rw [ih (fun other mem => kept ▸ fits other (by simp [mem])), kept]

/-! ## A part of patched bytes -/

/-- The fix moved to a part of the bytes from `low` of `count` bytes, when it lies inside it. -/
def Fix.shiftIn (low count : Nat) (fix : Fix) : Option Fix :=
  if low ≤ fix.offset ∧ fix.offset + fix.field.length ≤ low + count then
    some { offset := fix.offset - low, field := fix.field }
  else none

/-- Whether a fix lies inside the part of the bytes from `low` of `count` bytes or outside it. -/
def Fix.Separate (low count : Nat) (fix : Fix) : Prop :=
  (low ≤ fix.offset ∧ fix.offset + fix.field.length ≤ low + count) ∨
    fix.offset + fix.field.length ≤ low ∨ low + count ≤ fix.offset

/-- A part of bytes after a patch inside the bytes is the part patched by the fix moved into it,
when the fix lies inside the part, and the part unchanged when it lies outside. -/
theorem window_patch {bytes : List UInt8} {fix : Fix} {low count : Nat}
    (fits : fix.offset + fix.field.length ≤ bytes.length) (separate : fix.Separate low count) :
    ((patch bytes fix.offset fix.field).drop low).take count =
      match fix.shiftIn low count with
      | some moved => patch ((bytes.drop low).take count) moved.offset moved.field
      | none => (bytes.drop low).take count := by
  by_cases inside : low ≤ fix.offset ∧ fix.offset + fix.field.length ≤ low + count
  · simp only [Fix.shiftIn, inside, and_self, ite_true]
    apply List.ext_getElem?
    intro index
    have movedFits :
        fix.offset - low + fix.field.length ≤ ((bytes.drop low).take count).length := by
      simp; omega
    rw [patch_getElem? (fix := { offset := fix.offset - low, field := fix.field }) movedFits]
    simp only [List.getElem?_take, List.getElem?_drop, patch_getElem? fits]
    grind
  · simp only [Fix.shiftIn, inside, ite_false]
    simp only [Fix.Separate, inside, false_or] at separate
    apply List.ext_getElem?
    intro index
    simp only [List.getElem?_take, List.getElem?_drop, patch_getElem? fits]
    grind

/-- **A part of patched bytes is the part patched by the fixes inside it**, moved into it, when
every fix lies inside the bytes and either inside the part or outside it. -/
theorem window_patchAll {low count : Nat} :
    ∀ {fixes : List Fix} {bytes : List UInt8},
      (∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length) →
      (∀ fix ∈ fixes, fix.Separate low count) →
      ((patchAll bytes fixes).drop low).take count =
        patchAll ((bytes.drop low).take count) (fixes.filterMap (Fix.shiftIn low count))
  | [], _, _, _ => rfl
  | fix :: rest, bytes, fits, separate => by
    have kept : (patch bytes fix.offset fix.field).length = bytes.length :=
      patch_length (fits fix List.mem_cons_self)
    simp only [patchAll]
    rw [window_patchAll (fun other mem => kept ▸ fits other (List.mem_cons_of_mem _ mem))
      (fun other mem => separate other (List.mem_cons_of_mem _ mem)),
      window_patch (fits fix List.mem_cons_self) (separate fix List.mem_cons_self),
      List.filterMap_cons]
    cases fix.shiftIn low count <;> rfl

/-- Every element of a list that `mapM` maps without error has an image among the results. -/
theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results →
      ∀ item ∈ items, ∃ result ∈ results, f item = .ok result
  | [], _, _, item, mem => by cases mem
  | first :: rest, results, mapped, item, mem => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message =>
        simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        cases List.mem_cons.mp mem with
        | inl isFirst => exact ⟨value, by simp, isFirst ▸ firstResult⟩
        | inr inRest =>
          obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem restResult item inRest
          exact ⟨result, by simp [resultMem], resultOk⟩

/-- Every result of a list that `mapM` maps without error is the image of an element. -/
theorem mapM_ok_result {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results →
      ∀ result ∈ results, ∃ item ∈ items, f item = .ok result
  | [], results, mapped, result, mem => by
    simp [pure, Except.pure] at mapped; subst mapped; cases mem
  | first :: rest, results, mapped, result, mem => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message => simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        cases List.mem_cons.mp mem with
        | inl isFirst => exact ⟨first, by simp, isFirst ▸ firstResult⟩
        | inr inRest =>
          obtain ⟨item, itemMem, itemOk⟩ := mapM_ok_result restResult result inRest
          exact ⟨item, by simp [itemMem], itemOk⟩

/-- A list joined from two that `mapM` maps without error gives the results of each part. -/
theorem mapM_append_ok {α β ε : Type} {f : α → Except ε β} {front back : List α}
    {results : List β} (mapped : (front ++ back).mapM f = .ok results) :
    ∃ first second, front.mapM f = .ok first ∧ back.mapM f = .ok second ∧
      results = first ++ second := by
  simp only [List.mapM_append, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at mapped
  obtain ⟨first, firstOk, second, secondOk, rfl⟩ := mapped
  exact ⟨first, second, firstOk, secondOk, rfl⟩

/-- The fix of a relocation is at the relocation's offset and holds the field `relocField`
writes. -/
theorem relocFix_ok {job : SectionPatch} {reloc : Reloc} {fix : Fix}
    (fixed : relocFix job reloc = .ok fix) :
    fix.offset = reloc.offset ∧
      relocField (job.request reloc) job.opts.positionIndependent = .ok fix.field := by
  simp only [relocFix, bind, Except.bind] at fixed
  split at fixed
  · cases fixed
  · simp only [pure, Except.pure, Except.ok.injEq] at fixed
    subst fixed
    simp_all

/-- The width of the field `relocField` writes. -/
theorem relocField_length {request : FieldRequest} {positionIndependent : Bool}
    {field : List UInt8} (written : relocField request positionIndependent = .ok field) :
    field.length = fieldWidth request.kind := by
  have holds := relocField_holds written
  unfold FieldHolds at holds
  split at holds <;> simp_all [fieldWidth]

/-- Every relocation of a placed section patches a field inside the section, which
`checkObject` checks. This is proof-only evidence. -/
def SectionFits (obj : Object) (placed : Placed) : Prop :=
  ∀ reloc ∈ obj.relocs, reloc.sectionIdx = placed.ref.index →
    reloc.offset + fieldWidth reloc.kind ≤ placed.ref.sec.bytes.length

/-- Every fix of a placed section lies inside the section. -/
theorem sectionFixes_fit {job : SectionPatch} {fixes : List Fix}
    (fits : SectionFits job.obj job.placed) (fixesOk : sectionFixes job = .ok fixes) :
    ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ job.placed.ref.sec.bytes.length := by
  intro fix fixMem
  obtain ⟨source, sourceMem, sourceOk⟩ := mapM_ok_result fixesOk fix fixMem
  have ⟨atOffset, written⟩ := relocFix_ok sourceOk
  simp only [List.mem_filter, decide_eq_true_eq] at sourceMem
  rw [atOffset, relocField_length written]
  exact fits source sourceMem.1 sourceMem.2

/-- The linker gave the placed section `placed` the bytes `bytes`, and every relocation of the
section lies inside it. This is proof-only evidence. -/
structure SectionLinked (ctx : PatchContext) (placed : Placed) (bytes : List UInt8) : Prop where
  /-- `linkedSection` gave the bytes -/
  linked : linkedSection ctx placed = .ok bytes
  /-- every relocation of the section lies inside it -/
  fits : SectionFits (ctx.objects.getD placed.ref.object default) placed

/-- The bytes the linker gives a placed section are the section's patched by its fixes. -/
theorem linkedSection_ok {ctx : PatchContext} {placed : Placed} {bytes : List UInt8}
    (linked : linkedSection ctx placed = .ok bytes) :
    ∃ fixes, sectionFixes (ctx.sectionPatch placed) = .ok fixes ∧
      bytes = patchAll placed.ref.sec.bytes fixes := by
  simp only [linkedSection, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or, pure, Except.pure, Except.ok.injEq] at linked
  obtain ⟨fixes, fixesOk, -, rfl⟩ := linked
  exact ⟨fixes, fixesOk, rfl⟩

/-- The bytes the linker gives for a placed section are as long as the section. -/
theorem linkedSection_length {ctx : PatchContext} {placed : Placed} {bytes : List UInt8}
    (linked : SectionLinked ctx placed bytes) : bytes.length = placed.ref.sec.bytes.length := by
  obtain ⟨fixes, fixesOk, rfl⟩ := linkedSection_ok linked.linked
  exact patchAll_length (sectionFixes_fit linked.fits fixesOk)

/-! ## Segments -/

/-- Sections with their bytes in increasing order of address from `pos`, each starting at or
after the end of the one before. This is proof-only evidence. -/
def Ascending : Nat → List (Placed × List UInt8) → Prop
  | _, [] => True
  | pos, entry :: rest => pos ≤ entry.1.addr ∧ Ascending (entry.1.addr + entry.2.length) rest

/-- Every section of a run in increasing order from `pos` starts at or after `pos`. -/
theorem ascending_le {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) : ∀ entry ∈ entries, pos ≤ entry.1.addr := by
  intro entry mem
  induction entries generalizing pos with
  | nil => cases mem
  | cons first rest ih =>
    simp only [Ascending] at ascending
    cases List.mem_cons.mp mem with
    | inl isFirst => exact isFirst ▸ ascending.1
    | inr inRest => have := ih ascending.2 inRest; omega

/-- In the bytes of a run of sections in increasing order, each section's bytes start at its
address less the run's start. -/
theorem runBytes_slice {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) :
    ∀ entry ∈ entries,
      ((runBytes pos entries).drop (entry.1.addr - pos)).take entry.2.length = entry.2 := by
  intro entry mem
  induction entries generalizing pos with
  | nil => cases mem
  | cons first rest ih =>
    simp only [Ascending] at ascending
    simp only [runBytes]
    have padding : (zeros (first.1.addr - pos)).length = first.1.addr - pos := by simp [zeros]
    cases List.mem_cons.mp mem with
    | inl isFirst =>
      subst isFirst
      rw [List.append_assoc, List.drop_left' padding, List.take_left]
    | inr inRest =>
      -- a later section starts after the end of the first
      have later : first.1.addr + first.2.length ≤ entry.1.addr :=
        ascending_le ascending.2 entry inRest
      have split : entry.1.addr - pos = (zeros (first.1.addr - pos) ++ first.2).length +
          (entry.1.addr - (first.1.addr + first.2.length)) := by
        simp [zeros]
        omega
      rw [split, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih ascending.2 inRest

/-- The bytes of a run of sections in increasing order reach past the end of each section. -/
theorem runBytes_length {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) :
    ∀ entry ∈ entries, entry.1.addr + entry.2.length ≤ pos + (runBytes pos entries).length := by
  intro entry mem
  induction entries generalizing pos with
  | nil => cases mem
  | cons first rest ih =>
    simp only [Ascending] at ascending
    simp only [runBytes, List.length_append, zeros, List.length_replicate]
    rcases List.mem_cons.mp mem with rfl | inRest
    · omega
    · have := ih ascending.2 inRest
      omega

/-- Sections placed by `placeRun`, each with bytes as long as the section, are in increasing
order of address. -/
theorem placeRun_ascending {pos : Nat} {entries : List (Placed × List UInt8)}
    (placedFirst : ∃ refs, entries.map Prod.fst = placeRun pos refs)
    (lengths : ∀ entry ∈ entries, entry.2.length = entry.1.ref.sec.bytes.length) :
    Ascending pos entries := by
  obtain ⟨refs, placedFirst⟩ := placedFirst
  induction refs generalizing pos entries with
  | nil =>
    cases entries with
    | nil => trivial
    | cons _ _ => simp [placeRun] at placedFirst
  | cons ref rest ih =>
    cases entries with
    | nil => simp [placeRun] at placedFirst
    | cons first others =>
      simp only [placeRun, List.map_cons, List.cons.injEq] at placedFirst
      refine ⟨?_, ?_⟩
      · rw [placedFirst.1]
        exact le_alignUp pos ref.sec.align
      · rw [lengths first (by simp), placedFirst.1]
        exact ih (fun entry mem => lengths entry (by simp [mem])) placedFirst.2

/-- Mapping a list without error by a function that pairs each element with its image under `g`
gives the elements in order, each with its image. -/
theorem mapM_pair_ok {α β ε : Type} {g : α → Except ε β} {f : α → Except ε (α × β)}
    (pairs : ∀ item result, f item = .ok result → result.1 = item ∧ g item = .ok result.2) :
    ∀ {items : List α} {results : List (α × β)}, items.mapM f = .ok results →
      results.map Prod.fst = items ∧ ∀ entry ∈ results, g entry.1 = .ok entry.2
  | [], results, mapped => by
    simp [pure, Except.pure] at mapped; subst mapped; simp
  | first :: rest, results, mapped => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message => simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        have ⟨restFirst, restOk⟩ := mapM_pair_ok pairs restResult
        have ⟨isFirst, firstOk⟩ := pairs first value firstResult
        refine ⟨by simp [restFirst, isFirst], ?_⟩
        intro entry mem
        cases List.mem_cons.mp mem with
        | inl isValue => subst isValue; exact isFirst ▸ firstOk
        | inr inRest => exact restOk entry inRest

/-- A run of sections as `layoutRuns` gives it: placed by `placeRun` from the run's start, every
relocation of each section lying inside the section. This is proof-only evidence. -/
structure RunPlaced (objects : List Object) (run : KindRun) : Prop where
  /-- the run's sections are placed one after another from its start -/
  placed : ∃ refs, run.placed = placeRun run.start refs
  /-- every relocation of each section lies inside the section -/
  fits : ∀ placed ∈ run.placed, SectionFits (objects.getD placed.ref.object default) placed

/-- A run of sections with bytes in the file and the segment the linker gave it. This is a mix:
`run` and `segment` are data, the other fields proofs. -/
structure LinkedRun (ctx : PatchContext) where
  /-- the run of sections -/
  run : KindRun
  /-- the segment of the run -/
  segment : Segment
  /-- `runSegment` gave the segment -/
  linked : runSegment ctx run = .ok (some segment)
  /-- the run's sections have bytes in the file -/
  inFile : run.kind ≠ .bss
  /-- the run is placed as `layoutRuns` places it -/
  runPlaced : RunPlaced ctx.objects run

/-- In the segment the linker gives for a run of sections with bytes in the file, which is of the
run's kind, each section of the run holds the bytes the linker gives it, at its address less the
segment's. The proof finds the section's bytes among the run's with `mapM_pair_ok` and in the
segment with `runBytes_slice`. -/
theorem runSegment_slice {ctx : PatchContext} (linkedRun : LinkedRun ctx) {placed : Placed}
    (placedMem : placed ∈ linkedRun.run.placed) :
    linkedRun.segment.kind = linkedRun.run.kind ∧ linkedRun.segment.vaddr ≤ placed.addr ∧
      ∃ bytes, SectionLinked ctx placed bytes ∧
        placed.addr + bytes.length ≤ linkedRun.segment.vaddr + linkedRun.segment.bytes.length ∧
        (linkedRun.segment.bytes.drop (placed.addr - linkedRun.segment.vaddr)).take bytes.length =
          bytes := by
  -- the proof works on the fields themselves
  obtain ⟨run, segment, segmentOk, inFile, runPlaced⟩ := linkedRun
  simp only at placedMem ⊢
  have notEmpty : run.placed.isEmpty = false := by
    cases emptiness : run.placed with
    | nil => rw [emptiness] at placedMem; cases placedMem
    | cons _ _ => rfl
  simp only [runSegment, notEmpty, inFile, Bool.false_eq_true, ite_false, bind, Except.bind]
    at segmentOk
  split at segmentOk
  · cases segmentOk
  · rename_i contents contentsOk
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at segmentOk
    subst segmentOk
    have ⟨inOrder, eachOk⟩ := mapM_pair_ok (g := linkedSection ctx)
      (by
        intro item result itemOk
        cases linked : linkedSection ctx item with
        | error message => simp [linked] at itemOk
        | ok bytes =>
          simp only [linked, pure, Except.pure, Except.ok.injEq] at itemOk
          subst itemOk
          exact ⟨rfl, rfl⟩) contentsOk
    -- the placed section has its bytes among the contents
    obtain ⟨entry, entryMem, isPlaced⟩ : ∃ entry ∈ contents, entry.1 = placed := by
      rw [← inOrder] at placedMem
      simpa using placedMem
    subst isPlaced
    have linked : ∀ other ∈ contents, SectionLinked ctx other.1 other.2 := fun other mem =>
      ⟨eachOk other mem, runPlaced.fits other.1 (inOrder ▸ List.mem_map_of_mem mem)⟩
    obtain ⟨refs, placedRefs⟩ := runPlaced.placed
    have ascending : Ascending run.start contents :=
      placeRun_ascending ⟨refs, inOrder.trans placedRefs⟩
        fun other mem => linkedSection_length (linked other mem)
    exact ⟨rfl, ascending_le ascending entry entryMem, entry.2, linked entry entryMem,
      runBytes_length ascending entry entryMem, runBytes_slice ascending entry entryMem⟩

/-! ## The linked image -/

/-- An object that passes `checkObject` has no relocation with a problem. -/
theorem checkObject_relocs {objName : String} {obj : Object}
    (checked : checkObject objName obj = .ok ()) :
    ∀ reloc ∈ obj.relocs, relocProblem obj reloc = none := by
  intro reloc mem
  unfold checkObject at checked
  split at checked
  · rename_i problems
    have noRelocProblems := (List.append_eq_nil_iff.mp problems).2
    exact List.filterMap_eq_nil_iff.mp noRelocProblems reloc mem
  · cases checked

/-- Objects that pass `checkObjects` have no relocation with a problem. -/
theorem checkObjects_relocs :
    ∀ {position : Nat} {objects : List Object}, checkObjects position objects = .ok () →
      ∀ obj ∈ objects, ∀ reloc ∈ obj.relocs, relocProblem obj reloc = none
  | _, [], _, obj, mem => by cases mem
  | position, first :: rest, checked, obj, mem => by
    simp only [checkObjects, bind, Except.bind] at checked
    split at checked
    · cases checked
    · rename_i firstOk
      cases List.mem_cons.mp mem with
      | inl isFirst => exact isFirst ▸ checkObject_relocs firstOk
      | inr inRest => exact checkObjects_relocs checked obj inRest

/-- A relocation without a problem patches a field inside a section with bytes in the file. -/
theorem relocProblem_none {obj : Object} {reloc : Reloc}
    (noProblem : relocProblem obj reloc = none) :
    reloc.symbol < obj.symbols.length ∧
    ∃ sec, obj.sections[reloc.sectionIdx]? = some sec ∧ sec.kind ≠ .bss ∧
      reloc.offset + fieldWidth reloc.kind ≤ sec.bytes.length := by
  unfold relocProblem at noProblem
  split at noProblem
  · cases noProblem
  · refine ⟨by omega, ?_⟩
    split at noProblem
    · cases noProblem
    · rename_i sec found
      split at noProblem
      · cases noProblem
      · split at noProblem
        · cases noProblem
        · exact ⟨sec, found, by assumption, by omega⟩

/-- A section of `sectionRefs` is the section of its object at its index. -/
theorem mem_sectionRefs {objects : List Object} {ref : SectionRef}
    (mem : ref ∈ sectionRefs objects) :
    ∃ obj, objects[ref.object]? = some obj ∧ obj.sections[ref.index]? = some ref.sec := by
  simp only [sectionRefs, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨⟨obj, object⟩, objMem, ⟨sec, index⟩, secMem, isRef⟩ := mem
  subst isRef
  exact ⟨obj, List.mk_mem_zipIdx_iff_getElem?.mp objMem,
    List.mk_mem_zipIdx_iff_getElem?.mp secMem⟩

/-- A section `placeRun` places is one of the sections it was given. -/
theorem mem_placeRun {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) : placed.ref ∈ refs := by
  induction refs generalizing pos with
  | nil => cases mem
  | cons ref rest ih =>
    simp only [placeRun, List.mem_cons] at mem
    cases mem with
    | inl isFirst => simp [isFirst]
    | inr inRest => exact List.mem_cons_of_mem _ (ih inRest)

/-- A section `placeRun` places is at a multiple of its alignment, when that is not zero. -/
theorem placeRun_aligned {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) (positive : 0 < placed.ref.sec.align) :
    placed.ref.sec.align ∣ placed.addr := by
  induction refs generalizing pos with
  | nil => cases mem
  | cons ref rest ih =>
    simp only [placeRun, List.mem_cons] at mem
    cases mem with
    | inl isFirst => subst isFirst; exact alignUp_dvd _ positive
    | inr inRest => exact ih inRest

/-- Each run `layoutRuns` gives places the sections of its kind from its start. -/
theorem layoutRuns_placed {refs : List SectionRef} {page pos : Nat} {kinds : List SectionKind} :
    ∀ run ∈ layoutRuns refs page pos kinds,
      run.placed = placeRun run.start (refs.filter fun ref => ref.sec.kind = run.kind) := by
  intro run mem
  induction kinds generalizing pos with
  | nil => cases mem
  | cons kind rest ih =>
    simp only [layoutRuns, List.mem_cons] at mem
    cases mem with
    | inl isFirst => subst isFirst; rfl
    | inr inRest => exact ih inRest

/-- Each run of the layout of objects that pass `checkObjects` is placed as `RunPlaced` says, and
its sections are of its kind. -/
theorem layoutRuns_runPlaced {objects : List Object} {page pos : Nat} {kinds : List SectionKind}
    (checked : checkObjects 0 objects = .ok ()) :
    ∀ run ∈ layoutRuns (sectionRefs objects) page pos kinds,
      RunPlaced objects run ∧ ∀ placed ∈ run.placed, placed.ref.sec.kind = run.kind := by
  intro run mem
  have placedEq := layoutRuns_placed run mem
  -- every placed section is a section of its object, of the run's kind
  have source : ∀ placed ∈ run.placed, placed.ref ∈ sectionRefs objects ∧
      placed.ref.sec.kind = run.kind := by
    intro placed placedMem
    rw [placedEq] at placedMem
    have := mem_placeRun placedMem
    simp only [List.mem_filter, decide_eq_true_eq] at this
    exact this
  refine ⟨⟨⟨_, placedEq⟩, ?_⟩, fun placed placedMem => (source placed placedMem).2⟩
  intro placed placedMem reloc relocMem inSection
  obtain ⟨obj, objFound, secFound⟩ := mem_sectionRefs (source placed placedMem).1
  have objIs : objects.getD placed.ref.object default = obj := by simp [objFound]
  rw [objIs] at relocMem
  have objMem : obj ∈ objects := List.mem_of_getElem? objFound
  obtain ⟨_, sec, found, _, fits⟩ :=
    relocProblem_none (checkObjects_relocs checked obj objMem reloc relocMem)
  rw [inSection, secFound] at found
  cases found
  exact fits

/-- A run with sections and bytes in the file gives a segment. -/
theorem runSegment_some {ctx : PatchContext} {run : KindRun} (nonEmpty : run.placed ≠ []) :
    ∀ result, runSegment ctx run = .ok result → ∃ segment, result = some segment := by
  intro result segmentOk
  have notEmpty : run.placed.isEmpty = false := by
    cases emptiness : run.placed with
    | nil => exact absurd emptiness nonEmpty
    | cons _ _ => rfl
  simp only [runSegment, notEmpty, Bool.false_eq_true, ite_false, bind, Except.bind] at segmentOk
  split at segmentOk
  · simp only [pure, Except.pure, Except.ok.injEq] at segmentOk
    exact ⟨_, segmentOk.symm⟩
  · split at segmentOk
    · cases segmentOk
    · simp only [pure, Except.pure, Except.ok.injEq] at segmentOk
      exact ⟨_, segmentOk.symm⟩

/-- One successful link: the objects, the options, and the image `link` gave. This is a mix:
the first three fields are data, `ok` a proof. -/
structure Linked where
  /-- the linked objects, in order -/
  objects : List Object
  /-- what the linker was asked to produce -/
  opts : LinkOptions
  /-- the image the linker gave -/
  image : Image
  /-- `link` gave the image -/
  ok : link objects opts = .ok image

/-- The `k`-th result of a list that `mapM` maps without error is the image of the `k`-th
element. -/
theorem mapM_ok_getElem? {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results →
      ∀ {index : Nat} {item : α}, items[index]? = some item →
        ∃ result, results[index]? = some result ∧ f item = .ok result
  | [], _, _, _, _, found => by cases found
  | first :: rest, results, mapped, index, item, found => by
    simp only [List.mapM_cons] at mapped
    cases firstResult : f first with
    | error message => simp [firstResult, bind, Except.bind] at mapped
    | ok value =>
      cases restResult : rest.mapM f with
      | error message => simp [firstResult, restResult, bind, Except.bind] at mapped
      | ok values =>
        simp [firstResult, restResult, bind, Except.bind, pure, Except.pure] at mapped
        subst mapped
        cases index with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨value, rfl, firstResult⟩
        | succ index =>
          simp only [List.getElem?_cons_succ] at found ⊢
          exact mapM_ok_getElem? restResult found

/-- What `link` does when it succeeds: the objects pass their checks, their symbols resolve, each
run of the layout gives a segment or none, and the image is the segments with the address of the
entry symbol's export. -/
theorem link_ok (linked : Linked) :
    checkObjects 0 linked.objects = .ok () ∧ ∃ resolution,
      resolve (imageLayout linked.objects linked.opts) 0 linked.opts.cExports linked.objects =
        .ok resolution ∧ ∃ segments,
        (imageLayout linked.objects linked.opts).mapM
            (runSegment ⟨linked.opts, linked.objects, resolution⟩) = .ok segments ∧
          ∃ ex,
            resolution.exports.find? (fun ex => decide (ex.name = linked.opts.entry)) = some ex ∧
              linked.image.segments = segments.filterMap id ∧ linked.image.entry = ex.addr ∧
              linked.image.positionIndependent = linked.opts.positionIndependent ∧
              linked.image.imports = [] := by
  obtain ⟨objects, opts, image, linkedOk⟩ := linked
  simp only [link, bind, Except.bind] at linkedOk
  split at linkedOk; · cases linkedOk
  rename_i checked
  split at linkedOk; · cases linkedOk
  rename_i resolution resolved
  split at linkedOk; · cases linkedOk
  rename_i segments segmentsOk
  split at linkedOk; · cases linkedOk
  rename_i ex exFound
  split at linkedOk; · cases linkedOk
  simp only [pure, Except.pure, Except.ok.injEq] at linkedOk
  subst linkedOk
  exact ⟨checked, resolution, resolved, segments, segmentsOk, ex, exFound, rfl, rfl, rfl, rfl⟩

/-- **The image `link` gives holds the bytes the linker gives each placed section** with bytes in
the file: a segment of the section's kind holds them at the section's address. The bytes are the
section's patched by the fixes of the resolution `link` makes. The proof follows `link`:
`layoutRuns_runPlaced` places the section's run, which gives a segment, and `runSegment_slice`
finds the bytes in it. -/
theorem link_section (linked : Linked) {run : KindRun}
    (runMem : run ∈ imageLayout linked.objects linked.opts) (inFile : run.kind ≠ .bss)
    {placed : Placed} (placedMem : placed ∈ run.placed) :
    ∃ resolution,
      resolve (imageLayout linked.objects linked.opts) 0 linked.opts.cExports linked.objects =
        .ok resolution ∧ ∃ segment ∈ linked.image.segments, segment.kind = run.kind ∧
        segment.vaddr ≤ placed.addr ∧ ∃ bytes,
          SectionLinked ⟨linked.opts, linked.objects, resolution⟩ placed bytes ∧
          placed.addr + bytes.length ≤ segment.vaddr + segment.bytes.length ∧
          (segment.bytes.drop (placed.addr - segment.vaddr)).take bytes.length = bytes := by
  obtain ⟨checked, resolution, resolved, segments, segmentsOk, ex, -, imageIs, -⟩ :=
    link_ok linked
  refine ⟨resolution, resolved, ?_⟩
  obtain ⟨runPlaced, -⟩ := layoutRuns_runPlaced checked run runMem
  obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem segmentsOk run runMem
  obtain ⟨segment, rfl⟩ := runSegment_some (List.ne_nil_of_mem placedMem) result resultOk
  obtain ⟨kind, below, slice⟩ :=
    runSegment_slice ⟨run, segment, resultOk, inFile, runPlaced⟩ placedMem
  exact ⟨segment, by rw [imageIs]; exact List.mem_filterMap.mpr ⟨_, resultMem, rfl⟩, kind,
    below, slice⟩

/-! ## Symbol resolution -/

/-- The exports a resolution ends with extend those it starts from. -/
theorem resolve_exports {runs : List KindRun} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      resolve runs object exports rest = .ok resolution →
        ∃ more, resolution.exports = exports ++ more
  | [], _, exports, resolution, resolved => by
    simp only [resolve, pure, Except.pure, Except.ok.injEq] at resolved
    exact ⟨[], by rw [← resolved]; simp⟩
  | first :: rest, object, exports, resolution, resolved => by
    simp only [resolve, bind, Except.bind] at resolved
    split at resolved; · cases resolved
    split at resolved; · cases resolved
    split at resolved; · cases resolved
    rename_i later laterOk
    simp only [pure, Except.pure, Except.ok.injEq] at resolved
    obtain ⟨more, grown⟩ := resolve_exports laterOk
    exact ⟨_, by rw [← resolved, grown, List.append_assoc]⟩

/-- A loop that throws at each element that fails a check, and succeeds, meets no such element. -/
theorem forIn_check_ok {α : Type} {items : List α} {fails : α → Bool} {message : α → String}
    {done : PUnit.{1}}
    (ok : (forIn items PUnit.unit.{1} fun item _ =>
        if fails item = true then
          match (throw (message item) : Except String PUnit.{1}) with
          | Except.error err => Except.error err
          | Except.ok _ => pure (ForInStep.yield PUnit.unit.{1})
        else pure (ForInStep.yield PUnit.unit.{1}) : Except String PUnit.{1}) = .ok done) :
    ∀ item ∈ items, fails item = false := by
  induction items with
  | nil => intro _ member; cases member
  | cons first rest ih =>
    intro item member
    simp only [List.forIn_cons] at ok
    cases firstFails : fails first
    · simp only [firstFails, Bool.false_eq_true, ite_false, pure, Except.pure] at ok
      rcases List.mem_cons.mp member with rfl | inRest
      · exact firstFails
      · exact ih ok item inRest
    · simp [firstFails, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok

/-- Two elements of a list of at most one element are the same. -/
theorem eq_of_length_le_one {α : Type} {items : List α} {a b : α} (short : items.length ≤ 1)
    (aIn : a ∈ items) (bIn : b ∈ items) : a = b := by
  match items, short, aIn, bIn with
  | [_], _, aIn, bIn => simp_all
  | _ :: _ :: _, short, _, _ => simp at short

/-- **The address `resolve` gives a global symbol or an import is that of the export of its
name** among the exports the resolution ends with. An import's address is that of the first
export of its name before its object, which stays first. A global symbol its object defines is
exported, and the resolution refuses a second export of its name, so its export is the first. -/
theorem resolve_find {runs : List KindRun} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      resolve runs object exports rest = .ok resolution →
      ∀ {position : Nat} {obj : Object}, rest[position]? = some obj →
        ∀ {index : Nat} {sym : Symbol}, obj.symbols[index]? = some sym → sym.global = true →
          ∃ ex, resolution.exports.find? (fun ex => decide (ex.name = sym.name)) = some ex ∧
            (resolution.addrs.getD position []).getD index 0 = ex.addr ∧
            ∀ place, sym.def? = some place → ∃ base,
              sectionAddress runs (object + position) place.1 = some base ∧ ex.addr = base + place.2
  | [], _, _, _, _, _, _, found, _, _, _, _ => by cases found
  | first :: rest, object, exports, resolution, resolved, position, obj, found, index, sym,
      symFound, global => by
    have whole := resolve_exports resolved
    simp only [resolve, bind, Except.bind] at resolved
    split at resolved; · cases resolved
    rename_i addrs addrsOk
    split at resolved; · cases resolved
    rename_i checked
    split at resolved; · cases resolved
    rename_i later laterOk
    simp only [pure, Except.pure, Except.ok.injEq] at resolved
    subst resolved
    cases position with
    | succ position =>
      rw [show object + (position + 1) = object + 1 + position by omega]
      exact resolve_find laterOk (by simpa using found) symFound global
    | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    obtain ⟨more, grown⟩ := resolve_exports laterOk
    obtain ⟨addr, addrFound, addrOk⟩ := mapM_ok_getElem? addrsOk symFound
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, addrFound]
    rw [grown, List.append_assoc, List.find?_append]
    unfold symbolAddress at addrOk
    split at addrOk
    · -- a symbol the object defines is its only export of its name, and no earlier one has it
      rename_i place defined
      split at addrOk
      · rename_i base baseIs
        simp only [pure, Except.pure, Except.ok.injEq] at addrOk
        have mine : (⟨sym.name, addr⟩ : Export) ∈ exportsOf first addrs := by
          simp only [exportsOf, List.mem_map, List.mem_filter]
          exact ⟨(sym, addr), ⟨List.mem_iff_getElem?.mpr ⟨index, by
            rw [List.getElem?_zip_eq_some]; exact ⟨symFound, addrFound⟩⟩,
            by simp [global, defined]⟩, rfl⟩
        have unique := forIn_check_ok checked _ mine
        simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_false_iff_not,
          Nat.not_lt] at unique
        rw [List.find?_eq_none.mpr (fun ex member => by simpa using unique.1 ex member)]
        simp only [Option.none_or, List.find?_append]
        obtain ⟨found, foundMem, foundName⟩ : ∃ ex ∈ exportsOf first addrs,
            (exportsOf first addrs).find? (fun ex => decide (ex.name = sym.name)) = some ex := by
          cases findIt : (exportsOf first addrs).find? (fun ex => decide (ex.name = sym.name)) with
          | none => simpa using List.find?_eq_none.mp findIt _ mine
          | some ex => exact ⟨ex, List.mem_of_find?_eq_some findIt, rfl⟩
        rw [foundName]
        have same : found = ⟨sym.name, addr⟩ := eq_of_length_le_one unique.2
          (List.mem_filter.mpr ⟨foundMem, by simpa using List.find?_some foundName⟩)
          (List.mem_filter.mpr ⟨mine, by simp⟩)
        refine ⟨found, rfl, by rw [same], fun place' defined' => ⟨base, ?_, ?_⟩⟩ <;>
          simp_all
      · cases addrOk
    · -- an import's address is that of the first export of its name before the object
      split at addrOk
      · rename_i ex exFound
        simp only [pure, Except.pure, Except.ok.injEq] at addrOk
        exact ⟨ex, by simp [exFound], addrOk.symm, by simp_all⟩
      · cases addrOk

/-- The image `link` gives is for the machine it links for. -/
theorem link_machine {objects : List Object} {opts : LinkOptions} {image : Image}
    (links : link objects opts = .ok image) : image.machine = opts.machine := by
  unfold link at links
  simp only [Bytes.bind_eq_ok] at links
  obtain ⟨_, -, _, -, _, -, ended⟩ := links
  split at ended
  · simp [throw, throwThe, MonadExceptOf.throw] at ended
  · split at ended
    · simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ended
    · simp only [pure, Except.pure, Except.ok.injEq] at ended
      rw [← ended]

/-! ## Linking imports -/

/-- Every section `placeRun` places sits at or past the starting position `pos`. -/
theorem placeRun_le {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) : pos ≤ placed.addr := by
  induction refs generalizing pos with
  | nil => cases mem
  | cons ref rest ih =>
    simp only [placeRun, List.mem_cons] at mem
    have aligned : pos ≤ alignUp pos ref.sec.align := le_alignUp pos ref.sec.align
    rcases mem with rfl | inRest
    · exact aligned
    · have later : alignUp pos ref.sec.align + ref.sec.bytes.length ≤ placed.addr := ih inRest
      omega

/-- The section references of `head :: tail` place `head`'s sections at object index 0 before
`tail`'s sections shifted by one object index. -/
theorem sectionRefs_cons (head : Object) (tail : List Object) :
    sectionRefs (head :: tail) =
      (head.sections.zipIdx.map fun entry =>
        { object := 0, index := entry.2, sec := entry.1 }) ++
        (sectionRefs tail).map fun ref => { ref with object := ref.object + 1 } := by
  simp only [sectionRefs, List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ,
    List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

/-- A symbol defined by an object receives from `resolve` its section's address plus its offset.
The proof recurses along the object list until reaching `position` and reads the symbol's address
from `mapM_ok_getElem?`. -/
theorem resolve_def_addr {runs : List KindRun} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      resolve runs object exports rest = .ok resolution →
      ∀ {position : Nat} {obj : Object}, rest[position]? = some obj →
        ∀ {index : Nat} {sym : Symbol} {place : Nat × Nat},
          obj.symbols[index]? = some sym → sym.def? = some place →
            ∃ base, sectionAddress runs (object + position) place.1 = some base ∧
              (resolution.addrs.getD position []).getD index 0 = base + place.2
  | [], _, _, _, _, _, _, found, _, _, _, _, _ => by cases found
  | first :: rest, object, exports, resolution, resolved, position, obj, found, index, sym, place,
      symFound, defined => by
    simp only [resolve, bind, Except.bind] at resolved
    split at resolved; · cases resolved
    rename_i addrs addrsOk
    split at resolved; · cases resolved
    split at resolved; · cases resolved
    rename_i later laterOk
    simp only [pure, Except.pure, Except.ok.injEq] at resolved
    subst resolved
    cases position with
    | succ position =>
      rw [show object + (position + 1) = object + 1 + position by omega]
      exact resolve_def_addr laterOk (by simpa using found) symFound defined
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      obtain ⟨addr, addrFound, addrOk⟩ := mapM_ok_getElem? addrsOk symFound
      simp only [symbolAddress, defined] at addrOk
      split at addrOk
      · rename_i base baseIs
        simp only [pure, Except.pure, Except.ok.injEq] at addrOk
        exact ⟨base, by simpa using baseIs, by
          simp [List.getD_eq_getElem?_getD, addrFound, addrOk]⟩
      · cases addrOk

/-- Every thunk returned by `thunkOf` contains at least one byte. -/
theorem thunkOf_bytes_pos {machine : Machine} {thunk : Thunk}
    (found : thunkOf machine = some thunk) : 0 < thunk.bytes.length := by
  cases machine <;> simp only [thunkOf, Option.some.injEq, reduceCtorEq] at found <;>
    subst found <;> decide

/-- What `linkImports` produces when `opts.imports` is not empty, for the machine's thunk `thunk`,
the base image `baseImage`, the symbol resolution `resolution`, the section layout `runs`, the
thunk block base `code` and the slot table base `slots`. This is proof-only evidence. -/
structure LinkedImports (objects : List Object) (opts : LinkOptions) (image : Image)
    (thunk : Thunk) (baseImage : Image) (resolution : Resolution) (runs : List KindRun)
    (code slots : Nat) : Prop where
  /-- the target machine provides the thunk -/
  thunkIs : thunkOf opts.machine = some thunk
  /-- the thunk has at least one byte -/
  thunkPos : 0 < thunk.bytes.length
  /-- the section layout of the thunks object, the runtime objects and `objects` -/
  runsIs : runs =
    imageLayout (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) opts
  /-- linking the thunks object before `opts.prelude ++ objects` produces `baseImage` -/
  baseOk : link (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) opts =
    .ok baseImage
  /-- symbol resolution succeeds on the combined objects with `resolution` -/
  resolved : resolve runs 0 opts.cExports
      (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) = .ok resolution
  /-- the thunks sit in object 0, section 0 at `code` -/
  codeAt : sectionAddress runs 0 0 = some code
  /-- the import slots sit in object 0, section 1 at `slots` -/
  slotsAt : sectionAddress runs 0 1 = some slots
  /-- the image keeps the segments of `baseImage` -/
  segments : image.segments = baseImage.segments
  /-- the image keeps the entry address of `baseImage` -/
  entry : image.entry = baseImage.entry
  /-- the image keeps the position-independence flag of `baseImage` -/
  positionIndependent : image.positionIndependent = baseImage.positionIndependent
  /-- the image keeps the machine of `baseImage` -/
  machine : image.machine = baseImage.machine
  /-- the image imports equal the zipped thunk and slot entries -/
  importsEq : image.imports = opts.imports.zipIdx.map fun (imp, i) =>
    { library := imp.library, symbol := imp.symbol, thunk := code + i * thunk.bytes.length,
      slot := slots + 8 * i }
  /-- the image holds one `ImageImport` per entry of `opts.imports` -/
  importsLength : image.imports.length = opts.imports.length
  /-- each import holds its library, symbol, thunk and slot, and `resolve` exports its symbol at
  its thunk from object 0, section 0 -/
  importEach : ∀ i (inImg : i < image.imports.length) (inOpts : i < opts.imports.length),
    let imp := image.imports[i]
    imp.library = opts.imports[i].library ∧
      imp.symbol = opts.imports[i].symbol ∧
      imp.thunk = code + i * thunk.bytes.length ∧
      imp.slot = slots + 8 * i ∧
      (importObject opts.machine thunk opts.imports).symbols[i]? = some
        { name := imp.symbol, def? := some (0, i * thunk.bytes.length), global := true,
          size := thunk.bytes.length } ∧
      ∃ ex, resolution.exports.find? (fun ex => decide (ex.name = imp.symbol)) = some ex ∧
        ex.addr = imp.thunk ∧ (resolution.addrs.getD 0 []).getD i 0 = imp.thunk
  /-- every `.text` section of `opts.prelude ++ objects` sits at or past the end of the thunks -/
  textSectionAbove : ∀ {position : Nat} {obj : Object} {secIdx : Nat} {sec : Section}
      {addr : Nat},
    (opts.prelude ++ objects)[position]? = some obj →
    obj.sections[secIdx]? = some sec → sec.kind = .text →
    sectionAddress runs (position + 1) secIdx = some addr →
    code + opts.imports.length * thunk.bytes.length ≤ addr
  /-- every symbol of `opts.prelude ++ objects` defined in a `.text` section sits at or past the
  end of the thunks -/
  textSymbolAbove : ∀ {position : Nat} {obj : Object} {symIdx : Nat} {sym : Symbol}
      {secIdx offset : Nat} {sec : Section},
    (opts.prelude ++ objects)[position]? = some obj →
    obj.symbols[symIdx]? = some sym → sym.def? = some (secIdx, offset) →
    obj.sections[secIdx]? = some sec → sec.kind = .text →
    code + opts.imports.length * thunk.bytes.length ≤
      (resolution.addrs.getD (position + 1) []).getD symIdx 0 ∧
      (sym.global = true → ∃ ex,
        resolution.exports.find? (fun ex => decide (ex.name = sym.name)) = some ex ∧
          ex.addr = (resolution.addrs.getD (position + 1) []).getD symIdx 0)

/-- The flattened concatenation of `n` copies of `bytes` has length `n * bytes.length`. -/
private theorem length_flatten_replicate {α : Type} (n : Nat) (bytes : List α) :
    (List.replicate n bytes).flatten.length = n * bytes.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate, ih, Nat.succ_mul]; omega

/-- Each import thunk lies strictly below the end of the thunk block, so no `.text` section or
symbol of `opts.prelude ++ objects` can collide with it. -/
theorem LinkedImports.thunk_lt {objects : List Object} {opts : LinkOptions} {image : Image}
    {thunk : Thunk} {baseImage : Image} {resolution : Resolution} {runs : List KindRun}
    {code slots : Nat}
    (linked : LinkedImports objects opts image thunk baseImage resolution runs code slots)
    {i : Nat} (inImg : i < image.imports.length) :
    image.imports[i].thunk + thunk.bytes.length ≤ code + opts.imports.length * thunk.bytes.length ∧
      image.imports[i].thunk < code + opts.imports.length * thunk.bytes.length := by
  have inOpts : i < opts.imports.length := linked.importsLength ▸ inImg
  have atIndex := (linked.importEach i inImg inOpts).2.2.1
  have pos : 0 < thunk.bytes.length := linked.thunkPos
  have bound : (i + 1) * thunk.bytes.length ≤ opts.imports.length * thunk.bytes.length :=
    Nat.mul_le_mul_right _ inOpts
  rw [atIndex]
  rw [Nat.succ_mul] at bound
  omega

/-- Every `.text` section of `rest` in `thunks :: rest` is placed at or past the end of the
thunks in section 0 of `thunks`. The proof unfolds the `.text` run of `imageLayout` and applies
`placeRun_le` to the tail after section `(0, 0)`. -/
private theorem thunks_text_section_above {rest : List Object} {opts : LinkOptions}
    {thunk : Thunk} {imports : List DynImport} {code : Nat}
    (codeAt : sectionAddress (imageLayout (importObject opts.machine thunk imports :: rest) opts)
      0 0 = some code) :
    ∀ {position : Nat} {obj : Object} {secIdx : Nat} {sec : Section} {addr : Nat},
      rest[position]? = some obj → obj.sections[secIdx]? = some sec → sec.kind = .text →
      sectionAddress (imageLayout (importObject opts.machine thunk imports :: rest) opts)
        (position + 1) secIdx = some addr →
      code + imports.length * thunk.bytes.length ≤ addr := by
  let textStart : Nat := alignUp opts.base opts.pageSize
  let textSec : Section :=
    { name := ".text", kind := .text, align := 8,
      bytes := (List.replicate imports.length thunk.bytes).flatten }
  let tailRefs : List SectionRef :=
    ((sectionRefs rest).filter fun ref => ref.sec.kind = .text).map fun ref =>
      { ref with object := ref.object + 1 }
  let textCode : Nat := alignUp textStart 8
  have textRefs : (sectionRefs (importObject opts.machine thunk imports :: rest)).filter
      (fun ref => ref.sec.kind = .text) =
      { object := 0, index := 0, sec := textSec } :: tailRefs := by
    simp only [sectionRefs_cons, importObject, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, List.filter_cons, List.filter_map, textSec]
    rfl
  let textPlaced : List Placed :=
    { ref := { object := 0, index := 0, sec := textSec }, addr := textCode } ::
      placeRun (textCode + imports.length * thunk.bytes.length) tailRefs
  let textRun : KindRun :=
    { kind := .text, start := textStart, placed := textPlaced, stop := runEnd textStart textPlaced }
  have runsEq : imageLayout (importObject opts.machine thunk imports :: rest) opts =
      textRun :: layoutRuns (sectionRefs (importObject opts.machine thunk imports :: rest))
        opts.pageSize textRun.stop [.rodata, .data, .bss] := by
    simp only [imageLayout, kindOrder, layoutRuns, textRefs, placeRun, textRun, textPlaced,
      textStart, textCode]
    rw [show textSec.bytes.length = imports.length * thunk.bytes.length from
      length_flatten_replicate imports.length thunk.bytes]
  -- `sectionAddress runs 0 0` hits the head of `textRun.placed`, fixing `code = textCode`
  have codeEq : code = textCode := by
    have found : sectionAddress (imageLayout (importObject opts.machine thunk imports :: rest) opts)
        0 0 = some textCode := by
      simp [sectionAddress, runsEq, textRun, textPlaced]
    rw [found] at codeAt
    exact (Option.some.inj codeAt).symm
  intro position obj secIdx sec addr objAt secAt isText addrAt
  simp only [sectionAddress, Option.map_eq_some_iff] at addrAt
  obtain ⟨placed, placedFound, rfl⟩ := addrAt
  have placedMem := List.mem_of_find?_eq_some placedFound
  have placedProps := List.find?_some placedFound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at placedProps
  -- `placed` cannot lie in `.rodata`, `.data`, or `.bss`, because its section is `.text`
  have inTextRun : placed ∈ textPlaced := by
    rw [runsEq, List.flatMap_cons, List.mem_append] at placedMem
    rcases placedMem with inText | inOther
    · exact inText
    · obtain ⟨run, runMem, inRun⟩ := List.mem_flatMap.mp inOther
      have kindNotText : run.kind ≠ .text := by
        simp only [layoutRuns, List.mem_cons, List.not_mem_nil, or_false] at runMem
        rcases runMem with h | h | h <;> simp [h]
      have refIn := mem_placeRun ((layoutRuns_placed run runMem) ▸ inRun)
      simp only [List.mem_filter, decide_eq_true_eq] at refIn
      obtain ⟨obj', obj'At, sec'At⟩ := mem_sectionRefs refIn.1
      rw [placedProps.1, show (importObject opts.machine thunk imports :: rest)[position + 1]? =
          rest[position]? from rfl, objAt] at obj'At
      cases obj'At
      rw [placedProps.2, secAt] at sec'At
      cases sec'At
      exact absurd (refIn.2.symm.trans isText) kindNotText
  rcases List.mem_cons.mp inTextRun with isHead | inTail
  · have : placed.ref.object = 0 := by rw [isHead]
    omega
  · rw [codeEq]; exact placeRun_le inTail

/-- When `opts.imports` is empty, `linkImports` is `link (opts.prelude ++ objects) opts` and
produces an image with no imports. -/
theorem linkImports_empty {objects : List Object} {opts : LinkOptions} {image : Image}
    (empty : opts.imports = []) (links : linkImports objects opts = .ok image) :
    link (opts.prelude ++ objects) opts = .ok image ∧ image.imports = [] := by
  have isEmpty : opts.imports.isEmpty = true := by simp [empty]
  simp only [linkImports, isEmpty, ite_true] at links
  obtain ⟨-, -, -, -, -, -, -, -, -, -, noImports⟩ :=
    link_ok ⟨opts.prelude ++ objects, opts, image, links⟩
  exact ⟨links, noImports⟩

/-- When `opts.imports` is not empty, `linkImports` links `importObject opts.machine thunk opts.imports`
before `opts.prelude ++ objects`, keeps its segments, entry and position independence, maps each
import to its exported thunk at object 0, section 0, and places every `.text` section and symbol of
`opts.prelude ++ objects` at or past the end of the thunks. -/
theorem linkImports_nonempty {objects : List Object} {opts : LinkOptions} {image : Image}
    (nonempty : opts.imports ≠ []) (links : linkImports objects opts = .ok image) :
    ∃ thunk baseImage resolution runs code slots,
      LinkedImports objects opts image thunk baseImage resolution runs code slots := by
  have notEmpty : opts.imports.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
  unfold linkImports at links
  simp only [notEmpty, Bool.false_eq_true, ite_false] at links
  rcases hThunk : thunkOf opts.machine with _ | thunk
  · simp [hThunk, throw, throwThe, MonadExceptOf.throw] at links
  rw [hThunk] at links
  simp only [bind, Except.bind] at links
  rcases hBase : link (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) opts with
    err | baseImage
  · rw [hBase] at links; cases links
  rw [hBase] at links
  dsimp only at links
  let thunks : Object := importObject opts.machine thunk opts.imports
  let runs : List KindRun := imageLayout (thunks :: opts.prelude ++ objects) opts
  rcases hCode : sectionAddress runs 0 0 with _ | code
  · simp only [runs, thunks] at hCode; rw [hCode] at links; cases links
  simp only [runs, thunks] at hCode
  rw [hCode] at links
  rcases hSlots : sectionAddress runs 0 1 with _ | slots
  · simp only [runs, thunks] at hSlots; rw [hSlots] at links; cases links
  simp only [runs, thunks] at hSlots
  rw [hSlots] at links
  simp only [pure, Except.pure, Except.ok.injEq] at links
  subst links
  obtain ⟨_, resolution, resolved, -, -, -, -, -, -, -, -⟩ :=
    link_ok ⟨thunks :: opts.prelude ++ objects, opts, baseImage, hBase⟩
  refine ⟨thunk, baseImage, resolution, runs, code, slots,
    { thunkIs := hThunk, thunkPos := thunkOf_bytes_pos hThunk, runsIs := rfl, baseOk := hBase,
      resolved, codeAt := hCode, slotsAt := hSlots, segments := rfl, entry := rfl,
      positionIndependent := rfl, machine := rfl, importsEq := rfl, importsLength := by simp,
      importEach := fun i inImg inOpts => ?_,
      textSectionAbove := fun objAt secAt isText addrAt =>
        thunks_text_section_above hCode objAt secAt isText addrAt,
      textSymbolAbove := fun objAt symAt defined secAt isText => ?_ }⟩
  · have symFound : thunks.symbols[i]? = some
        { name := opts.imports[i].symbol, def? := some (0, i * thunk.bytes.length),
          global := true, size := thunk.bytes.length } := by
      simp only [thunks, importObject]
      rw [List.getElem?_append_left (by simp; exact inOpts), List.getElem?_map,
        List.getElem?_zipIdx, List.getElem?_eq_getElem inOpts]
      simp
    obtain ⟨ex, exFound, addrEq, defAddr⟩ := resolve_find resolved (position := 0) rfl symFound rfl
    obtain ⟨base, baseAt, exEq⟩ := defAddr (0, i * thunk.bytes.length) rfl
    rw [Nat.zero_add, hCode] at baseAt; cases baseAt
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact ⟨trivial, trivial, trivial, trivial, symFound, ex, exFound, exEq, addrEq.trans exEq⟩
  · have objAtAll : (thunks :: opts.prelude ++ objects)[_ + 1]? = some _ := objAt
    obtain ⟨addr, addrAt, addrEq⟩ :=
      resolve_def_addr resolved (position := _ + 1) objAtAll symAt defined
    rw [Nat.zero_add] at addrAt
    have secAboveAddr := thunks_text_section_above hCode objAt secAt isText addrAt
    refine ⟨by rw [addrEq]; omega, fun global => ?_⟩
    obtain ⟨ex, exFound, exAddr, -⟩ :=
      resolve_find resolved (position := _ + 1) objAtAll symAt global
    exact ⟨ex, exFound, exAddr.symm⟩

/-- Characterizes every successful `linkImports objects opts = .ok image`, covering both the
import-free case (`link (opts.prelude ++ objects) opts = .ok image`) and the nonempty-import case
(`LinkedImports`). -/
theorem linkImports_ok {objects : List Object} {opts : LinkOptions} {image : Image}
    (links : linkImports objects opts = .ok image) :
    (opts.imports = [] ∧ link (opts.prelude ++ objects) opts = .ok image ∧ image.imports = []) ∨
      (opts.imports ≠ [] ∧ ∃ thunk baseImage resolution runs code slots,
        LinkedImports objects opts image thunk baseImage resolution runs code slots) := by
  by_cases empty : opts.imports = []
  · exact Or.inl ⟨empty, linkImports_empty empty links⟩
  · exact Or.inr ⟨empty, linkImports_nonempty empty links⟩

end Millipede.Linker
