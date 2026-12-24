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

namespace Millipede.Linker

open Millipede.Obj Millipede.Bytes

/-- A 32-bit field read as a signed number. -/
@[expose] public def signed32 (value : Nat) : Int :=
  if value < 2 ^ 31 then value else (value : Int) - 2 ^ 32

/-- The signed number a 26-bit two's complement field holds. -/
def signed26 (value : Nat) : Int :=
  if value < 2 ^ 25 then value else (value : Int) - 2 ^ 26

/-- The offset the J-type immediate of a RISC-V `jal` word holds, read from the upper 20 bits as
`jalImmBits` places it and sign-extended from 21 bits. -/
def jalOffset (word : Nat) : Int :=
  let imm : Nat :=
    word / 2 ^ 31 % 2 * 2 ^ 20 + word / 2 ^ 21 % 2 ^ 10 * 2 + word / 2 ^ 20 % 2 * 2 ^ 11 +
      word / 2 ^ 12 % 2 ^ 8 * 2 ^ 12
  if imm < 2 ^ 20 then imm else (imm : Int) - 2 ^ 21

private theorem jal_pack {top mid eleven lowBits : Nat} (ha : top < 2) (hb : mid < 256)
    (hc : eleven < 2) (hd : lowBits < 1024) :
    let w := 0x0EF + (top * 2147483648 + lowBits * 2097152 + eleven * 1048576 + mid * 4096)
    w % 4294967296 = w ∧
      w / 2147483648 % 2 = top ∧
      w / 2097152 % 1024 = lowBits ∧
      w / 1048576 % 2 = eleven ∧ w / 4096 % 256 = mid ∧ w % 4096 = 0x0EF := by
  omega

theorem jal_word_reads {value : Int} (even : value % 2 = 0) (low : -2 ^ 20 ≤ value)
    (high : value < 2 ^ 20) :
    (0x0EF + jalImmBits (value % 2 ^ 21).toNat) % 256 ^ 4 % 2 ^ 12 = 0x0EF ∧
      jalOffset ((0x0EF + jalImmBits (value % 2 ^ 21).toNat) % 256 ^ 4) = value := by
  unfold jalImmBits jalOffset
  obtain ⟨p20i, p21i, p31, p21, p20, p12, p11, p10, p8, p4⟩ :
    (2 : Int) ^ 20 = 1048576 ∧
      (2 : Int) ^ 21 = 2097152 ∧
      (2 : Nat) ^ 31 = 2147483648 ∧
      (2 : Nat) ^ 21 = 2097152 ∧
      (2 : Nat) ^ 20 = 1048576 ∧
      (2 : Nat) ^ 12 = 4096 ∧
      (2 : Nat) ^ 11 = 2048 ∧
      (2 : Nat) ^ 10 = 1024 ∧ (2 : Nat) ^ 8 = 256 ∧ (256 : Nat) ^ 4 = 4294967296 :=
    by decide
  rw [p20i] at low high; rw [p21i, p4, p12, p31, p21, p20, p10, p8, p11]
  clear p20i p21i p31 p21 p20 p12 p11 p10 p8 p4
  generalize hImm : (value % 2097152).toNat = imm
  have immValue : value = if imm < 1048576 then (imm : Int) else (imm : Int) - 2097152 := by
    split <;> omega
  have immEven : imm % 2 = 0 := by omega
  have immLt : imm < 2097152 := by omega
  clear even low high hImm
  generalize hTop : imm / 1048576 % 2 = top; generalize hMid : imm / 4096 % 256 = mid
  generalize hEleven : imm / 2048 % 2 = eleven; generalize hLow : imm / 2 % 1024 = lowBits
  have split : imm = top * 1048576 + mid * 4096 + eleven * 2048 + lowBits * 2 := by
    clear immValue; omega
  obtain ⟨wMod, f31, f21, f20, f12, f0⟩ :=
    jal_pack (hTop ▸ Nat.mod_lt _ (by decide)) (hMid ▸ Nat.mod_lt _ (by decide))
      (hEleven ▸ Nat.mod_lt _ (by decide)) (hLow ▸ Nat.mod_lt _ (by decide))
  refine ⟨by rw [wMod, f0], ?_⟩
  simp only [wMod, f31, f21, f20, f12]
  clear wMod f31 f21 f20 f12 f0 hTop hMid hEleven hLow immEven immLt
  rw [immValue, split]; split <;> split <;> omega

/-- What a relocation's field holds once it is patched, for `request`: a relative field holds, as
a signed 32-bit number, the target's address plus the addend less the field's address, and an
absolute field holds the target's address plus the addend. -/
def FieldHolds (request : FieldRequest) (field : List UInt8) : Prop :=
  match request.kind with
  | .pc32 =>
    field.length = 4 ∧ signed32 (leValue field) = request.target + request.addend - request.place
  | .abs32 => field.length = 4 ∧ (leValue field : Int) = request.target + request.addend
  | .abs64 => field.length = 8 ∧ (leValue field : Int) = request.target + request.addend
  | .call26 =>
    field.length = 4 ∧
      leValue field / 2 ^ 26 = call26Opcode / 2 ^ 26 ∧
      4 * signed26 (leValue field % 2 ^ 26) = request.target + request.addend - request.place
  | .jal =>
    field.length = 4 ∧
      leValue field % 2 ^ 12 = jalRaOpcode ∧
      jalOffset (leValue field) = request.target + request.addend - request.place

/-- The field `relocField` writes for a request holds what the request's kind asks for. The proof
reads the little-endian bytes back with `leValue_le` and checks the range by `omega`. -/
theorem relocField_holds {request : FieldRequest} {positionIndependent : Bool} {field : List UInt8}
    (written : relocField request positionIndependent = .ok field) : FieldHolds request field := by
  obtain ⟨kind, target, place, addend⟩ := request
  cases kind <;> simp only [relocField, FieldHolds] at written ⊢
  all_goals try (split at written; · (cases written; done))
  all_goals split at written <;> try (cases written; done)
  all_goals cases written
  · exact
      ⟨length_le 4 _, by
        rw [leValue_le, signed32]; split <;> omega⟩
  · exact
      ⟨length_le 4 _, by
        rw [leValue_le]; omega⟩
  · exact
      ⟨length_le 8 _, by
        rw [leValue_le]; omega⟩
  · exact
      ⟨length_le 4 _, by
        rw [leValue_le, call26Opcode]; omega, by
        rw [leValue_le, signed26, call26Opcode]; split <;> omega⟩
  · refine ⟨length_le 4 _, ?_⟩; rw [leValue_le, jalRaOpcode]; rename_i f;
    exact jal_word_reads f.1 f.2.1 f.2.2

/-! ## Patching -/

/-- A patch inside the bytes keeps their length. -/
public theorem patch_length {bytes : List UInt8} {fix : Fix}
    (fits : fix.offset + fix.field.length ≤ bytes.length) :
    (patch bytes fix.offset fix.field).length = bytes.length := by
  simp [patch]; omega

/-- After a patch inside the bytes, a byte in the patched range is the field's and any other is
the old byte. -/
public theorem patch_getElem? {bytes : List UInt8} {fix : Fix}
    (fits : fix.offset + fix.field.length ≤ bytes.length) (index : Nat) :
    (patch bytes fix.offset fix.field)[index]? =
      if fix.offset ≤ index ∧ index < fix.offset + fix.field.length then
        fix.field[index - fix.offset]?
      else bytes[index]? := by
  simp only [patch]
  by_cases h1 : index < fix.offset
  · rw [List.getElem?_append_left
        (by
          simp; omega),
      List.getElem?_append_left
        (by
          simp; omega),
      List.getElem?_take];
    simp [h1, show ¬(fix.offset ≤ index ∧ index < fix.offset + fix.field.length) by omega]
  · by_cases h2 : index < fix.offset + fix.field.length
    · rw [List.getElem?_append_left
          (by
            simp; omega),
        List.getElem?_append_right
          (by
            simp; omega),
        List.length_take_of_le (by omega)]
      simp [show fix.offset ≤ index ∧ index < fix.offset + fix.field.length by omega]
    · rw [List.getElem?_append_right
          (by
            simp; omega),
        List.getElem?_drop, List.length_append, List.length_take_of_le (by omega)]
      simp [show ¬(fix.offset ≤ index ∧ index < fix.offset + fix.field.length) by omega,
        show fix.offset + fix.field.length + (index - (fix.offset + fix.field.length)) = index by
            omega]

/-- Fixes that lie inside bytes of length `length` keep it. -/
public theorem patchAll_length {fixes : List Fix} {bytes : List UInt8}
    (fits : ∀ fix ∈ fixes, fix.offset + fix.field.length ≤ bytes.length) :
    (patchAll bytes fixes).length = bytes.length := by
  induction fixes generalizing bytes with
  | nil => rfl
  | cons fix rest ih =>
    have kept := patch_length (fits fix (by simp))
    simp only [patchAll]; rw [ih (fun other mem => kept ▸ fits other (by simp [mem])), kept]

/-! ## A part of patched bytes -/

/-- The fix moved to a part of the bytes from `low` of `count` bytes, when it lies inside it. -/
@[expose] public def Fix.shiftIn (low count : Nat) (fix : Fix) : Option Fix :=
  if low ≤ fix.offset ∧ fix.offset + fix.field.length ≤ low + count then
    some { offset := fix.offset - low, field := fix.field }
  else none

/-- Whether a fix lies inside the part of the bytes from `low` of `count` bytes or outside it. -/
@[expose] public def Fix.Separate (low count : Nat) (fix : Fix) : Prop :=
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
  apply List.ext_getElem?; intro index
  by_cases inside : low ≤ fix.offset ∧ fix.offset + fix.field.length ≤ low + count
  · simp only [Fix.shiftIn, inside, and_self, ite_true]
    rw [patch_getElem? (fix := { offset := fix.offset - low, field := fix.field })
        (by
          simp; omega)]
    simp only [List.getElem?_take, List.getElem?_drop, patch_getElem? fits]
    by_cases hc : index < count
    · by_cases hi : fix.offset ≤ low + index ∧ low + index < fix.offset + fix.field.length
      · simp only [hc, hi, and_self, ite_true,
          show fix.offset - low ≤ index ∧ index < fix.offset - low + fix.field.length by omega,
          show low + index - fix.offset = index - (fix.offset - low) by omega]
      · simp only [hc, hi, ite_true, ite_false,
          show ¬(fix.offset - low ≤ index ∧ index < fix.offset - low + fix.field.length) by omega]
    · simp only [hc, ite_false,
        show ¬(fix.offset - low ≤ index ∧ index < fix.offset - low + fix.field.length) by omega]
  · simp only [Fix.Separate, inside, false_or] at separate
    simp only [Fix.shiftIn, inside, ite_false, List.getElem?_take, List.getElem?_drop,
      patch_getElem? fits]
    by_cases hc : index < count
    · simp only [hc, ite_true, ite_false,
        show ¬(fix.offset ≤ low + index ∧ low + index < fix.offset + fix.field.length) by omega]
    · simp only [hc, ite_false]

/-- **A part of patched bytes is the part patched by the fixes inside it**, moved into it, when
every fix lies inside the bytes and either inside the part or outside it. -/
public theorem window_patchAll {low count : Nat} :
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

private theorem mapM_cons_ok {α β ε : Type} {f : α → Except ε β} {first : α} {rest : List α}
    {results : List β} (mapped : (first :: rest).mapM f = .ok results) :
    ∃ value,
      f first = .ok value ∧ ∃ values, rest.mapM f = .ok values ∧ results = value :: values := by
  simp only [List.mapM_cons, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at mapped
  obtain ⟨v, hv, vs, hvs, rfl⟩ := mapped; exact ⟨v, hv, vs, hvs, rfl⟩

/-- Every element of a list that `mapM` maps without error has an image among the results. -/
public theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β},
      items.mapM f = .ok results → ∀ item ∈ items, ∃ result ∈ results, f item = .ok result
  | [], _, _, _, mem => by cases mem
  | _ :: _, _, mapped, item, mem => by
    obtain ⟨value, firstOk, _, restOk, rfl⟩ := mapM_cons_ok mapped
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact ⟨value, by simp, firstOk⟩
    · obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem restOk item inRest
      exact ⟨result, by simp [resultMem], resultOk⟩

/-- Every result of a list that `mapM` maps without error is the image of an element. -/
public theorem mapM_ok_result {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β},
      items.mapM f = .ok results → ∀ result ∈ results, ∃ item ∈ items, f item = .ok result
  | [], _, mapped, _, mem => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at mapped; subst mapped; cases mem
  | first :: _, _, mapped, result, mem => by
    obtain ⟨_, firstOk, _, restOk, rfl⟩ := mapM_cons_ok mapped
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact ⟨first, by simp, firstOk⟩
    · obtain ⟨item, itemMem, itemOk⟩ := mapM_ok_result restOk result inRest
      exact ⟨item, by simp [itemMem], itemOk⟩

/-- A list joined from two that `mapM` maps without error gives the results of each part. -/
public theorem mapM_append_ok {α β ε : Type} {f : α → Except ε β} {front back : List α} {results : List β}
    (mapped : (front ++ back).mapM f = .ok results) :
    ∃ first second,
      front.mapM f = .ok first ∧ back.mapM f = .ok second ∧ results = first ++ second := by
  simp only [List.mapM_append, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at mapped
  obtain ⟨a, ha, b, hb, rfl⟩ := mapped; exact ⟨a, b, ha, hb, rfl⟩

/-- The fix of a relocation is at the relocation's offset and holds the field `relocField`
writes. -/
public theorem relocFix_ok {job : SectionPatch} {reloc : Reloc} {fix : Fix}
    (fixed : relocFix job reloc = .ok fix) :
    fix.offset = reloc.offset ∧
      relocField (job.request reloc) job.opts.positionIndependent = .ok fix.field := by
  simp only [relocFix, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at fixed
  obtain ⟨field, h, rfl⟩ := fixed; exact ⟨rfl, h⟩

/-- The width of the field `relocField` writes. -/
public theorem relocField_length {request : FieldRequest} {positionIndependent : Bool} {field : List UInt8}
    (written : relocField request positionIndependent = .ok field) :
    field.length = fieldWidth request.kind := by
  have holds := relocField_holds written; unfold FieldHolds at holds
  split at holds <;> simp_all [fieldWidth]

/-- Every relocation of a placed section patches a field inside the section, which
`checkObject` checks. This is proof-only evidence. -/
@[expose] public def SectionFits (obj : Object) (placed : Placed) : Prop :=
  ∀ reloc ∈ obj.relocs,
    reloc.sectionIdx = placed.ref.index →
      reloc.offset + fieldWidth reloc.kind ≤ placed.ref.sec.bytes.length

/-- Every fix of a placed section lies inside the section. -/
public theorem sectionFixes_fit {job : SectionPatch} {fixes : List Fix}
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
public structure SectionLinked (ctx : PatchContext) (placed : Placed) (bytes : List UInt8) : Prop where
  /-- `linkedSection` gave the bytes -/
  linked : linkedSection ctx placed = .ok bytes
  /-- every relocation of the section lies inside it -/
  fits : SectionFits (ctx.objects.getD placed.ref.object default) placed

/-- The bytes the linker gives a placed section are the section's patched by its fixes. -/
public theorem linkedSection_ok {ctx : PatchContext} {placed : Placed} {bytes : List UInt8}
    (linked : linkedSection ctx placed = .ok bytes) :
    ∃ fixes,
      sectionFixes (ctx.sectionPatch placed) = .ok fixes ∧
        bytes = patchAll placed.ref.sec.bytes fixes := by
  simp only [linkedSection, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or, pure, Except.pure, Except.ok.injEq] at linked
  obtain ⟨fixes, fixesOk, -, rfl⟩ := linked
  exact ⟨fixes, fixesOk, rfl⟩

/-- The bytes the linker gives for a placed section are as long as the section. -/
public theorem linkedSection_length {ctx : PatchContext} {placed : Placed} {bytes : List UInt8}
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
  cases entries with
  | nil => cases mem
  | cons first rest =>
    simp only [Ascending] at ascending
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact ascending.1
    · have := ascending_le ascending.2 entry inRest; omega

/-- In the bytes of a run of sections in increasing order, each section's bytes start at its
address less the run's start. -/
theorem runBytes_slice {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) :
    ∀ entry ∈ entries,
      ((runBytes pos entries).drop (entry.1.addr - pos)).take entry.2.length = entry.2 := by
  intro entry mem
  cases entries with
  | nil => cases mem
  | cons first rest =>
    simp only [Ascending] at ascending; simp only [runBytes]
    have padding : (zeros (first.1.addr - pos)).length = first.1.addr - pos := by simp [zeros]
    rcases List.mem_cons.mp mem with rfl | inRest
    · rw [List.append_assoc, List.drop_left' padding, List.take_left]
    · have later := ascending_le ascending.2 entry inRest
      have split :
        entry.1.addr - pos =
          (zeros (first.1.addr - pos) ++ first.2).length +
            (entry.1.addr - (first.1.addr + first.2.length)) := by
        simp [zeros]; omega
      rw [split, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact runBytes_slice ascending.2 entry inRest

/-- The bytes of a run of sections in increasing order reach past the end of each section. -/
theorem runBytes_length {pos : Nat} {entries : List (Placed × List UInt8)}
    (ascending : Ascending pos entries) :
    ∀ entry ∈ entries, entry.1.addr + entry.2.length ≤ pos + (runBytes pos entries).length := by
  intro entry mem
  cases entries with
  | nil => cases mem
  | cons first
    rest =>
    simp only [Ascending, runBytes, List.length_append, zeros, List.length_replicate] at ascending ⊢
    rcases List.mem_cons.mp mem with rfl | inRest
    · omega
    · have := runBytes_length ascending.2 entry inRest; omega

/-- Sections placed by `placeRun`, each with bytes as long as the section, are in increasing
order of address. -/
theorem placeRun_ascending {pos : Nat} {entries : List (Placed × List UInt8)}
    (placedFirst : ∃ refs, entries.map Prod.fst = placeRun pos refs)
    (lengths : ∀ entry ∈ entries, entry.2.length = entry.1.ref.sec.bytes.length) :
    Ascending pos entries := by
  obtain ⟨refs, placedFirst⟩ := placedFirst
  induction refs generalizing pos entries with
  | nil => cases entries <;> simp_all [placeRun] <;> trivial
  | cons ref rest ih =>
    cases entries with
    | nil => simp [placeRun] at placedFirst
    | cons first
      others =>
      simp only [placeRun, List.map_cons, List.cons.injEq] at placedFirst
      exact
        ⟨placedFirst.1 ▸ le_alignUp pos ref.sec.align, by
          rw [lengths first (by simp), placedFirst.1]
          exact ih (fun entry mem => lengths entry (by simp [mem])) placedFirst.2⟩

/-- Mapping a list without error by a function that pairs each element with its image under `g`
gives the elements in order, each with its image. -/
theorem mapM_pair_ok {α β ε : Type} {g : α → Except ε β} {f : α → Except ε (α × β)}
    (pairs : ∀ item result, f item = .ok result → result.1 = item ∧ g item = .ok result.2) :
    ∀ {items : List α} {results : List (α × β)},
      items.mapM f = .ok results →
        results.map Prod.fst = items ∧ ∀ entry ∈ results, g entry.1 = .ok entry.2
  | [], results, mapped => by
    simp [pure, Except.pure] at mapped; subst mapped; simp
  | _ :: _, _, mapped => by
    obtain ⟨value, firstOk, values, restOk, rfl⟩ := mapM_cons_ok mapped
    obtain ⟨restFirst, restOk⟩ := mapM_pair_ok pairs restOk
    obtain ⟨isFirst, firstOk⟩ := pairs _ value firstOk
    refine ⟨by simp [restFirst, isFirst], fun entry mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact isFirst ▸ firstOk
    · exact restOk entry inRest

/-- A run of sections as `layoutRuns` gives it: placed by `placeRun` from the run's start, every
relocation of each section lying inside the section. This is proof-only evidence. -/
public structure RunPlaced (objects : List Object) (run : KindRun) : Prop where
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
    linkedRun.segment.kind = linkedRun.run.kind ∧
      linkedRun.segment.vaddr ≤ placed.addr ∧
      ∃ bytes,
        SectionLinked ctx placed bytes ∧
          placed.addr + bytes.length ≤ linkedRun.segment.vaddr + linkedRun.segment.bytes.length ∧
          (linkedRun.segment.bytes.drop (placed.addr - linkedRun.segment.vaddr)).take bytes.length =
            bytes := by
  obtain ⟨run, segment, segmentOk, inFile, runPlaced⟩ := linkedRun
  have notEmpty : run.placed.isEmpty = false := by cases h : run.placed <;> simp_all
  simp only [runSegment, notEmpty, inFile, Bool.false_eq_true, ite_false, bind_eq_ok, pure,
    Except.pure, Except.ok.injEq, Option.some.injEq] at segmentOk
  obtain ⟨contents, contentsOk, rfl⟩ := segmentOk
  obtain ⟨inOrder, eachOk⟩ :=
    mapM_pair_ok (g := linkedSection ctx)
      (fun item result itemOk => by
        simp only [bind_eq_ok, Except.ok.injEq] at itemOk
        obtain ⟨bytes, h, rfl⟩ := itemOk; exact ⟨rfl, h⟩)
      contentsOk
  obtain ⟨entry, entryMem, rfl⟩ : ∃ entry ∈ contents, entry.1 = placed := by
    rw [← inOrder] at placedMem; simpa using placedMem
  have linked : ∀ other ∈ contents, SectionLinked ctx other.1 other.2 := fun other mem =>
    ⟨eachOk other mem, runPlaced.fits other.1 (inOrder ▸ List.mem_map_of_mem mem)⟩
  have ascending :=
    placeRun_ascending ⟨runPlaced.placed.choose, inOrder.trans runPlaced.placed.choose_spec⟩
      fun other mem => linkedSection_length (linked other mem)
  exact
    ⟨rfl, ascending_le ascending entry entryMem, entry.2, linked entry entryMem,
      runBytes_length ascending entry entryMem, runBytes_slice ascending entry entryMem⟩

/-! ## The linked image -/

/-- An object that passes `checkObject` has no relocation with a problem. -/
theorem checkObject_relocs {objName : String} {obj : Object}
    (checked : checkObject objName obj = .ok ()) :
    ∀ reloc ∈ obj.relocs, relocProblem obj reloc = none := by
  intro reloc mem; unfold checkObject at checked
  split at checked
  · exact List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ‹_›).2 reloc mem
  · cases checked

/-- Objects that pass `checkObjects` have no relocation with a problem. -/
theorem checkObjects_relocs :
    ∀ {position : Nat} {objects : List Object},
      checkObjects position objects = .ok () →
        ∀ obj ∈ objects, ∀ reloc ∈ obj.relocs, relocProblem obj reloc = none
  | _, [], _, _, mem => by cases mem
  | _, first :: _, checked, obj, mem => by
    simp only [checkObjects, bind_eq_ok] at checked
    obtain ⟨⟨⟩, firstOk, restOk⟩ := checked
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact checkObject_relocs firstOk
    · exact checkObjects_relocs restOk obj inRest

/-- A relocation without a problem patches a field inside a section with bytes in the file. -/
theorem relocProblem_none {obj : Object} {reloc : Reloc}
    (noProblem : relocProblem obj reloc = none) :
    reloc.symbol < obj.symbols.length ∧
      ∃ sec,
        obj.sections[reloc.sectionIdx]? = some sec ∧
          sec.kind ≠ .bss ∧ reloc.offset + fieldWidth reloc.kind ≤ sec.bytes.length := by
  unfold relocProblem at noProblem
  split at noProblem; · cases noProblem
  refine ⟨by omega, ?_⟩
  iterate 3 (split at noProblem; · cases noProblem)
  exact ⟨_, ‹_›, by assumption, by omega⟩

/-- A section of `sectionRefs` is the section of its object at its index. -/
public theorem mem_sectionRefs {objects : List Object} {ref : SectionRef}
    (mem : ref ∈ sectionRefs objects) :
    ∃ obj, objects[ref.object]? = some obj ∧ obj.sections[ref.index]? = some ref.sec := by
  simp only [sectionRefs, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨⟨obj, object⟩, objMem, ⟨sec, index⟩, secMem, isRef⟩ := mem
  subst isRef
  exact ⟨obj, List.mk_mem_zipIdx_iff_getElem?.mp objMem, List.mk_mem_zipIdx_iff_getElem?.mp secMem⟩

/-- A section `placeRun` places is one of the sections it was given. -/
public theorem mem_placeRun {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) : placed.ref ∈ refs := by
  cases refs with
  | nil => cases mem
  | cons ref rest =>
    simp only [placeRun, List.mem_cons] at mem
    rcases mem with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_placeRun h)

/-- A section `placeRun` places is at a multiple of its alignment, when that is not zero. -/
public theorem placeRun_aligned {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) (positive : 0 < placed.ref.sec.align) :
    placed.ref.sec.align ∣ placed.addr := by
  cases refs with
  | nil => cases mem
  | cons ref rest =>
    simp only [placeRun, List.mem_cons] at mem
    rcases mem with rfl | h
    · exact alignUp_dvd _ positive
    · exact placeRun_aligned h positive

/-- Each run `layoutRuns` gives places the sections of its kind from its start. -/
public theorem layoutRuns_placed {refs : List SectionRef} {page pos : Nat} {kinds : List SectionKind} :
    ∀ run ∈ layoutRuns refs page pos kinds,
      run.placed = placeRun run.start (refs.filter fun ref => ref.sec.kind = run.kind) := by
  intro run mem;
  cases kinds with
  | nil => cases mem
  | cons _ _ =>
    rcases List.mem_cons.mp (by simpa [layoutRuns] using mem) with rfl | h
    · rfl
    · exact layoutRuns_placed _ h

/-- Each run of the layout of objects that pass `checkObjects` is placed as `RunPlaced` says, and
its sections are of its kind. -/
public theorem layoutRuns_runPlaced {objects : List Object} {page pos : Nat} {kinds : List SectionKind}
    (checked : checkObjects 0 objects = .ok ()) :
    ∀ run ∈ layoutRuns (sectionRefs objects) page pos kinds,
      RunPlaced objects run ∧ ∀ placed ∈ run.placed, placed.ref.sec.kind = run.kind := by
  intro run mem
  have placedEq := layoutRuns_placed run mem
  have source :
    ∀ placed ∈ run.placed, placed.ref ∈ sectionRefs objects ∧ placed.ref.sec.kind = run.kind :=
    fun placed placedMem => by
    have := mem_placeRun (placedEq ▸ placedMem)
    simpa only [List.mem_filter, decide_eq_true_eq] using this
  refine
    ⟨⟨⟨_, placedEq⟩, fun placed placedMem reloc relocMem inSection => ?_⟩, fun placed placedMem =>
      (source placed placedMem).2⟩
  obtain ⟨obj, objFound, secFound⟩ := mem_sectionRefs (source placed placedMem).1
  rw [show objects.getD placed.ref.object default = obj by simp [objFound]] at relocMem
  obtain ⟨_, sec, found, _, fits⟩ :=
    relocProblem_none
      (checkObjects_relocs checked obj (List.mem_of_getElem? objFound) reloc relocMem)
  rw [inSection, secFound] at found; cases found; exact fits

/-- A run with sections and bytes in the file gives a segment. -/
theorem runSegment_some {ctx : PatchContext} {run : KindRun} (nonEmpty : run.placed ≠ []) :
    ∀ result, runSegment ctx run = .ok result → ∃ segment, result = some segment := by
  intro result segmentOk
  have notEmpty : run.placed.isEmpty = false := by cases h : run.placed <;> simp_all
  simp only [runSegment, notEmpty, Bool.false_eq_true, ite_false] at segmentOk
  split at segmentOk
  · simp only [pure, Except.pure, Except.ok.injEq] at segmentOk; exact ⟨_, segmentOk.symm⟩
  · simp only [bind_eq_ok, pure, Except.pure, Except.ok.injEq] at segmentOk
    obtain ⟨_, _, rfl⟩ := segmentOk; exact ⟨_, rfl⟩

/-- One successful link: the objects, the options, and the image `link` gave. This is a mix:
the first three fields are data, `ok` a proof. -/
public structure Linked where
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
public theorem mapM_ok_getElem? {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β},
      items.mapM f = .ok results →
        ∀ {index : Nat} {item : α},
          items[index]? = some item → ∃ result, results[index]? = some result ∧ f item = .ok result
  | [], _, _, _, _, found => by cases found
  | _ :: _, _, mapped, 0, _, found => by
    obtain ⟨_, firstOk, _, _, rfl⟩ := mapM_cons_ok mapped
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found; subst found
    exact ⟨_, rfl, firstOk⟩
  | _ :: _, _, mapped, index + 1, _, found => by
    obtain ⟨_, _, _, restOk, rfl⟩ := mapM_cons_ok mapped
    exact mapM_ok_getElem? restOk found

/-- What `link` does when it succeeds: the objects pass their checks, their symbols resolve, each
run of the layout gives a segment or none, and the image is the segments with the address of the
entry symbol's export. -/
public theorem link_ok (linked : Linked) :
    checkObjects 0 linked.objects = .ok () ∧
      ∃ resolution,
        resolve (imageLayout linked.objects linked.opts) 0 linked.opts.cExports linked.objects =
            .ok resolution ∧
          ∃ segments,
            (imageLayout linked.objects linked.opts).mapM
                  (runSegment ⟨linked.opts, linked.objects, resolution⟩) =
                .ok segments ∧
              ∃ ex,
                resolution.exports.find? (fun ex => decide (ex.name = linked.opts.entry)) =
                    some ex ∧
                  linked.image.segments = segments.filterMap id ∧
                  linked.image.entry = ex.addr ∧
                  linked.image.positionIndependent = linked.opts.positionIndependent ∧
                  linked.image.imports = [] := by
  obtain ⟨objects, opts, image, linkedOk⟩ := linked
  simp only [link, bind_eq_ok] at linkedOk
  obtain ⟨⟨⟩, checked, resolution, resolved, segments, segmentsOk, linkedOk⟩ := linkedOk
  iterate 2 (split at linkedOk <;> try (cases linkedOk; done))
  simp only [pure, Except.pure, Except.ok.injEq] at linkedOk; subst linkedOk
  exact ⟨checked, resolution, resolved, segments, segmentsOk, _, ‹_›, rfl, rfl, rfl, rfl⟩

/-- **The image `link` gives holds the bytes the linker gives each placed section** with bytes in
the file: a segment of the section's kind holds them at the section's address. The bytes are the
section's patched by the fixes of the resolution `link` makes. The proof follows `link`:
`layoutRuns_runPlaced` places the section's run, which gives a segment, and `runSegment_slice`
finds the bytes in it. -/
public theorem link_section (linked : Linked) {run : KindRun}
    (runMem : run ∈ imageLayout linked.objects linked.opts) (inFile : run.kind ≠ .bss)
    {placed : Placed} (placedMem : placed ∈ run.placed) :
    ∃ resolution,
      resolve (imageLayout linked.objects linked.opts) 0 linked.opts.cExports linked.objects =
          .ok resolution ∧
        ∃ segment ∈ linked.image.segments,
          segment.kind = run.kind ∧
            segment.vaddr ≤ placed.addr ∧
            ∃ bytes,
              SectionLinked ⟨linked.opts, linked.objects, resolution⟩ placed bytes ∧
                placed.addr + bytes.length ≤ segment.vaddr + segment.bytes.length ∧
                (segment.bytes.drop (placed.addr - segment.vaddr)).take bytes.length = bytes := by
  obtain ⟨checked, resolution, resolved, _, segmentsOk, _, -, imageIs, -⟩ := link_ok linked
  obtain ⟨runPlaced, -⟩ := layoutRuns_runPlaced checked run runMem
  obtain ⟨result, resultMem, resultOk⟩ := mapM_ok_mem segmentsOk run runMem
  obtain ⟨segment, rfl⟩ := runSegment_some (List.ne_nil_of_mem placedMem) result resultOk
  exact
    ⟨resolution, resolved, segment, imageIs ▸ List.mem_filterMap.mpr ⟨_, resultMem, rfl⟩,
      runSegment_slice ⟨run, segment, resultOk, inFile, runPlaced⟩ placedMem⟩

/-! ## Symbol resolution -/

/-- The exports a resolution ends with extend those it starts from. -/
theorem resolve_exports {runs : List KindRun} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      resolve runs object exports rest = .ok resolution →
        ∃ more, resolution.exports = exports ++ more
  | [], _, exports, resolution, resolved => by
    simp only [resolve, pure, Except.pure, Except.ok.injEq] at resolved
    exact
      ⟨[], by
        rw [← resolved]; simp⟩
  | _ :: _, _, _, _, resolved => by
    simp only [resolve, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at resolved
    obtain ⟨addrs, -, ⟨⟩, -, later, laterOk, rfl⟩ := resolved
    obtain ⟨more, grown⟩ := resolve_exports laterOk
    exact ⟨_, by rw [grown, List.append_assoc]⟩

/-- A loop that throws at each element that fails a check, and succeeds, meets no such element. -/
theorem forIn_check_ok {α : Type} {items : List α} {fails : α → Bool} {message : α → String}
    {done : PUnit.{1}}
    (ok :
      (forIn items PUnit.unit.{1} fun item _ =>
            if fails item = true then
              match (throw (message item) : Except String PUnit.{1}) with
              | Except.error err => Except.error err
              | Except.ok _ => pure (ForInStep.yield PUnit.unit.{1})
            else pure (ForInStep.yield PUnit.unit.{1}) :
          Except String PUnit.{1}) =
        .ok done) :
    ∀ item ∈ items, fails item = false := by
  cases items with
  | nil =>
    intro _ member; cases member
  | cons first rest =>
    intro item member; simp only [List.forIn_cons] at ok
    cases firstFails : fails first
    · simp only [firstFails, Bool.false_eq_true, ite_false, pure, Except.pure] at ok
      rcases List.mem_cons.mp member with rfl | inRest
      · exact firstFails
      · exact forIn_check_ok ok item inRest
    · simp [firstFails, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok

/-- Two elements of a list of at most one element are the same. -/
theorem eq_of_length_le_one {α : Type} {items : List α} {a b : α} (short : items.length ≤ 1)
    (aIn : a ∈ items) (bIn : b ∈ items) : a = b := by
  match items, short, aIn, bIn with
  | [_], _, aIn, bIn => simp_all
  | _ :: _ :: _, short, _, _ => simp at short

private theorem resolve_cons_ok {runs : List KindRun} {object : Nat} {exports : List Export}
    {first : Object} {rest : List Object} {resolution : Resolution}
    (resolved : resolve runs object exports (first :: rest) = .ok resolution) :
    ∃ addrs,
      first.symbols.mapM (symbolAddress { runs, object, exports }) = .ok addrs ∧
        (∀ ex ∈ exportsOf first addrs,
          (exports.any fun earlier => decide (earlier.name = ex.name)) = false ∧
            (List.filter (fun earlier => decide (earlier.name = ex.name))
                  (exportsOf first addrs)).length ≤
              1) ∧
        ∃ later,
          resolve runs (object + 1) (exports ++ exportsOf first addrs) rest = .ok later ∧
            resolution = { addrs := addrs :: later.addrs, exports := later.exports } := by
  simp only [resolve, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at resolved
  obtain ⟨addrs, addrsOk, ⟨⟩, checked, later, laterOk, rfl⟩ := resolved
  refine ⟨addrs, addrsOk, fun ex mem => ?_, later, laterOk, rfl⟩
  simpa only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] using
    forIn_check_ok checked _ mem

/-- **The address `resolve` gives a global symbol or an import is that of the export of its
name** among the exports the resolution ends with. An import's address is that of the first
export of its name before its object, which stays first. A global symbol its object defines is
exported, and the resolution refuses a second export of its name, so its export is the first. -/
public theorem resolve_find {runs : List KindRun} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      resolve runs object exports rest = .ok resolution →
        ∀ {position : Nat} {obj : Object},
          rest[position]? = some obj →
            ∀ {index : Nat} {sym : Symbol},
              obj.symbols[index]? = some sym →
                sym.global = true →
                ∃ ex,
                  resolution.exports.find? (fun ex => decide (ex.name = sym.name)) = some ex ∧
                    (resolution.addrs.getD position []).getD index 0 = ex.addr ∧
                    ∀ place,
                      sym.def? = some place →
                        ∃ base,
                          sectionAddress runs (object + position) place.1 = some base ∧
                            ex.addr = base + place.2
  | [], _, _, _, _, _, _, found, _, _, _, _ => by cases found
  | first :: _, object, _, _, resolved, position + 1, _, found, _, _, symFound, global => by
    obtain ⟨_, _, _, later, laterOk, rfl⟩ := resolve_cons_ok resolved
    rw [show object + (position + 1) = object + 1 + position by omega]
    exact resolve_find laterOk found symFound global
  | first :: _, object, _, _, resolved, 0, _, found, index, sym, symFound, global => by
    obtain ⟨addrs, addrsOk, unique, later, laterOk, rfl⟩ := resolve_cons_ok resolved
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found; subst found
    obtain ⟨more, grown⟩ := resolve_exports laterOk
    obtain ⟨addr, addrFound, addrOk⟩ := mapM_ok_getElem? addrsOk symFound
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, addrFound]
    rw [grown, List.append_assoc, List.find?_append]; unfold symbolAddress at addrOk
    split at addrOk <;> rename_i x h <;> (split at addrOk <;> try (cases addrOk; done)) <;>
      simp only [pure, Except.pure, Except.ok.injEq] at addrOk
    · rename_i base baseIs
      have mine : (⟨sym.name, addr⟩ : Export) ∈ exportsOf first addrs :=
        List.mem_map.mpr
          ⟨(sym, addr),
            List.mem_filter.mpr
              ⟨List.mem_iff_getElem?.mpr
                  ⟨index, by
                    rw [List.getElem?_zip_eq_some]; exact ⟨symFound, addrFound⟩⟩,
                by simp [global, h]⟩,
            rfl⟩
      have u := unique _ mine; simp only [List.any_eq_false] at u
      rw [List.find?_eq_none.mpr (fun ex member => by simp [u.1 ex member]), Option.none_or,
        List.find?_append]
      cases findIt : (exportsOf first addrs).find? (fun ex => decide (ex.name = sym.name)) with
      | none => exact absurd (List.find?_eq_none.mp findIt _ mine) (by simp)
      | some
        found =>
        have same : found = ⟨sym.name, addr⟩ :=
          eq_of_length_le_one u.2
            (List.mem_filter.mpr
              ⟨List.mem_of_find?_eq_some findIt, by simpa using List.find?_some findIt⟩)
            (List.mem_filter.mpr ⟨mine, by simp⟩)
        exact
          ⟨found, rfl, by rw [same], fun place' defined' => by
            rw [h] at defined'; cases defined';
            exact ⟨base, by simpa using baseIs, by rw [same, addrOk]⟩⟩
    · rename_i ex exFound; exact ⟨ex, by simp [exFound], addrOk.symm, fun _ h' => by simp [h] at h'⟩

/-- The image `link` gives is for the machine it links for. -/
public theorem link_machine {objects : List Object} {opts : LinkOptions} {image : Image}
    (links : link objects opts = .ok image) : image.machine = opts.machine := by
  unfold link at links; simp only [bind_eq_ok] at links
  obtain ⟨_, -, _, -, _, -, ended⟩ := links
  iterate 2 (split at ended <;> try (cases ended; done))
  simp only [pure, Except.pure, Except.ok.injEq] at ended; rw [← ended]

/-! ## Linking imports -/

/-- Every section `placeRun` places sits at or past the starting position `pos`. -/
theorem placeRun_le {pos : Nat} {refs : List SectionRef} {placed : Placed}
    (mem : placed ∈ placeRun pos refs) : pos ≤ placed.addr := by
  cases refs with
  | nil => cases mem
  | cons ref rest =>
    have := le_alignUp pos ref.sec.align
    simp only [placeRun, List.mem_cons] at mem
    rcases mem with rfl | h
    · exact this
    · exact Nat.le_trans (by omega) (placeRun_le h)

/-- The section references of `head :: tail` place `head`'s sections at object index 0 before
`tail`'s sections shifted by one object index. -/
theorem sectionRefs_cons (head : Object) (tail : List Object) :
    sectionRefs (head :: tail) =
      (head.sections.zipIdx.map fun entry => { object := 0, index := entry.2, sec := entry.1 }) ++
        (sectionRefs tail).map fun ref => { ref with object := ref.object + 1 } := by
  simp only [sectionRefs, List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ, List.flatMap_map,
    List.map_flatMap, List.map_map]
  rfl

/-- A symbol defined by an object receives from `resolve` its section's address plus its offset.
The proof recurses along the object list until reaching `position` and reads the symbol's address
from `mapM_ok_getElem?`. -/
theorem resolve_def_addr {runs : List KindRun} :
    ∀ {rest : List Object} {object : Nat} {exports : List Export} {resolution : Resolution},
      resolve runs object exports rest = .ok resolution →
        ∀ {position : Nat} {obj : Object},
          rest[position]? = some obj →
            ∀ {index : Nat} {sym : Symbol} {place : Nat × Nat},
              obj.symbols[index]? = some sym →
                sym.def? = some place →
                ∃ base,
                  sectionAddress runs (object + position) place.1 = some base ∧
                    (resolution.addrs.getD position []).getD index 0 = base + place.2
  | [], _, _, _, _, _, _, found, _, _, _, _, _ => by cases found
  | _ :: _, object, _, _, resolved, position + 1, _, found, _, _, _, symFound, defined => by
    obtain ⟨_, _, -, _, laterOk, rfl⟩ := resolve_cons_ok resolved
    rw [show object + (position + 1) = object + 1 + position by omega]
    exact resolve_def_addr laterOk found symFound defined
  | _ :: _, _, _, _, resolved, 0, _, found, _, _, _, symFound, defined => by
    obtain ⟨addrs, addrsOk, -, _, _, rfl⟩ := resolve_cons_ok resolved
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found; subst found
    obtain ⟨addr, addrFound, addrOk⟩ := mapM_ok_getElem? addrsOk symFound
    simp only [symbolAddress, defined] at addrOk
    split at addrOk <;> try (cases addrOk; done)
    simp only [pure, Except.pure, Except.ok.injEq] at addrOk
    exact ⟨_, by simpa using ‹_›, by simp [List.getD_eq_getElem?_getD, addrFound, addrOk]⟩

/-- Every thunk returned by `thunkOf` contains at least one byte. -/
theorem thunkOf_bytes_pos {machine : Machine} {thunk : Thunk}
    (found : thunkOf machine = some thunk) : 0 < thunk.bytes.length := by
  cases machine <;> simp only [thunkOf, Option.some.injEq, reduceCtorEq] at found <;>
    subst found <;>
    decide

/-- What `linkImports` produces when `opts.imports` is not empty, for the machine's thunk `thunk`,
the base image `baseImage`, the symbol resolution `resolution`, the section layout `runs`, the
thunk block base `code` and the slot table base `slots`. This is proof-only evidence. -/
public structure LinkedImports (objects : List Object) (opts : LinkOptions) (image : Image) (thunk : Thunk)
    (baseImage : Image) (resolution : Resolution) (runs : List KindRun) (code slots : Nat) :
    Prop where
  /-- the target machine provides the thunk -/
  thunkIs : thunkOf opts.machine = some thunk
  /-- the thunk has at least one byte -/
  thunkPos : 0 < thunk.bytes.length
  /-- the section layout of the thunks object, the runtime objects and `objects` -/
  runsIs :
    runs =
      imageLayout (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) opts
  /-- linking the thunks object before `opts.prelude ++ objects` produces `baseImage` -/
  baseOk :
    link (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) opts =
      .ok baseImage
  /-- symbol resolution succeeds on the combined objects with `resolution` -/
  resolved :
    resolve runs 0 opts.cExports
        (importObject opts.machine thunk opts.imports :: opts.prelude ++ objects) =
      .ok resolution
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
  importsEq :
    image.imports =
      opts.imports.zipIdx.map fun (imp, i) =>
        { library := imp.library, symbol := imp.symbol, thunk := code + i * thunk.bytes.length,
          slot := slots + 8 * i }
  /-- the image holds one `ImageImport` per entry of `opts.imports` -/
  importsLength : image.imports.length = opts.imports.length
  /-- each import holds its library, symbol, thunk and slot, and `resolve` exports its symbol at
  its thunk from object 0, section 0 -/
  importEach :
    ∀ i (inImg : i < image.imports.length) (inOpts : i < opts.imports.length),
      let imp := image.imports[i]
      imp.library = opts.imports[i].library ∧
        imp.symbol = opts.imports[i].symbol ∧
        imp.thunk = code + i * thunk.bytes.length ∧
        imp.slot = slots + 8 * i ∧
        (importObject opts.machine thunk opts.imports).symbols[i]? =
          some
            { name := imp.symbol, def? := some (0, i * thunk.bytes.length), global := true,
              size := thunk.bytes.length } ∧
        ∃ ex,
          resolution.exports.find? (fun ex => decide (ex.name = imp.symbol)) = some ex ∧
            ex.addr = imp.thunk ∧ (resolution.addrs.getD 0 []).getD i 0 = imp.thunk
  /-- every `.text` section of `opts.prelude ++ objects` sits at or past the end of the thunks -/
  textSectionAbove :
    ∀ {position : Nat} {obj : Object} {secIdx : Nat} {sec : Section} {addr : Nat},
      (opts.prelude ++ objects)[position]? = some obj →
        obj.sections[secIdx]? = some sec →
        sec.kind = .text →
        sectionAddress runs (position + 1) secIdx = some addr →
        code + opts.imports.length * thunk.bytes.length ≤ addr
  /-- every symbol of `opts.prelude ++ objects` defined in a `.text` section sits at or past the
  end of the thunks -/
  textSymbolAbove :
    ∀ {position : Nat} {obj : Object} {symIdx : Nat} {sym : Symbol} {secIdx offset : Nat}
      {sec : Section},
      (opts.prelude ++ objects)[position]? = some obj →
        obj.symbols[symIdx]? = some sym →
        sym.def? = some (secIdx, offset) →
        obj.sections[secIdx]? = some sec →
        sec.kind = .text →
        code + opts.imports.length * thunk.bytes.length ≤
            (resolution.addrs.getD (position + 1) []).getD symIdx 0 ∧
          (sym.global = true →
            ∃ ex,
              resolution.exports.find? (fun ex => decide (ex.name = sym.name)) = some ex ∧
                ex.addr = (resolution.addrs.getD (position + 1) []).getD symIdx 0)

/-- The flattened concatenation of `n` copies of `bytes` has length `n * bytes.length`. -/
private theorem length_flatten_replicate {α : Type} (n : Nat) (bytes : List α) :
    (List.replicate n bytes).flatten.length = n * bytes.length := by
  induction n <;> simp_all [List.replicate, Nat.succ_mul, Nat.add_comm]

/-- Each import thunk lies strictly below the end of the thunk block, so no `.text` section or
symbol of `opts.prelude ++ objects` can collide with it. -/
theorem LinkedImports.thunk_lt {objects : List Object} {opts : LinkOptions} {image : Image}
    {thunk : Thunk} {baseImage : Image} {resolution : Resolution} {runs : List KindRun}
    {code slots : Nat}
    (linked : LinkedImports objects opts image thunk baseImage resolution runs code slots) {i : Nat}
    (inImg : i < image.imports.length) :
    image.imports[i].thunk + thunk.bytes.length ≤ code + opts.imports.length * thunk.bytes.length ∧
      image.imports[i].thunk < code + opts.imports.length * thunk.bytes.length := by
  have inOpts : i < opts.imports.length := linked.importsLength ▸ inImg
  have atIndex := (linked.importEach i inImg inOpts).2.2.1
  have pos := linked.thunkPos
  have bound := Nat.succ_mul i thunk.bytes.length ▸ Nat.mul_le_mul_right thunk.bytes.length inOpts
  rw [atIndex]; omega

/-- Every `.text` section of `rest` in `thunks :: rest` is placed at or past the end of the
thunks in section 0 of `thunks`. The proof unfolds the `.text` run of `imageLayout` and applies
`placeRun_le` to the tail after section `(0, 0)`. -/
private theorem thunks_text_section_above {rest : List Object} {opts : LinkOptions} {thunk : Thunk}
    {imports : List DynImport} {code : Nat}
    (codeAt :
      sectionAddress (imageLayout (importObject opts.machine thunk imports :: rest) opts) 0 0 =
        some code) :
    ∀ {position : Nat} {obj : Object} {secIdx : Nat} {sec : Section} {addr : Nat},
      rest[position]? = some obj →
        obj.sections[secIdx]? = some sec →
        sec.kind = .text →
        sectionAddress (imageLayout (importObject opts.machine thunk imports :: rest) opts)
            (position + 1) secIdx =
          some addr →
        code + imports.length * thunk.bytes.length ≤ addr := by
  let textSec : Section := ⟨".text", .text, 8, (List.replicate imports.length thunk.bytes).flatten⟩
  let tailRefs :=
    ((sectionRefs rest).filter fun ref => ref.sec.kind = .text).map fun ref =>
      { ref with object := ref.object + 1 }
  let textCode := alignUp (alignUp opts.base opts.pageSize) 8
  let textPlaced : List Placed :=
    ⟨⟨0, 0, textSec⟩, textCode⟩ ::
      placeRun (textCode + imports.length * thunk.bytes.length) tailRefs
  let textRun : KindRun :=
    ⟨.text, alignUp opts.base opts.pageSize, textPlaced,
      runEnd (alignUp opts.base opts.pageSize) textPlaced⟩
  have runsEq :
    imageLayout (importObject opts.machine thunk imports :: rest) opts =
      textRun ::
        layoutRuns (sectionRefs (importObject opts.machine thunk imports :: rest)) opts.pageSize
          textRun.stop [.rodata, .data, .bss] := by
    have textRefs :
      (sectionRefs (importObject opts.machine thunk imports :: rest)).filter
          (fun ref => ref.sec.kind = .text) =
        { object := 0, index := 0, sec := textSec } :: tailRefs := by
      simp only [sectionRefs_cons, importObject, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.filter_cons, List.filter_map,
        textSec];
      rfl
    simp only [imageLayout, kindOrder, layoutRuns, textRefs, placeRun, textRun, textPlaced,
      textCode]
    rw [length_flatten_replicate imports.length thunk.bytes]
  have codeEq : code = textCode :=
    (Option.some.inj
        ((by simp [sectionAddress, runsEq, textRun, textPlaced] :
            sectionAddress (imageLayout (importObject opts.machine thunk imports :: rest) opts) 0
                0 =
              some textCode) ▸
          codeAt)).symm
  intro position obj secIdx sec addr objAt secAt isText addrAt
  simp only [sectionAddress, Option.map_eq_some_iff] at addrAt
  obtain ⟨placed, placedFound, rfl⟩ := addrAt
  have placedMem := List.mem_of_find?_eq_some placedFound
  have placedProps := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.find?_some placedFound
  rw [runsEq, List.flatMap_cons, List.mem_append] at placedMem
  rcases placedMem with isHead | inOther
  · rcases List.mem_cons.mp isHead with rfl | inTail
    · simp at placedProps
    · exact codeEq ▸ placeRun_le inTail
  · obtain ⟨run, runMem, inRun⟩ := List.mem_flatMap.mp inOther
    have refIn := mem_placeRun ((layoutRuns_placed run runMem) ▸ inRun)
    simp only [List.mem_filter, decide_eq_true_eq] at refIn
    obtain ⟨obj', obj'At, sec'At⟩ := mem_sectionRefs refIn.1
    rw [placedProps.1,
      show (importObject opts.machine thunk imports :: rest)[position + 1]? = rest[position]? from
        rfl,
      objAt] at obj'At
    cases obj'At; rw [placedProps.2, secAt] at sec'At; cases sec'At
    simp only [layoutRuns, List.mem_cons, List.not_mem_nil, or_false] at runMem
    rcases runMem with h | h | h <;> simp [h] at refIn <;> simp [refIn] at isText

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
  simp only [linkImports, notEmpty, Bool.false_eq_true, ite_false] at links
  (split at links <;> try (rw [Bytes.throw_eq_ok] at links; cases links; done));
  rename_i thunk hThunk
  simp only [bind_eq_ok] at links; obtain ⟨baseImage, hBase, links⟩ := links
  (split at links <;> try (cases links; done)); rename_i code hCode
  (split at links <;> try (cases links; done)); rename_i slots hSlots
  simp only [pure, Except.pure, Except.ok.injEq] at links; subst links
  let thunks := importObject opts.machine thunk opts.imports
  obtain ⟨_, resolution, resolved, -⟩ :=
    link_ok ⟨thunks :: opts.prelude ++ objects, opts, baseImage, hBase⟩
  refine
    ⟨thunk, baseImage, resolution, _, code, slots,
      { thunkIs := hThunk, thunkPos := thunkOf_bytes_pos hThunk, runsIs := rfl, baseOk := hBase,
        resolved, codeAt := hCode, slotsAt := hSlots, segments := rfl, entry := rfl,
        positionIndependent := rfl, machine := rfl, importsEq := rfl, importsLength := by simp,
        importEach := fun i inImg inOpts => ?_, textSectionAbove := thunks_text_section_above hCode,
        textSymbolAbove := fun objAt symAt defined secAt isText => ?_ }⟩
  · have symFound :
      thunks.symbols[i]? =
        some
          { name := opts.imports[i].symbol, def? := some (0, i * thunk.bytes.length),
            global := true, size := thunk.bytes.length } := by
      simp only [thunks, importObject]
      rw [List.getElem?_append_left
          (by
            simp; exact inOpts),
        List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem inOpts];
      simp
    obtain ⟨ex, exFound, addrEq, defAddr⟩ := resolve_find resolved (position := 0) rfl symFound rfl
    obtain ⟨base, baseAt, exEq⟩ := defAddr (0, i * thunk.bytes.length) rfl
    rw [Nat.zero_add, hCode] at baseAt; cases baseAt
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    exact ⟨trivial, trivial, trivial, trivial, symFound, ex, exFound, exEq, addrEq.trans exEq⟩
  · obtain ⟨addr, addrAt, addrEq⟩ :=
      resolve_def_addr resolved (position := _ + 1) objAt symAt defined
    have secAboveAddr :=
      thunks_text_section_above hCode objAt secAt isText (Nat.zero_add _ ▸ addrAt)
    exact
      ⟨by
        rw [addrEq]; omega, fun global => by
        obtain ⟨ex, exFound, exAddr, -⟩ :=
          resolve_find resolved (position := _ + 1) objAt symAt global
        exact ⟨ex, exFound, exAddr.symm⟩⟩

/-- Characterizes every successful `linkImports objects opts = .ok image`, covering both the
import-free case (`link (opts.prelude ++ objects) opts = .ok image`) and the nonempty-import case
(`LinkedImports`). -/
public theorem linkImports_ok {objects : List Object} {opts : LinkOptions} {image : Image}
    (links : linkImports objects opts = .ok image) :
    (opts.imports = [] ∧ link (opts.prelude ++ objects) opts = .ok image ∧ image.imports = []) ∨
      (opts.imports ≠ [] ∧
        ∃ thunk baseImage resolution runs code slots,
          LinkedImports objects opts image thunk baseImage resolution runs code slots) := by
  by_cases empty : opts.imports = []
  · exact .inl ⟨empty, linkImports_empty empty links⟩
  · exact .inr ⟨empty, linkImports_nonempty empty links⟩

end Millipede.Linker
