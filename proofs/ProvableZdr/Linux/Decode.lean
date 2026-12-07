import LinuxUserPrelude
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Memory
import LinuxUserProofs.VM.CallSteps
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.LoadArgs
import LinuxUserProofs.VM.LoadChunks
import ProvableZdr.Spec.Basic
import X86.Decode.Selection
import X86Proofs.Lift.Generated.Values
import X86Proofs.VM.Frame

-- Some helper statements bind their types implicitly.
set_option autoImplicit true

/-!
# The decoder's reads, a section's bytes, a table's values

- **The selector reads within what it decodes** (`selectForm_ext`): `X86.Decode.selectForm` reads only
  the prefixes, the opcode and the ModRM byte, so bytes that extend a decoded prefix (`Extends`,
  `byteAt_append`) select its form. The proof goes through a copy of the selector's text
  (`selectFormR`, `selectForm_eq`).
- **A section's bytes** (`readPrefix_section`, `section_byte`): in an address space that holds an
  image's code, bytes read for execution within a section of the code are the section's.
- **A table's values** (`tableVals`, `get_mem_vals`): an entry of a balanced `NatTable` is 0 or one of
  its values.
-/

namespace ProvableZdr.Linux.Decode

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Prelude Prelude.Bytes

/-! ## The selector's reads -/

section SelectorReads

open X86.Decode X86.Syntax

/-- `X86.Decode.requireValue` (private in X86/Decode/Selection.lean), copied. -/
def requireValue' (message : String) : Option α → Except String α
  | some value => .ok value
  | none => .error message

/-- `X86.Decode.selectionResult` (private), copied. -/
def selectionResult' (result : Except (X86.Runtime.Error Empty) α) : Except String α :=
  result.mapError (fun error => s!"generated selector failure: {reprStr error}")

/-- `X86.Decode.selectForm`'s text (Selection.lean:23-64) over the copied helpers. -/
def selectFormR (features : DecodeFeatures) (bytes : ByteArray) : Except String Form := do
  let (prefixes, position) ← requireValue' "truncated or overlong prefixes" (parsePrefixes bytes 0)
  let first ← requireValue' "missing opcode" (byteAt bytes position)
  let (map, opcode, afterOpcode) ← if first == 0x0f then do
    let second ← requireValue' "truncated opcode map" (byteAt bytes (position + 1))
    if second == 0x38 || second == 0x3a then do
      let third ← requireValue' "truncated opcode" (byteAt bytes (position + 2))
      pure (if second == 0x38 then 2 else 3, third, position + 3)
    else pure (1, second, position + 2)
    else pure (0, first, position + 1)
  if map > 1 then throw "unselected opcode map"
  let context : X86.Helpers.Instruction_Context := {
    (default : X86.Helpers.Instruction_Context) with
    is_mode64 := true
    osz_prefix_present := prefixes.operand16
    asz_prefix_present := prefixes.address32
    lock_prefix_present := prefixes.lock
    rep_prefix := Int.ofNat prefixes.repeatPrefix
    rex_prefix_present := prefixes.rex.present
    rex_w := if prefixes.rex.w then 1 else 0
    rex_b3 := if prefixes.rex.b then 1 else 0
    address_size := if prefixes.address32 then 32 else 64
  }
  let opcode := BitVec.ofNat 8 opcode
  let usesModRM ← selectionResult' <| match map with
    | 0 => X86.Helpers.Legacy_0_Uses_ModRM opcode
    | _ => X86.Helpers.Legacy_1_Uses_ModRM opcode
  let modrm ← if usesModRM then
    requireValue' "truncated ModRM" (byteAt bytes afterOpcode)
    else pure 0
  let select := match map with
    | 0 => X86.Helpers.Select_Legacy_0
    | _ => X86.Helpers.Select_Legacy_1
  let selected : Int ← selectionResult' <| select context true features.lzcnt features.mmx features.sse features.sse2
    features.cet features.cmpxchg16b opcode (BitVec.ofNat 8 modrm)
  if selected == 0 then throw "unselected instruction form"
  let names ← selectionResult' <| if map == 0 then X86.Helpers.Legacy_0_Form_Names opcode (Int.ofNat selected.natAbs)
    else X86.Helpers.Legacy_1_Form_Names opcode (Int.ofNat selected.natAbs)
  if selected < 0 then throw s!"disabled capability for {names.1}"
  requireValue' "generated selector returned an unknown form" (Form.ofNames names.1 names.2)

set_option maxRecDepth 100000 in
/-- The copy is the selector: both unfold to the same term. -/
theorem selectForm_eq (F : DecodeFeatures) (b : ByteArray) : selectForm F b = selectFormR F b := by
  delta selectForm selectFormR
  rfl

/-- Reads of `b` that succeed read the same in `b'`. -/
def Extends (b b' : ByteArray) : Prop := ∀ p v, byteAt b p = some v → byteAt b' p = some v

/-- The prefix loop, where it ends, ends the same on extending bytes. -/
theorem loop_ext {b b' : ByteArray} (hb : Extends b b') (fuel : Nat) :
    ∀ (position : Nat) (state : PrefixState) {r},
      parsePrefixes.loop b fuel position state = some r →
      parsePrefixes.loop b' fuel position state = some r := by
  induction fuel with
  | zero => intro _ _ _ h; simp [parsePrefixes.loop] at h
  | succ fuel ih =>
    intro position state r h
    unfold parsePrefixes.loop at h ⊢
    cases hp : byteAt b position with
    | none => simp [hp] at h
    | some byte =>
      rw [hb _ _ hp]
      simp only [hp, Option.bind_eq_bind, Option.bind_some] at h ⊢
      revert h
      repeat' split
      all_goals first | exact ih _ _ | exact id

theorem parsePrefixes_ext {b b' : ByteArray} (hb : Extends b b') {start : Nat} {r}
    (h : parsePrefixes b start = some r) : parsePrefixes b' start = some r :=
  loop_ext hb 15 start {} h

/-- `x'` succeeds with `x`'s value whenever `x` succeeds. -/
def RO {α : Type} (x x' : Except String α) : Prop := ∀ v, x = .ok v → x' = .ok v

theorem RO.refl {α : Type} (x : Except String α) : RO x x := fun _ h => h

theorem RO.bind {α β : Type} {x x' : Except String α} {k k' : α → Except String β}
    (hx : RO x x') (hk : ∀ v, RO (k v) (k' v)) : RO (x >>= k) (x' >>= k') := by
  intro w h
  cases x with
  | error e => cases h
  | ok v =>
    rw [hx v rfl]
    exact hk v w h

theorem RO.ite {α : Type} {c : Prop} [Decidable c] {a a' b b' : Except String α}
    (h1 : RO a a') (h2 : RO b b') : RO (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2

theorem RO.req {α : Type} {m : String} {o o' : Option α} (h : ∀ v, o = some v → o' = some v) :
    RO (requireValue' m o) (requireValue' m o') := by
  intro v hv
  cases o with
  | none => exact absurd hv (by simp [requireValue'])
  | some w =>
    simp only [requireValue', Except.ok.injEq] at hv
    subst hv
    rw [h w rfl]
    rfl

/-- The copy succeeds the same on extending bytes: each read the same where the run reads, each
other step the same term. -/
theorem selectFormR_mono {F : DecodeFeatures} {b b' : ByteArray} (hb : Extends b b') :
    RO (selectFormR F b) (selectFormR F b') := by
  unfold selectFormR
  refine RO.bind (RO.req fun v h => parsePrefixes_ext hb h) ?_
  rintro ⟨prefixes, position⟩
  refine RO.bind (RO.req fun v h => hb _ _ h) ?_
  intro first
  repeat (first
    | exact RO.refl _
    | exact RO.req (fun v h => hb _ _ h)
    | refine RO.ite ?_ ?_
    | refine RO.bind ?_ (fun _ => ?_))

/-- **The selector reads within what it decodes**: bytes that extend `b` (reading the same wherever
`b` reads) select the form `b` selects. -/
theorem selectForm_ext {F : DecodeFeatures} {b b' : ByteArray} (hb : Extends b b') {f : Form}
    (h : selectForm F b = .ok f) : selectForm F b' = .ok f := by
  rw [selectForm_eq] at h ⊢
  exact selectFormR_mono hb f h

/-- Bytes followed by more bytes extend them. -/
theorem byteAt_append {l t : List UInt8} : Extends ⟨l.toArray⟩ ⟨(l ++ t).toArray⟩ := by
  intro p v h
  have key : ∀ (bs : List UInt8) (p : Nat), byteAt ⟨bs.toArray⟩ p = (bs[p]?).map UInt8.toNat := by
    intro bs p
    unfold byteAt
    by_cases hp : p < bs.length
    · rw [getElem?_pos (c := (⟨bs.toArray⟩ : ByteArray)) (h := by simpa [ByteArray.size] using hp),
        List.getElem?_eq_getElem hp]
      rfl
    · rw [getElem?_neg (c := (⟨bs.toArray⟩ : ByteArray)) (h := by simpa [ByteArray.size] using hp),
        List.getElem?_eq_none (by omega)]
  rw [key] at h ⊢
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp : p < l.length := (List.getElem?_eq_some_iff.mp hw).1
  rw [List.getElem?_append_left hp, hw]
  rfl

end SelectorReads


/-! ## Reading a section's bytes -/

/-- A byte of a mapping whose page is executable reads, for execution, as the byte there. -/
theorem readByte?_execute {space : AddressSpace} {backing : BackingStore} {x : Nat}
    {m : AddressSpace.Mapping} (hm : space.mappingAt? x = some m)
    (hx : m.pagePermissions.execute = true) :
    space.readByte? backing .execute x = some (Memory.byte space backing x) := by
  obtain ⟨page, hp⟩ := Memory.backed_of_page_permissions (access := .execute) hx
  have hperm : m.permissions.execute = true := by
    revert hx
    unfold AddressSpace.Mapping.pagePermissions
    rw [hp]
    split <;> simp_all
  simp [AddressSpace.readByte?, AddressSpace.resolve, hm, hp, Memory.byte, Memory.location,
    AddressSpace.Permissions.allows, hperm]

/-- `readPrefix` of `n` bytes each of which is a user address reading as `f i`. -/
theorem readPrefix_of_bytes (space : AddressSpace) (backing : BackingStore) :
    ∀ (n a : Nat) (f : Nat → UInt8), (∀ i < n, AddressSpace.isUserAddress (a + i) = true ∧
      space.readByte? backing .execute (a + i) = some (f i)) →
    space.readPrefix backing .execute a n = ⟨(List.range n).map f, none⟩
  | 0, a, f, _ => rfl
  | n + 1, a, f, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have ih := readPrefix_of_bytes space backing n (a + 1) (fun i => f (i + 1)) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [← Nat.add_assoc, Nat.add_right_comm] at this)
    simp only [AddressSpace.readPrefix, h0.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0.2,
      ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem isUser_of_lt {x : Nat} (h : x < 2 ^ 47 - 4096) : AddressSpace.isUserAddress x = true :=
  decide_eq_true h

/-- A code byte of a section of an image whose code is in an address space: it is mapped, its
page executable, and it reads for execution as the section's byte. -/
theorem section_byte {img : Image KernelData} {k : KernelData} {sid : AddressSpaceId}
    {space : AddressSpace} (hc : CodeInSpace img k sid) (hs : k.space? sid = some space)
    {sec : ImageSection} (hsec : ∀ x ∈ sec.toCodeMap, x ∈ img.code)
    (hlim : sec.address.toNat + sec.bytes.size ≤ 2 ^ 47 - 4096) {j : Nat} (hj : j < sec.bytes.size) :
    ∃ m, space.mappingAt? (sec.address.toNat + j) = some m ∧ m.pagePermissions.execute = true ∧
      space.readByte? k.backing .execute (sec.address.toNat + j) = some (sec.bytes.getD j) := by
  obtain ⟨space', hs', hcode⟩ := hc
  rw [hs] at hs'
  cases hs'
  have hlen : sec.bytes.toList.length = sec.bytes.size := X86Proofs.chunked_toList_length _
  have hj' : j < sec.bytes.toList.length := by omega
  have hmem : (sec.address + BitVec.ofNat 64 j, sec.bytes.toList[j]) ∈ img.code :=
    hsec _ ((X86Proofs.mem_codeRange_iff _ _ _).2 ⟨⟨_, hj'⟩, rfl⟩)
  obtain ⟨-, m, hm, hexec, hbyte⟩ := hcode _ hmem
  have haddr : (sec.address + BitVec.ofNat 64 j).toNat = sec.address.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : sec.address.toNat + j < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt this]
  simp only [haddr] at hm hbyte
  refine ⟨m, hm, hexec, ?_⟩
  rw [readByte?_execute hm hexec, hbyte, X86Proofs.chunked_getElem_toList]

/-- **A section's bytes.** In an address space that holds an image's code, `n` bytes read for
execution within a section of the code are the section's, with no fault. -/
theorem readPrefix_section {img : Image KernelData} {k : KernelData} {sid : AddressSpaceId}
    {space : AddressSpace} (hc : CodeInSpace img k sid) (hs : k.space? sid = some space)
    {sec : ImageSection} (hsec : ∀ x ∈ sec.toCodeMap, x ∈ img.code)
    (hlim : sec.address.toNat + sec.bytes.size ≤ 2 ^ 47 - 4096) {a n : Nat}
    (hlo : sec.address.toNat ≤ a) (hhi : a + n ≤ sec.address.toNat + sec.bytes.size) :
    space.readPrefix k.backing .execute a n =
      ⟨(List.range n).map fun i => sec.bytes.getD (a - sec.address.toNat + i), none⟩ := by
  refine readPrefix_of_bytes space k.backing n a _ (fun i hi => ⟨isUser_of_lt (by omega), ?_⟩)
  obtain ⟨m, -, -, h⟩ := section_byte hc hs hsec hlim (j := a - sec.address.toNat + i) (by omega)
  rwa [show sec.address.toNat + (a - sec.address.toNat + i) = a + i by omega] at h

/-! ## The window in the launched space -/

/-! ## A table's values -/

/-- The values of a balanced table. -/
def tableVals : NatTable → List Nat
  | .nil => []
  | .node v l r => v :: (tableVals l ++ tableVals r)

/-- A table's entry is 0 (past its end) or one of its values. -/
theorem get_mem_vals : ∀ (t : NatTable) (k : Nat), t.get k = 0 ∨ t.get k ∈ tableVals t
  | .nil, _ => .inl rfl
  | .node v l r, 0 => .inr (List.mem_cons_self ..)
  | .node v l r, k + 1 => by
    simp only [NatTable.get]
    split
    · rcases get_mem_vals l (k / 2) with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    · rcases get_mem_vals r (k / 2) with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _ h))

end ProvableZdr.Linux.Decode
