import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRun
import ProvableZdr.Gate.CryptoBridge.AesGcm.Preservation
import ProvableZdr.Gate.Proof.Crypto.Slices
import AesGcm.Proofs.CFG.Refine.Lemma.Region

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open _root_.AesGcm.Spec.Program Prelude Proof Spec Spec.Gate

/-- Evaluate the lifted program with only the bytes observed in PID 1.
In particular the bare machine's private paging structures need not be data. -/
noncomputable def watchedRAM (r : RamState) (watch : BitVec 64 → Prop) : RamState := by
  classical
  exact {r with external := r.external.filter (fun a _ => decide (watch a))}

theorem watchedRAM_read {r : RamState} {watch : BitVec 64 → Prop} {a : BitVec 64}
    (watched : watch a) : (watchedRAM r watch).external[a]? = r.external[a]? := by
  classical
  change (r.external.filter (fun b _ => decide (watch b)))[a]? = _
  rw [Std.ExtHashMap.getElem?_filter']
  cases r.external[a]? <;> simp [watched]

theorem watchedRAM_present {r : RamState} {watch : BitVec 64 → Prop} {a : BitVec 64}
    (cell : (watchedRAM r watch).external[a]?.isSome) : watch a := by
  classical
  apply Classical.byContradiction
  intro outside
  change ((r.external.filter (fun b _ => decide (watch b)))[a]?).isSome at cell
  simp [outside] at cell

/-- Every byte of a bounded argument observed at entry belongs to the selected RAM view. -/
theorem _root_.ProvableZdr.Gate.Proof.Crypto.Footprint.coversObserved {s r im} {v : Crypto.EntryView s r}
    (fp : Crypto.Footprint v im)
    {base : Nat} {bs : ByteArray} (observed : bytesAt s base bs)
    (bounded : base + bs.size < 2^32) : v.Covers ⟨base, bs.size⟩ := by
  unfold bytesAt memory at observed
  simp only [v.pid, v.vm, bind, Option.bind] at observed
  let xs := (v.space.readPrefix s.external.backing .read base bs.size).bytes
  have full : octets xs = bs := by
    by_cases size : xs.length = bs.size
    · change (do guard (xs.length == bs.size); pure (octets xs)) = some bs at observed
      simpa [size, guard] using observed
    · change (do guard (xs.length == bs.size); pure (octets xs)) = some bs at observed
      simp [size, guard, failure] at observed
  have bytelist : xs = bs.data.toList := by simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) full
  have reads := (Crypto.readPrefix_bytes bs.data.toList base).mp (by simpa [xs] using bytelist)
  intro i
  have index : i.val < bs.size := i.isLt
  have addr : (BitVec.ofNat 64 (base + i.val)).toNat = base + i.val := Nat.mod_eq_of_lt (by omega)
  have found := (reads ⟨i.val, by simp [index]⟩).2
  apply fp.low
  · rw [addr]; omega
  · rw [addr]; exact Option.isSome_iff_exists.mpr ⟨_, found⟩

private theorem allocation_cover {s r} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    {region : MemoryRegion} (bounded : region.Bounded) (alloc : region.Allocated r.external)
    (apart : ∀ b : BitVec 64, region.Contains b.toNat → ¬ pageTables.Contains b.toNat) : v.Covers region := by
  intro i
  let a := BitVec.ofNat 64 (region.start+i.val)
  have total : region.start + region.size < 2^32 := bounded
  have idx := i.isLt
  have addr : a.toNat = region.start+i.val := Nat.mod_eq_of_lt (by omega)
  have mem : region.Contains a.toNat := by
    rw [addr]; change _ ≤ _ ∧ _ < _; omega
  have no := apart a mem
  change ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x3000) at no
  exact fp.ram a (by omega) (by omega) (Option.isSome_iff_exists.mpr (alloc a mem))

private theorem keep_alloc {r : RamState} {s region} (v : Crypto.EntryView s r)
    (cov : v.Covers region) (alloc : region.Allocated r.external) :
    region.Allocated (watchedRAM r v.watch).external := by
  intro a member
  obtain ⟨lo, hi⟩ := member
  let i : Fin region.size := ⟨a.toNat - region.start, by omega⟩
  have adr : BitVec.ofNat 64 (region.start+i.val) = a := by
    rw [show region.start+i.val = a.toNat from (by dsimp [i]; omega)]; simp
  rw [watchedRAM_read (adr ▸ cov i)]
  exact alloc a ⟨lo, hi⟩

private theorem keep_bytes {r : RamState} {s region bs} (v : Crypto.EntryView s r)
    (cov : v.Covers region) (old : region.HasBytes r.external bs) :
    region.HasBytes (watchedRAM r v.watch).external bs := by
  refine ⟨old.1, fun i => ?_⟩
  rw [watchedRAM_read (cov ⟨i.val, old.1 ▸ i.isLt⟩)]
  exact old.2 i

private theorem keep_word {r : RamState} {s region val} (v : Crypto.EntryView s r)
    (cov : v.Covers region) (old : region.Word64At r.external val) :
    region.Word64At (watchedRAM r v.watch).external val := by
  have word := _root_.AesGcm.CFG.Refine.bytes_of_word64At old
  refine ⟨old.1, Bytes.loadBytes64 (m := (watchedRAM r v.watch).external) ?_⟩
  intro i hi
  rw [← BitVec.ofNat_add, watchedRAM_read (cov ⟨i, old.1 ▸ hi⟩), BitVec.ofNat_add]
  exact word i hi

private theorem keep_image {s r} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (loaded : ProgramLoaded r) : ProgramLoaded (watchedRAM r v.watch) := by
  intro a b member
  obtain ⟨lo,hi⟩ := program_range ⟨b, member⟩
  have cell := loaded a b member
  exact (watchedRAM_read (fp.ram a (by omega) (.inr (by omega)) (by rw [cell]; rfl))).trans cell

private theorem keep_input {s r regNo n bs} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (observed : bytesAt s (reg s regNo) bs) (old : ValidInput (registerRegion r regNo n) r.external bs) :
    ValidInput (registerRegion r regNo n) (watchedRAM r v.watch).external bs := by
  refine ⟨old.1, old.2.1, keep_bytes v ?_ old.2.2⟩
  have size : bs.size = n := old.2.2.1
  have room : (r.regValue regNo).toNat + n < 2^32 := old.2.1
  have eq : reg s regNo = (r.regValue regNo).toNat := (congrArg BitVec.toNat (v.registers regNo)).symm
  have reads := fp.coversObserved observed (by rw [eq, size]; exact room)
  simpa [registerRegion, eq, size] using reads

private theorem keep_stack {s r read written n extra} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (space : 8 ≤ extra) (valid : Stack.Valid r n) (sep : MemorySeparation r read written n extra) :
    Stack.Valid (watchedRAM r v.watch) n := by
  have covers := allocation_cover v fp valid.1 valid.2.1 (by
    intro a member table
    apply sep.2.2.2 (Stack.region r n extra) (.head _) a _ (.inr table)
    simp only [Stack.region, Stack.returnAddressBytes, MemoryRegion.Contains] at member ⊢
    omega)
  exact ⟨valid.1, keep_alloc v covers valid.2.1, valid.2.2⟩

private theorem keep_return {s r} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (ret : ValidReturnAddress r) : ValidReturnAddress (watchedRAM r v.watch) := by
  obtain ⟨addr, word, low, outside⟩ := ret
  exact ⟨addr, keep_word v fp.returnSlot word, low, outside⟩

private theorem keep_buffer {s r cap bs} (v : Crypto.EntryView s r)
    (covered : v.Covers (InPlace.outputRegion r cap)) (old : InPlace.ValidBuffer r bs cap) :
    InPlace.ValidBuffer (watchedRAM r v.watch) bs cap := by
  refine ⟨⟨old.1.1, old.1.2.1, keep_alloc v covered old.1.2.2⟩, old.2.1, keep_bytes v ?_ old.2.2⟩
  intro i
  exact covered ⟨i.val, Nat.lt_of_lt_of_le i.isLt old.2.1⟩

/-- Restricting the logical RAM to the gate's observed bytes preserves the
entire raw validity predicate for either entry, including the seventh seal
argument, both immutable image sections and the callee's stack. -/
theorem watched_valid (w : Wrapper) {s r} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (x : (Crypto.operation w).1) (image : (Crypto.operation w).2.image = .aesGcm)
    (entry : s.RIP.toNat = (Crypto.operation w).2.entry) (observed : (Crypto.operation w).2.observed s x)
    (valid : (Crypto.operation w).2.valid r x) : (Crypto.operation w).2.valid (watchedRAM r v.watch) x := by
  cases w <;> try contradiction
  case openGcm =>
    obtain ⟨_, _, key, nonce, aad, _⟩ := observed
    have pc : s.RIP.toNat = 0x30001240 := entry
    refine ⟨valid.directionFlagUnset, keep_image v fp valid.programLoaded, valid.entry,
      valid.associatedDataLengthArgumentMatchesData, valid.lengthArgumentMatchesBuffer,
      keep_input v fp key valid.keyInMemory, keep_input v fp nonce valid.nonceInMemory,
      keep_input v fp aad valid.associatedDataInMemory, keep_buffer v ?_ valid.outputInMemory,
      keep_stack v fp (by decide) valid.stack valid.separation, valid.separation, keep_return v fp valid.returnAddress⟩
    simpa [InPlace.outputRegion, registerRegion, CryptoImage.output, pc, ← v.registers, valid.lengthArgumentMatchesBuffer]
      using fp.output
  case sealGcm =>
    obtain ⟨⟨_, _, key, nonce, aad, _⟩, capRead⟩ := observed
    have pc : s.RIP.toNat = 0x30001380 := entry
    have capSize : (littleBytes 8 (x.data.size+16)).size = 8 := Crypto.littleBytes_size ..
    have capBound : (r.regValue .rsp).toNat + 8 + 8 < 2^32 := valid.capacityArgumentOnStack.1
    have cap := fp.coversObserved capRead (by rw [capSize]; simpa [reg, v.registers] using capBound)
    have capCover : v.Covers (stackArgumentRegion r) := by
      simpa [stackArgumentRegion, capSize, reg, v.registers] using cap
    refine ⟨valid.directionFlagUnset, keep_image v fp valid.programLoaded, valid.entry,
      valid.associatedDataLengthArgumentMatchesData, valid.lengthArgumentMatchesBuffer,
      ⟨valid.capacityArgumentOnStack.1, keep_word v capCover valid.capacityArgumentOnStack.2⟩,
      keep_input v fp key valid.keyInMemory, keep_input v fp nonce valid.nonceInMemory,
      keep_input v fp aad valid.associatedDataInMemory, keep_buffer v ?_ valid.outputInMemory,
      keep_stack v fp (by decide) valid.stack valid.separation, valid.separation, keep_return v fp valid.returnAddress⟩
    simpa [InPlace.outputRegion, registerRegion, CryptoImage.output, pc, ← v.registers, valid.lengthArgumentMatchesBuffer]
      using fp.output

/-- Filtering memory to watched bytes keeps the return address encoded at RSP. -/
theorem watched_boundary {s r} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (ret : ValidReturnAddress r) : returnBoundary (watchedRAM r v.watch) = returnBoundary r := by
  obtain ⟨addr, word, _, _⟩ := ret
  have original := _root_.AesGcm.CFG.Refine.memLoad_of_word64At word
  have filtered := _root_.AesGcm.CFG.Refine.memLoad_of_word64At (keep_word v fp.returnSlot word)
  have reads := filtered.trans original.symm
  simp only [show (Stack.returnSlot r).start = (stackPtr r).toNat from rfl,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at reads
  exact congrArg (fun pc => (⟨pc, stackPtr r + 8⟩ : ReturnBoundary)) reads

/-- The restricted lifted execution returns to the selected RAM caller's boundary. -/
theorem watched_boundary_execution (w : Wrapper) {s r} (v : Crypto.EntryView s r) (fp : Crypto.Footprint v .aesGcm)
    (x : (Crypto.operation w).1) (image : (Crypto.operation w).2.image = .aesGcm)
    (entry : s.RIP.toNat = (Crypto.operation w).2.entry) (observed : (Crypto.operation w).2.observed s x)
    (valid : (Crypto.operation w).2.valid r x) :
    ∃ out, _root_.AesGcm.Proofs.Machine.LIR.program.Exec
      (_root_.AesGcm.CFG.Lift.dialect Extracted.programImage)
      ⟨_root_.AesGcm.Proofs.Machine.LIR.lifted.locationOf (entryLabel w) (watchedRAM r v.watch), []⟩ out ∧
      OutputBoundary (returnBoundary r) out := by
  have ret : ValidReturnAddress r := by
    cases w <;> first | contradiction | exact valid.returnAddress
  rw [← watched_boundary v fp ret]
  exact lifted_boundary_run w x image (watched_valid w v fp x image entry observed valid)

end ProvableZdr.Gate.CryptoBridge.AesGcm
