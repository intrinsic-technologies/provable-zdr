import ProvableZdr.Gate.Proof.EngineProjection.ReadPrefixCopy
import LinuxUserProofs.VM.Readv

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection LinuxUser.Syscalls.Files

/-- A nonempty scatter copy only needs writable memory up to the chosen count.
A later buffer may start on a read-only mapping, including when an earlier buffer was short. -/
theorem scatterWritablePrefix {t sp} (regions : FileRegions sp) (buffers : List Iovec)
    (ranges : ∀ b ∈ buffers, AddressSpace.isUserRange b.address b.length = true)
    {k : KernelData} (row : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (allocated : MappedPagesAllocated sp k.backing) (bytes : List UInt8)
    (bound : bytes.length ≤ iovecsAccessible sp k .write buffers) :
    ∃ backing, writeIovecBytes k buffers bytes = some {k with backing} := by
  induction buffers generalizing k bytes with
  | nil => exact ⟨_,rfl⟩
  | cons b rest ih =>
    cases bytes with
    | nil => exact ⟨_,rfl⟩
    | cons byte bytes =>
      have user := ranges b List.mem_cons_self
      let addr := BitVec.ofNat 64 b.address
      have address : addr.toNat = b.address := by
        have limit := (Bool.and_eq_true_iff.mp user).1
        change decide (b.address ≤ AddressSpace.userAddressLimit) = true at limit
        have small : b.address < 2^64 := Nat.lt_of_le_of_lt (of_decide_eq_true limit) (by decide)
        exact Nat.mod_eq_of_lt small
      have selected : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,row,space]
      have le := readPrefix_length sp k.backing .write b.length b.address
      have head : ((byte :: bytes).take b.length).length ≤ (sp.readPrefix k.backing .write b.address b.length).bytes.length := by
        simp only [iovecsAccessible] at bound
        split at bound <;> simp only [List.length_take] <;> omega
      have wrote := writes addr b.length regions selected allocated (address ▸ user)
        ((byte :: bytes).take b.length) (by simp only [List.length_take]; omega) (address ▸ head)
      rw [address] at wrote
      obtain ⟨written,actual⟩ := Option.isSome_iff_exists.mp wrote
      have copied := regions.privateReadOnly.copyToUser row space b.address ((byte :: bytes).take b.length)
      rw [actual] at copied
      have tail : ((byte :: bytes).drop b.length).length ≤ iovecsAccessible sp {k with backing := written} .write rest := by
        rw [iovecsAccessible_of_backing]
        simp only [iovecsAccessible] at bound
        split at bound <;> simp only [List.length_drop] <;> omega
      have cursor := writeBytes_nextPage actual
      have allocated' : MappedPagesAllocated sp written := fun v m id mapped backed => by
        simpa only [BackingStore.allocated,cursor] using allocated v m id mapped backed
      simpa only [writeIovecBytes,copied,Option.map_some,Option.bind_eq_bind,Option.bind_some] using
        ih (fun x hx => ranges x (List.mem_cons_of_mem _ hx)) (k := {k with backing := written})
          row space allocated' _ tail

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
