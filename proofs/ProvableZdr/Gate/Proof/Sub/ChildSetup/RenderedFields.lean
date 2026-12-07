import ProvableZdr.Gate.Proof.Pid1Prov.ForkFill
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest
import ProvableZdr.Gate.Contracts.Wire.Memory
import ProvableZdr.Gate.Proof.ReceiveChunks

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser

/-- Each accepted REQ supplies both complete 512-byte fields to the formatter. -/
theorem forkRequestSize {h i req weights} (request : ChildFds.ForkRequest h i req weights) :
    req.size = 1024 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, path⟩ := request
  have opened {keys : Keys} {index : Nat} {f : Frame} {plain : ByteArray}
      (hit : openReq keys index f = some plain) : plain.size = 1024 := by
    unfold openReq at hit
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
    obtain ⟨_, g, value⟩ := hit
    by_cases valid : index < 2^64 && f.kind == 2 && f.body.size == 1048 &&
        f.body.extract 0 8 == Hpke.be 8 index
    · simp only [Bool.and_eq_true, beq_iff_eq] at valid
      have size := gcm_open_size value
      rw [ByteArray.size_extract, valid.1.2] at size
      exact size
    · simp [valid, guard, failure, Alternative.failure] at g
  have pathSize {keys wanted n fs plain} (p : RequestPath keys wanted n fs plain) : plain.size = 1024 := by
    induction p with
    | accept _ _ hit => exact opened hit
    | skip _ _ _ _ ih => exact ih
    | advance _ _ _ _ _ ih => exact ih
  exact pathSize (path [])

/-- Convert the PID-1 memory observation into the kernel's complete scalar write read. -/
theorem renderedInputAtWrite_of_bytes {h s w input fd count req} (inv : Invariant installed h s w)
    (write : Launch.PendingPipeWrite input fd count s) (size : count.toNat = (lines req).size)
    (stored : bytesAt s 0x447bb0 (lines req)) :
    s.external.currentSpace?.bind (fun sp => sp.readBytes s.external.backing 0x447bb0 count.toNat) =
      some (lines req).toList := by
  obtain ⟨c, _⟩ := write.call
  have bounds := write.countPos
  have page : 0x447bb0 + count.toNat ≤ (0x447bb0 / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    unfold BackingStore.pageSize; omega
  obtain ⟨space, _, _, mapped, _, _, _, _, _, _, accessible, _⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.bss_page_props)
      inv 0x447bb0 count.toNat (by decide) (by omega) (by omega) page
  have found : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have cur : s.external.currentTask? = some c.task := by simp [KernelData.currentTask?, c.selected, found]
  have vm : s.external.space? c.task.space = some space :=
    inv.endpoint.refined.machine.images.taskSpace c.task found ▸ mapped
  have current : s.external.currentSpace? = some space := by simp [KernelData.currentSpace?, cur, vm]
  let bytes := (List.range count.toNat).map (fun j => space.readByte s.external.backing (0x447bb0 + j))
  have read : space.readBytes s.external.backing 0x447bb0 count.toNat = some bytes := by
    simp [AddressSpace.readBytes, accessible, guard, pure, bind, Option.bind, bytes]
  have slice := Contracts.Wire.readBytes_slice (off := 0) found vm stored (by omega : 0 + count.toNat ≤ _) read
  rw [Nat.zero_add, size, ByteArray.extract_zero_size] at slice
  simp [current, read, ← slice, packed_list, octets]

end ProvableZdr.Gate.Proof.Sub.ChildSetup
