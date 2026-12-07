import ProvableZdr.Gate.Contracts.CallSetup.Environment
import ProvableZdr.Gate.Contracts.CallSetup.Arguments

namespace ProvableZdr.Gate.Proof.CallSetup

set_option maxRecDepth 8192
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs X86 Crypto

/-- Read-only gate constants used by the measured extract, expand and GCM sites. -/
def gateLiterals : List (Nat × ByteArray) :=
  [(0x407267, "HPKE-v1".toUTF8), (0x407275, Hpke.kem), (0x407292, Hpke.suite),
   (0x40726e, "eae_prk".toUTF8), (0x40727a, "shared_secret".toUTF8),
   (0x407287, "psk_id_hash".toUTF8), (0x40729c, "info_hash".toUTF8),
   (0x4072a5, "secret".toUTF8), (0x4072ab, "key".toUTF8),
   (0x4072ae, "base_nonce".toUTF8), (0x4072b8, "exp".toUTF8), (0x4072d5, "sec".toUTF8),
   (0x4072bb, "zdr-gate/v1".toUTF8), (0x4072c6, "zdr-gate/v1 req".toUTF8),
   (0x4072d8, "zdr-gate/v1 rep".toUTF8), (0x4070d0, "zdr-w/v1".toUTF8)]

private def rodata : LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩

private theorem image_literals : ∀ row ∈ gateLiterals,
    0x407000 ≤ row.1 ∧ row.1 + row.2.size ≤ 0x407318 ∧
    ∀ i : Fin row.2.size, Qemu.image.byte (0x2a000 + (row.1 - 0x407000 + i.val)) = row.2.data[i] := by
  decide +kernel

/-- These are the actual PID-1 bytes after every crypto CALL, including the
gate-specific HPKE suite IDs. The read uses the address space and backing
of the callee entry, after the hardware's return-address write. -/
theorem call_literal {h e im ret} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret)
    {addr : Nat} {data : ByteArray} (member : (addr,data) ∈ gateLiterals) :
    bytesAt e.after addr data := by
  obtain ⟨lo, top, value⟩ := image_literals _ member
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have tables := (call_push m call).tables
  have pid' : e.after.external.task? pid1 = some ref.task := by rw [tables]; exact pid
  have vm' : e.after.external.space? ref.task.space = some ref.space := by rw [tables]; exact vm
  have seg : rodata ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have immutableBytes := call_images m call ref rodata seg (by decide +kernel)
  have exactByte (i : Fin data.size) :
      ref.space.readByte? e.after.external.backing .read (addr+i.val) = some data.data[i] := by
    have hi := i.isLt
    change 0x407000 ≤ addr at lo
    change addr + data.size ≤ 0x407318 at top
    have rd := immutableBytes (addr-0x407000+i.val) (by change _ < 0x318; omega)
    change (snapshot ref.space e.after.external.backing)[BitVec.ofNat 64 (0x407000 + (addr-0x407000+i.val))]? =
      some (Qemu.image.byte (0x2a000 + (addr-0x407000+i.val))) at rd
    rw [show 0x407000 + (addr-0x407000+i.val) = addr+i.val by omega, value i] at rd
    have natEq : (BitVec.ofNat 64 (addr+i.val)).toNat = addr+i.val := Nat.mod_eq_of_lt (by omega)
    simpa only [snapshot_low _ (by rw [natEq]; omega) (Or.inr (by rw [natEq]; omega)), natEq] using rd
  have full := (readPrefix_bytes (space := ref.space) (backing := e.after.external.backing) data.data.toList addr).2
    (fun i => by
      have hi : i.val < data.size := by change i.val < data.data.size; simpa only [Array.length_toList] using i.isLt
      refine ⟨decide_eq_true (show addr+i.val < 2^47-4096 by change addr+data.size ≤ 0x407318 at top; omega), ?_⟩
      change ref.space.readByte? e.after.external.backing .read (addr+i.val) = some data.data.toList[i.val]
      rw [Array.getElem_toList]
      exact exactByte ⟨i.val,hi⟩)
  change (ref.space.readPrefix e.after.external.backing .read addr data.data.toList.length).bytes = _ at full
  rw [Array.length_toList] at full
  change memory e.after pid1 addr data.data.size = some data
  simp only [memory, pid', bind, Option.bind, vm', full, Array.length_toList, BEq.rfl]
  simp [guard, octets]

end ProvableZdr.Gate.Proof.CallSetup
