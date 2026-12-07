import ProvableZdr.Gate.Contracts.CallSetup.SealFrame

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Crypto

/-- The return-address store preserves every byte of each caller buffer
above the caller's stack pointer within the measured writable segment. -/
theorem call_preserves_buffer {h e im ret a b} (m : Control.MachineControl h e.before)
    (call : CryptoCall im e ret) (lo : reg e.before .rsp ≤ a) (hi : a+b.size ≤ 0x554728)
    (old : bytesAt e.before a b) : bytesAt e.after a b := by
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have vm : e.before.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have vm0 := (m.images.taskSpace ref.task pid) ▸ vm
  have push := call_push m call
  apply push.bytes pid vm _ old
  intro j within
  apply push.read
  intro i bound
  have stack := (call_stack m call).1
  have bottom : 0x4479b0 ≤ reg e.before .rsp := by rw [stack]; split <;> decide
  have top : reg e.before .rsp ≤ 0x4479d0 := by rw [stack]; split <;> decide
  have address : (pushAddr e.before + BitVec.ofNat 64 i).toNat = reg e.before .rsp - 8+i := by
    change ((e.before.regValue .rsp - 8)+BitVec.ofNat 64 i).toNat = _
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    change ((2^64-8+reg e.before .rsp)%2^64+i%2^64)%2^64 = _
    omega
  rw [selected_space ref,address]
  exact image_separate m.images vm0 (gateBss (by omega) (by omega)) (gateBss (by omega) (by omega)) (by omega)

end ProvableZdr.Gate.Proof.CallSetup
