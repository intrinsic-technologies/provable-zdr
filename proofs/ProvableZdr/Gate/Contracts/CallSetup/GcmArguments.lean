import ProvableZdr.Gate.Contracts.CallSetup.Arguments

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Crypto X86

/-- A region the gate can read into the byte array observed by the wrapper. -/
def inputReadable (s : KernelState) (space : AddressSpace) (a n : Nat) : Prop :=
  a+n ≤ AddressSpace.userAddressLimit ∧
    ∀ i : Fin n, (space.readByte? s.external.backing .read (a+i.val)).isSome

/-- The five GCM call sites use the same SysV argument order. The key and nonce
vectors contain the bytes of the selected process; AAD may be empty. -/
theorem gcm_arguments {s : KernelState} {task : Task} {space : AddressSpace}
    (pid : s.external.task? pid1 = some task) (vm : s.external.space? task.space = some space)
    (key : inputReadable s space (reg s .rdi) 16)
    (nonce : inputReadable s space (reg s .rsi) 12)
    (ad : inputReadable s space (reg s .rdx) (reg s .rcx))
    (msg : inputReadable s space (reg s .r8) (reg s .r9)) :
    ∃ a : GcmInput, GcmArgs s ⟨a.key.toArray⟩ ⟨a.nonce.toArray⟩ a.aad a.data := by
  obtain ⟨k,hk,bk⟩ := observed_bytes pid vm _ _ key.1 key.2
  obtain ⟨iv,hi,bi⟩ := observed_bytes pid vm _ _ nonce.1 nonce.2
  obtain ⟨aad,ha,ba⟩ := observed_bytes pid vm _ _ ad.1 ad.2
  obtain ⟨buf,hb,bb⟩ := observed_bytes pid vm _ _ msg.1 msg.2
  exact ⟨⟨⟨k.data,hk⟩, ⟨iv.data,hi⟩, aad, buf⟩, hk, hi, bk, bi, ba, ha.symm, bb, hb.symm⟩

end ProvableZdr.Gate.Proof.CallSetup
