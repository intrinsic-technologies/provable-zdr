import ProvableZdr.Gate.Contracts.Reply.SealOrigin
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.Arguments

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- Match the measured ABI buffers against the observed arguments at the same
entry, using their lengths and bytes. -/
theorem seal_arguments {s : KernelState} {args : Crypto.GcmInput} {key iv aad plain : ByteArray}
    (seen : Crypto.sealOp.observed s args) (dataAt : GcmArgs s key iv aad plain) :
    (⟨args.key.toArray⟩ : ByteArray) = key ∧ (⟨args.nonce.toArray⟩ : ByteArray) = iv ∧
      args.aad = aad ∧ args.data = plain := by
  obtain ⟨⟨k,n,kb,nb,ab,al,db,dl⟩,_⟩ := seen
  obtain ⟨k',n',kb',nb',ab',al',db',dl'⟩ := dataAt
  exact ⟨CallSetup.bytesAt_unique (k.trans k'.symm) kb kb',
    CallSetup.bytesAt_unique (n.trans n'.symm) nb nb',
    CallSetup.bytesAt_unique (al.symm.trans al') ab ab',CallSetup.bytesAt_unique (dl.symm.trans dl') db db'⟩

end ProvableZdr.Gate.Contracts.Reply
