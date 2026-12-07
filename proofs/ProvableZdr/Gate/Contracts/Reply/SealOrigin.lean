import ProvableZdr.Gate.Contracts.CallSetup.Stack
import ProvableZdr.Gate.Proof.Certificates
import ProvableZdr.Gate.Proof.Receive

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs.Bridge

/-- The CALL and its exact intervening edges before the first hardware return. -/
structure ReturnedSeal (call : Edge) (body : List Edge) (result : KernelState) (args : Crypto.GcmInput) : Prop where
  caller : call.before.RIP.toNat = ReleasePC.replyAES
  issued : CryptoCall .aesGcm call 0x4065a4
  entry : call.after.RIP.toNat = Crypto.sealOp.entry
  slot : reg call.after .rsp = 0x4479a8
  word : memory call.after pid1 0x4479a8 8 = some (octets (Hpke.be 8 0x4065a4).toList.reverse)
  observed : Crypto.sealOp.observed call.after args
  first : ∀ e ∈ body, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = 0x4065a4 ∧
    reg e.before .rsp = reg call.before .rsp)
  returned : ParentUser result ∧ result.RIP.toNat = 0x4065a4 ∧ reg result .rsp = reg call.before .rsp

end ProvableZdr.Gate.Contracts.Reply
