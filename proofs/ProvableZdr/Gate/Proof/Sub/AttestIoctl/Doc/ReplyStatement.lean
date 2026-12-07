import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold

/-! # The NSM reply at the ioctl wrapper's RET, statement

The ATTEST arm's NSM ioctl (`call 0x4000e0` at `0x402efc`, SYSCALL `0x4000f6`, RET `0x4000f8`).
With result 0, at the wrapper's RET: the reply `raw` is in the reply buffer `0x44e040` and its
length in the header's `resp_len` (`[rsp+0x98] = 0x447a68`, read at `0x402f0a`); the session sends
the DOC frame of `raw`'s document when it has one; no PID-1 call completed since. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser

/-- The session sends the DOC frame whose body is `doc`. -/
def SendsDoc (h : List Edge) (doc : ByteArray) : Prop :=
  ∃ next, (monAt installed h).session.phase = .sending ⟨0x81, doc⟩ next

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
