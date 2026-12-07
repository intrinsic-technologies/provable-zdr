import ProvableZdr.Gate.Proof.Crypto.History

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The ATTEST public-key CALL returns the SEC1 bytes through its output
argument. Use the public operation's contract at this measured invocation. -/
theorem attest_public_result {pre post e t w seed key}
    (publicCall : Crypto.AtCall Crypto.publicOp)
    (inv : Invariant installed (pre ++ e :: post) t w)
    (site : e.before.RIP = 0x40191a) (call : CryptoCall .p256 e 0x40191f)
    (inside : ∀ z ∈ post, ¬ (ParentUser z.before ∧ z.before.RIP.toNat = 0x40191f ∧
      reg z.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40191f ∧ reg t .rsp = reg e.before .rsp)
    (image : ImageCertificate .p256) (seen : Crypto.publicOp.observed e.after seed)
    (encoded : Hpke.publicKey seed = some key) :
    success t ∧ wordAt t (reg e.after .rcx) key.size ∧ bytesAt t (reg e.after .rcx + 8) key := by
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x40191a → r.2.1 = 0x101d10 := by decide +kernel
  have entry := row _ call.call (by rw [site]; rfl)
  have result := Crypto.AtCall.resultOfHistory .publicKey publicCall inv (by rw [site]; decide)
    call entry inside returned image seed seen
  change Crypto.p256Result e.after t (Hpke.publicKey seed) at result
  simpa only [encoded, Crypto.p256Result] using result

end ProvableZdr.Gate.Contracts.Wire
