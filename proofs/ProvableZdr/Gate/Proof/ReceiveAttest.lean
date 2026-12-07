import ProvableZdr.Gate.Proof.ReceiveBuffer
import ProvableZdr.Gate.Contracts.CallSetup.Scalar

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Apply the certified scalar routine to the actual 32 bytes in the
dispatcher seed slot immediately before this CALL. -/
theorem attest_scalar_of_buffer {h after callEdge t w} {seed : ByteArray}
    (inv : Invariant installed (h ++ callEdge :: after) t w)
    (size : seed.size = 32) (buffer : bytesAt callEdge.before 0x4479f0 seed)
    (call : CryptoCall .p256 callEdge 0x40154c) (pc : callEdge.before.RIP = 0x401547)
    (inside : ∀ e ∈ after, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = 0x40154c ∧
      reg e.before .rsp = reg callEdge.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40154c ∧ reg t .rsp = reg callEdge.before .rsp)
    (cert : ImageCertificate .p256) (auth : Crypto.AtCall Crypto.secretOp) :
    (match Standards.SECG.ECC.Keys.decodeSecret Hpke.domain seed with
     | none => ¬ success t
     | some _ => success t ∧ wordAt t 0x447bb0 32 ∧ bytesAt t (0x447bb0+8) seed) := by
  obtain ⟨old,snapshot⟩ := inv.prefix h.length callEdge (by simp)
  have before : Invariant installed h callEdge.before old := by change Invariant installed ((h ++ callEdge :: after).take h.length) callEdge.before old at snapshot; simpa using snapshot
  have m := before.endpoint.refined.machine
  have site : 0x4011b1 ≤ callEdge.before.RIP.toNat ∧ callEdge.before.RIP.toNat ≤ 0x4057e4 := by
    rw [pc]; decide
  have pushedBytes := phase_call_bytes m call site (.inr ⟨by decide, by rw [size]; decide⟩) buffer
  have frame := CallSetup.scalar_frame m call pc
  have seen := CallSetup.secret_observed frame size pushedBytes
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401547 → r.2.1 = 0x1019f0 := by decide +kernel
  have entry := row _ call.call (by rw [pc]; rfl)
  have result := Crypto.AtCall.resultOfHistory .secretKey auth inv (by rw [pc]; decide)
    call entry inside returned cert seed seen
  change Crypto.p256Result callEdge.after t _ at result
  cases valid : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain seed <;>
    simpa only [valid,Option.map_none,Option.map_some,Crypto.p256Result,frame.output,size] using result

end ProvableZdr.Gate.Proof.Receive
