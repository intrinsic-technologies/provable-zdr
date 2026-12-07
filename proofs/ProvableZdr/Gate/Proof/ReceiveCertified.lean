import ProvableZdr.Gate.Proof.ReceiveWeights
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.Certificates

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser

theorem certified_weights_open {pre post e t w key j chunk} (inv : Invariant installed (pre ++ e :: post) t w)
    (call : CryptoCall .aesGcm e 0x40139d) (pc : e.before.RIP = 0x401398)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40139d ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40139d ∧ reg t .rsp = reg e.before .rsp)
    (auth : Crypto.AtCall Crypto.openOp)
    (args : WeightsCaller e.before key j chunk) (index : j < chunkCount)
    (plain : ByteArray) (length : plain.size = chunkSize j) :
    openChunk key j chunk = some plain ↔ success t ∧ bytesAt t 0x4510c0 plain ∧
      (j ≠ 0 ∨ plain.extract 0 Llama2c.hdrLen = octets Llama2c.header) := by
  exact weights_open_history inv call pc inside returned Crypto.aesGcmCertificate auth args index plain length

end ProvableZdr.Gate.Proof.Receive
