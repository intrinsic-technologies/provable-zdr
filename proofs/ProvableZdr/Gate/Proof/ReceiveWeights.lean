import ProvableZdr.Gate.Proof.ReceiveArgs

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The caller's weights key, chunk nonce and ciphertext, together with the
SysV operands at the measured decrypt instruction. -/
structure WeightsCaller (s : KernelState) (key : ByteArray) (j : Nat) (chunk : ByteArray) : Prop where
  keySize : key.size = 16
  keyBytes : bytesAt s 0x4510a0 key
  nonceBytes : bytesAt s (Control.phaseSP + 0x1e0) (nonce 0 j)
  dataBytes : bytesAt s 0x4510c0 chunk
  size : chunk.size = chunkSize j + 16
  keyPtr : reg s .rdi = 0x4510a0
  noncePtr : reg s .rsi = Control.phaseSP + 0x1e0
  aadPtr : reg s .rdx = 0x4070d0
  aadLen : reg s .rcx = 8
  dataPtr : reg s .r8 = 0x4510c0
  dataLen : reg s .r9 = chunk.size

/-- At the WEIGHTS call the external routine sees the entire ciphertext,
including its tag, and decrypts in place at the start of the receive buffer. -/
theorem weights_observed {h} {e : Edge} {key j chunk} (machine : Control.MachineControl h e.before)
    (call : CryptoCall .aesGcm e 0x40139d) (pc : e.before.RIP = 0x401398)
    (args : WeightsCaller e.before key j chunk) {a : Crypto.GcmInput}
    (seen : Crypto.openOp.observed e.after a) :
    (⟨a.key.toArray⟩ : ByteArray) = key ∧ (⟨a.nonce.toArray⟩ : ByteArray) = nonce 0 j ∧
    a.aad = "zdr-w/v1".toUTF8 ∧ a.data = chunk ∧ reg e.after .r8 = 0x4510c0 := by
  have site : 0x4011b1 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat ≤ 0x4057e4 := by rw [pc]; decide
  have push := CallSetup.call_push machine call
  obtain ⟨ks,ns,keyRead,ivRead,aadRead,aadLen,dataRead,dataLen⟩ := seen
  have addr := (push.registers .r8 (by decide)).trans args.dataPtr
  rw [push.registers .rdi (by decide),args.keyPtr] at keyRead
  rw [push.registers .rsi (by decide),args.noncePtr] at ivRead
  rw [push.registers .rdx (by decide),args.aadPtr] at aadRead
  rw [addr] at dataRead
  have keyBytes := phase_call_bytes machine call site (.inr ⟨by decide,by rw [args.keySize]; decide⟩) args.keyBytes
  have nonceSize : (nonce 0 j).size = 12 := by simp [nonce,be_size]
  have ivBytes := phase_call_bytes machine call site (.inr ⟨by decide,by rw [nonceSize]; decide⟩) args.nonceBytes
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have label := label_at machine.images (Option.get_mem ref.present) .weights
  have labelBytes := phase_call_bytes machine call site (.inl ⟨by decide,by decide⟩) label
  have ceiling : 0x4510c0 + chunk.size ≤ 0x554728 := by
    rw [args.size]; unfold chunkSize; split <;> decide
  have dataBytes := phase_call_bytes machine call site (.inr ⟨by decide,ceiling⟩) args.dataBytes
  exact ⟨CallSetup.bytesAt_unique (ks.trans args.keySize.symm) keyRead keyBytes,
    CallSetup.bytesAt_unique (ns.trans nonceSize.symm) ivRead ivBytes,
    CallSetup.bytesAt_unique (aadLen.symm.trans ((push.registers .rcx (by decide)).trans args.aadLen)) aadRead labelBytes,
    CallSetup.bytesAt_unique (dataLen.symm.trans ((push.registers .r9 (by decide)).trans args.dataLen)) dataRead dataBytes,
    addr⟩

/-- At the first WEIGHTS return, match the in-place output and the checkpoint
header check to the frozen protocol operation, including the shorter final chunk. -/
theorem weights_open_history {pre post e t w key j chunk} (inv : Invariant installed (pre ++ e :: post) t w)
    (call : CryptoCall .aesGcm e 0x40139d) (pc : e.before.RIP = 0x401398)
    (inside : ∀ edge ∈ post, ¬ (ParentUser edge.before ∧ edge.before.RIP.toNat = 0x40139d ∧
      reg edge.before .rsp = reg e.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40139d ∧ reg t .rsp = reg e.before .rsp)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    (args : WeightsCaller e.before key j chunk) (index : j < chunkCount)
    (plain : ByteArray) (length : plain.size = chunkSize j) :
    openChunk key j chunk = some plain ↔ success t ∧ bytesAt t 0x4510c0 plain ∧
      (j ≠ 0 ∨ plain.extract 0 Llama2c.hdrLen = octets Llama2c.header) := by
  obtain ⟨old,archived⟩ := inv.prefix pre.length e (by simp)
  have before : Invariant installed pre e.before old := by simpa using archived
  have row : ∀ r ∈ ReleasePC.cryptoCalls, r.1 = 0x401398 → r.2.1 = 0x30001240 := by decide +kernel
  have entry := row _ call.call (by rw [pc]; rfl)
  have site : e.before.RIP.toNat ∈ Crypto.openOp.sites := by rw [pc]; decide
  obtain ⟨a,seen⟩ := (auth.1 before.reached before site call entry).2.1
  have actual := openReturn (Crypto.AtCall.resultOfHistory .openGcm auth inv site call entry inside returned cert a seen)
  obtain ⟨k,n,ad,d,buffer⟩ := weights_observed before.endpoint.refined.machine call pc args seen
  exact weights index args.size (by simpa only [buffer,k,n,ad,d] using actual) plain length

end ProvableZdr.Gate.Proof.Receive
