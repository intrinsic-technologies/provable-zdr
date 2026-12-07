import ProvableZdr.Gate.Proof.Sub.SealSite.FrameRecord
import ProvableZdr.Gate.Proof.Sub.GenModel.BlockedShown

/-! `FrameWriteSource` (`Cut/RestSources.lean`): before each frame
write the monitor is sending a frame whose encoding is in the record at `0x5510e1`, its length in the
register that becomes the write's RDX: R15 at `0x400d88` (DOC), RDX at `0x400e5f` (READY), `0x400f76`
(REPLY), `0x401074` and `0x401163` (FAIL). Each clause is `SendingAt h s len` unfolded.

Premises:
* `DocRecordAt` (attest arm), `ReadyRecordAt` (READY arm), `FailEntrySending` (read site, request
  and weights arms, `LoadFailReady`): the frame record at the record's last write.
* `release_sending_apart`'s premises for the REPLY write.
* `PartsOfInv`: `Sub.Kept.parts_of_inv`; `BlockedShownByResume`:
  `Sub.GenModel.blockedShownByResume`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Machine X86.UserProcess X86Proofs
  X86Proofs.Lift CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept

/-- **FrameWriteSource**, with each part's premises. -/
theorem frame_write_source (apart : PhaseSaveApart)
    (origin : ReplyReturnOrigin) (noFail : ReplyNoFailExit)
    (coverage : CallSetup.GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (table : SelectedTable) (frame : FramePointerAtHeader) (plain : ReplyPlaintext)
    (nsmSite : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    (seals : Crypto.AtCall Crypto.sealOp)
    (entry : FailEntrySending) (ready : ReadyRecordAt) (doc : DocRecordAt) :
    ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
      (s.RIP.toNat = 0x400d88 →
        ∃ f next, (monAt installed h).session.phase = .sending f next ∧
          bytesAt s 0x5510e1 f.encode ∧ s.regValue .r15 = BitVec.ofNat 64 f.encode.size) ∧
      (s.RIP.toNat ∈ [0x400e5f, 0x400f76, 0x401074, 0x401163] →
        ∃ f next, (monAt installed h).session.phase = .sending f next ∧
          bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size) := by
  intro h s w inv _ sel
  have parts : PartsOfInv := fun inv => parts_of_inv inv
  refine ⟨fun pc => doc_write_sending parts doc inv sel (BitVec.eq_of_toNat_eq pc), fun pc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc | pc | pc
  · exact ready_write_sending parts ready inv sel (BitVec.eq_of_toNat_eq pc)
  · exact release_write_sending apart origin noFail coverage machine table frame plain nsmSite attest
      seals Sub.GenModel.blockedShownByResume inv sel (BitVec.eq_of_toNat_eq pc)
  · exact fail_write_sending parts coverage entry inv sel (by simp [pc])
  · exact fail_write_sending parts coverage entry inv sel (by simp [pc])

end Sub.SealSite
end ProvableZdr.Gate.Proof
