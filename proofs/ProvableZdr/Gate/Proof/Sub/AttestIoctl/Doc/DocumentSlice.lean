import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentSlicePath
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerWords
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Pure

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentSlice
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Sub.Kept Caller

private def row := Caller.retRow 0x40304d [0x40635f, 0x40639b] 0x403052

private theorem closed : row.closed = true := by
  apply Row.closed_of_live (by decide +kernel) (by decide +kernel)
  decide +kernel

theorem segment : Seg5 := by
  intro h s w inv sel pc chain
  apply Caller.after_return (@reached) (fun iv active first sitePrefix =>
    Caller.entry (site := 0x40304d) (rets := [0x40635f, 0x40639b]) closed
      (by decide +kernel) (by decide +kernel) iv active first sitePrefix)
    inv sel (BitVec.eq_of_toNat_eq pc) chain
  intro pre t v iv active walk u snap
  have machine := iv.endpoint.refined.machine
  obtain ⟨mem, _, di, nonzero, si, endPos, bound, r14, dx⟩ := values walk
  refine ⟨fun a within => (mem.byte a).trans (snap.bytes a within),
    by rw [di, snap.rbx], ?_, ?_, ?_⟩
  · intro ptr word
    have load := snap.wordLoad machine active (a := 0x447b10) (by unfold WordSlot; decide) word
    exact ⟨fun zero => nonzero (load.trans (by rw [zero]; rfl)), si.trans load⟩
  · intro pos len p l
    have p' := snap.wordLoad machine active (by unfold WordSlot; decide) p
    have l' := snap.wordLoad machine active (by unfold WordSlot; decide) l
    exact congrArg BitVec.toNat (p'.symm.trans (endPos.trans l'))
  · intro len l
    have load := snap.wordLoad machine active (by unfold WordSlot; decide) l
    refine ⟨?_, r14.trans load, dx.trans load⟩
    calc len % 2^64 = (memLoad t.external 0x447b18 64).toNat := (congrArg BitVec.toNat load).symm
         _ < 0x363a := bound

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentSlice
