import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AttestationKeyPath
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerWords
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Pure

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AttestationKey
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Sub.Kept Caller

private def row := Caller.retRow 0x402f84 [0x4060bd] 0x402f89

private theorem closed : row.closed = true := by
  apply Row.closed_of_live (by decide +kernel) (by decide +kernel)
  decide +kernel

theorem segment : Seg2 := by
  intro h s w inv sel pc chain
  apply Caller.after_return (@reached) (fun iv active first sitePrefix =>
    Caller.entry (site := 0x402f84) (rets := [0x4060bd]) closed
      (by decide +kernel) (by decide +kernel) iv active first sitePrefix)
    inv sel (BitVec.eq_of_toNat_eq pc) chain
  intro pre t v iv active walk u snap
  have machine := iv.endpoint.refined.machine
  obtain ⟨mem, bx, di, si, nonzero, length, cmp⟩ := values walk
  refine ⟨⟨fun a within => (mem.byte a).trans (snap.bytes a within), bx.trans snap.rbx, di, si⟩,
    ?_, ?_, ?_⟩
  · intro ptr word zero
    subst ptr
    exact nonzero (snap.wordLoad machine active (by unfold WordSlot; decide) word)
  · exact snap.wordOut machine active (by unfold WordSlot; decide) (n := "Attestation".toUTF8.size) length
  · intro r14 ptr word lo hi
    change ptr + 11 ≤ _ at hi
    have load : memLoad t.external 0x447b10 64 = BitVec.ofNat 64 ptr := snap.wordLoad machine active (by unfold WordSlot; decide) word
    obtain ⟨first, last⟩ := cmp (snap.r14.trans r14)
    rw [load] at first last
    have lastAddr : BitVec.ofNat 64 ptr + 3 = BitVec.ofNat 64 (ptr + 3) := (BitVec.ofNat_add ..).symm
    rw [lastAddr] at last
    apply keyBytes word
    intro i
    have fit : i.val < 11 := i.isLt
    by_cases small : i.val < 8
    · have table : ∀ j : Fin "Attestation".toUTF8.size, j.val < 8 →
          storedByte (0x7461747365747441 : BitVec 64) j.val = "Attestation".toUTF8.data[j.val] := by decide +kernel
      exact (snap.readByte machine active first lo (by omega) i.val small).trans (congrArg some (table i small))
    · have table : ∀ j : Fin "Attestation".toUTF8.size, 8 ≤ j.val →
          storedByte (0x6e6f697461747365 : BitVec 64) (j.val - 3) = "Attestation".toUTF8.data[j.val] := by decide +kernel
      have b := snap.readByte machine active last (by omega) (by omega) (i.val - 3) (by omega)
      rw [show ptr + 3 + (i.val - 3) = ptr + i.val by omega] at b
      exact b.trans (congrArg some (table i (by omega)))

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AttestationKey
