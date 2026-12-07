import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentKeyPath
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerWords
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Pure

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentKey
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Sub.Kept Caller

private def row := Caller.retRow 0x403005 [0x4060bd] 0x40300a

private theorem closed : row.closed = true := by
  apply Row.closed_of_live (by decide +kernel) (by decide +kernel)
  decide +kernel

theorem segment : Seg4 := by
  intro h s w inv sel pc chain
  apply Caller.after_return (@reached) (fun iv active first sitePrefix =>
    Caller.entry (site := 0x403005) (rets := [0x4060bd]) closed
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
  · exact snap.wordOut machine active (by unfold WordSlot; decide) (n := "document".toUTF8.size) length
  · intro r14 ptr word lo hi
    change ptr + 8 ≤ _ at hi
    have load : memLoad t.external 0x447b10 64 = BitVec.ofNat 64 ptr := snap.wordLoad machine active (by unfold WordSlot; decide) word
    rw [load] at cmp
    apply keyBytes word
    intro i
    have table : ∀ j : Fin "document".toUTF8.size,
        storedByte (0x746e656d75636f64 : BitVec 64) j.val = "document".toUTF8.data[j.val] := by decide +kernel
    exact (snap.readByte machine active cmp lo hi i.val i.isLt).trans (congrArg some (table i))

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentKey
