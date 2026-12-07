import ProvableZdr.Gate.Proof.Sub.SealSite.Plaintext
import ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOuterCalls
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Phase
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigWord
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept Pid1Entries.Phase

/-- A waiting reply uses the current cursor index. The exceptional index case is
reserved for a frame whose send has already begun. -/
theorem replyIndex_of_cursor
    (indices : ∀ {h s w}, Invariant installed h s w → Pid1Entries.Reply.ReplyIndex installed h w) :
    ReplyIndex := by
  intro h s w keys i r f inv _ _ waiting
  rcases (indices inv).next i (by rw [waiting]; rfl) with eq | ⟨_, _, send, _⟩
  · exact eq.symm
  · rw [waiting] at send
    contradiction

theorem noChildPhase_of_spill (spill : SlotCalls.OutputSpill) : NoChildPhase :=
  Sub.Pid1OpenSites.NoChild.noChildPhase (Sub.ExecIsolation.ConfigWord.replyOffsetApart_of spill)

set_option maxRecDepth 100000 in
theorem memset1_holds : RowHolds Memset1 := fun inv =>
  Row.holds_regs Memset1 (by decide +kernel) (by simp [Memset1]) rfl (by simp [Memset1]) inv

set_option maxRecDepth 100000 in
theorem cleanup_kill_holds : RowHolds K := fun inv =>
  Row.holds_regs K (by decide +kernel) (by simp [K]) rfl (by simp [K]) inv

theorem header_holds : RowHolds Hdr := fun inv =>
  Row.holds_regs Hdr Hdr_closed (by simp [Hdr]) rfl (by simp [Hdr]) inv

set_option maxRecDepth 100000 in
theorem cleanup_entry_holds : RowHolds F1 := by
  have quiet : F1.live.all (fun p => noSys p && noCrypto p) = true := by decide +kernel
  intro h s w inv
  apply Row.holds F1 (by decide +kernel) (by simp [F1]) _ (by simp [F1]) inv
  intro p mem
  have both := List.all_eq_true.mp quiet p mem
  simp only [Bool.and_eq_true] at both
  exact calls_quiet both.1 both.2

/-- The collected-child join completes the plaintext proof. The prepare, cleanup and seal
rows are discharged at every reached source. -/
theorem replyPlaintext_of_childJoin (spill : SlotCalls.OutputSpill)
    (indices : ∀ {h s w}, Invariant installed h s w → Pid1Entries.Reply.ReplyIndex installed h w)
    (join : ChildJoin) : ReplyPlaintext :=
  replySealPlaintext reached_machineInv Coverage.gateTransferCoverage_local (fun inv => inv.sourceFacts)
    memset1_holds prepare_holds cleanup_entry_holds header_holds cleanup_kill_holds tail_holds
    (noChildPhase_of_spill spill) (replyIndex_of_cursor indices) join

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
