import ProvableZdr.Gate.Proof.Files.WeightsResultHistory

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Reduce reached checkpoint storage to the prior regular-file writers.
The open branch includes late errors. The remaining resume condition concerns
only a blocked PID-1 call that changed the checkpoint's contents lookup. -/
theorem weights_storage_of_writers {h s w} (inv : Invariant installed h s w)
    (writes : ∀ {before after answers events c}, Edge.mk before (.reply answers) after events ∈ h →
      (Edge.mk before (.reply answers) after events).call = some c → c.tid = pid1 → c.nr = 1 →
      Receive.WeightsFileDescriptor ⟨before,.reply answers,after,events⟩ c →
      before.external.fileSystem.contents.get? 7 ≠ after.external.fileSystem.contents.get? 7 →
      WeightsReplyBound ⟨before,.reply answers,after,events⟩ c ∧
      ∀ r, Syscalls.execute before.external 1 c.args answers (Engine.cpuInfo P) = .ok r →
        ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (resumes : ∀ {before after tid answers events}, Edge.mk before (.resume tid answers) after events ∈ h →
      ModelWriter ⟨before,.resume tid answers,after,events⟩ →
      before.external.fileSystem.contents.get? 7 = after.external.fileSystem.contents.get? 7) :
    WeightsStorage 222 s.external := by
  apply weights_storage_history_steps inv
  rintro ⟨before,d,after,events⟩ member _ past prior accepted writer changed old
  obtain ⟨c,observed,pid,which⟩ := writer
  cases d <;> try contradiction
  case reply answers =>
    rcases which with ⟨nr,_⟩ | ⟨nr,description⟩
    · exact weights_open_reply prior old accepted observed pid nr
    · obtain ⟨fits,quiet⟩ := writes member observed pid nr description changed
      exact weights_write_reply_contents prior accepted observed pid nr description old fits quiet
  case resume tid answers =>
    exact (changed (resumes member ⟨c,observed,pid,which⟩)).elim

end ProvableZdr.Gate.Proof.Files
