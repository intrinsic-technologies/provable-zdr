import ProvableZdr.Gate.Proof.Sub.MTruncate.ContentsOpen
import ProvableZdr.Gate.Proof.Sub.MTruncate.ContentsWrite
import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The only retry histories needed to rule out opaque contents are PID 1's
model writers that actually changed the contents row. -/
def RetryRows (h : List Edge) : Prop :=
  ∀ e ∈ h, ∀ answers, e.decision = .resume pid1 answers → ModelWriter e →
    e.before.external.fileSystem.contents.get? 7 ≠ e.after.external.fileSystem.contents.get? 7 →
    ModelContents e.before.external.fileSystem → ModelContents e.after.external.fileSystem

theorem atSource {h s w} (inv : Invariant installed h s w) (retry : RetryRows h) :
    ModelContents s.external.fileSystem := by
  induction inv.reached generalizing w with
  | boot _ loaded =>
    left
    rw [(Files.boot_files loaded).1]
    rfl
  | @snoc pre s d u es _ step previous =>
    let e : Edge := ⟨s,d,u,es⟩
    have member : e ∈ pre ++ [e] := by simp
    obtain ⟨before, earlier⟩ := inv.prefix pre.length e (by simp [e])
    have source : Invariant installed pre s before := by simpa [e] using earlier
    have old := previous source (fun edge mem => retry edge (List.mem_append_left _ mem))
    by_cases same : s.external.fileSystem.contents.get? 7 = u.external.fileSystem.contents.get? 7
    · exact old.of_row same.symm
    have writer : ModelWriter e := (inv.edges e member).files.1.resolve_left (fun keep => same keep.1)
    obtain ⟨c, call, parent, kind⟩ := writer
    rcases Contracts.Attempt.call_cases call with ⟨answers, reply, _⟩ | ⟨answers, resume⟩
    · change d = .reply answers at reply
      subst d
      rcases kind with ⟨nr, _, _⟩ | ⟨nr, f, file, target⟩
      · exact openReply source old step call parent nr
      · exact writeReply source old step call parent nr file target
    · exact retry e member answers (parent ▸ resume) ⟨c,call,parent,kind⟩ same old

end ProvableZdr.Gate.Proof.Sub.MTruncate.ModelContents
