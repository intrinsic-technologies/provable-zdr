import ProvableZdr.Gate.Proof.Sub.KfProvenance.CloseInput
import ProvableZdr.Gate.Proof.Sub.KfProvenance.RetainedWriter

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Cleanup Cleanup.C1

/-- Exclusion of the final model-file completion at a cleanup close. -/
def NoModelCompletion : Prop :=
  ∀ {h s w u es c answers f kw keys j},
    Invariant installed h s w → MachineInv s → MachineInv u →
    gateSite h s (.reply answers) = .cleanup →
    Engine.step P s (.reply answers) = .next u es →
    IssuedCall h ⟨s,.reply answers,u,es⟩ c → c.nr = 3 →
    (Edge.mk s (.reply answers) u es).callFile c = some f → f.target = .file 7 →
    (monAt installed h).active.bind ((monAt installed h).attempts[·]?) = none →
    (monAt installed h).session.phase = .writing kw keys j →
    j + 1 = chunkCount → (monAt installed h).fileBytes = chunkSize j → False

/-- The socket and both pipe-writer alternatives are impossible at a cleanup close. -/
theorem reply_frame_of_model (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (model : NoModelCompletion) : closeInput_reply_frame := by
  apply reply_frame_of_exclusions @sources
  intro h s w u es c answers inv mi mu site step issued nr other
  cases other with
  | socket file target _ _ => exact cleanup_close_not_socket @sources inv site issued.observed issued.parent nr file target
  | model file target inactive phase last full => exact model inv mi mu site step issued nr file target inactive phase last full
  | restored active row time first closed seen file target writable _ _ _ _ _ _ =>
    have absent := closed_input_has_no_writer @sources inv active row first closed
    simp only [Edge.callFile,descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at file
    obtain ⟨_,_,_,_,ent,_,opened⟩ := file
    have present := ExecPipes.writer_of_openFile (state := s) (id := ent.openFileId) opened target writable
    exact Bool.noConfusion (absent.symm.trans present)
  | shared active row time first _ _ _ _ _ _ shared =>
    exact shared (sole_writer_before_clock @sources inv active row time first)

end ProvableZdr.Gate.Proof.Sub.KfProvenance
