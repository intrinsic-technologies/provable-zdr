import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherSource
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.CallerStdin
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.CallerWeights
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Reply

/-- Descriptor evidence at the selected CALL, using its actual low 32-bit argument. -/
def CallerDescriptorAt (site : OtherWriteSite) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = site.pc → ∃ f,
      descriptorFile? s pid1 ((s.regValue .rdi).setWidth 32).toNat = some f ∧
      f.target ≠ .file 6 ∧ f.target ≠ .driver (.nsm 2)

private theorem heartbeatCaller : CallerDescriptorAt .heartbeat := by
  intro h s w inv src sel pc
  obtain ⟨arg, _, id, f, found, sock, _⟩ := Boot.heartbeatWriteSource inv src sel pc
  refine ⟨f, arg ▸ found, ?_⟩
  change (match f.target with | .socket n => some n | _ => none) = some id at sock
  constructor <;> intro bad <;> rw [bad] at sock <;> contradiction

/-- The two write loops, the connected heartbeat socket, and the unreachable child arm. -/
theorem callerDescriptor : ChildSetup.ReplyOther.CallerDescriptor := by
  intro h s w site inv src sel pc
  cases site with
  | heartbeat => exact heartbeatCaller inv src sel pc
  | weights =>
    obtain ⟨f, found, model⟩ := weightsCallerFile inv src sel pc
    exact ⟨f, found, by simp [model]⟩
  | childStdin =>
    obtain ⟨f, id, found, pipe⟩ := stdinCallerPipe inv src sel pc
    exact ⟨f, found, by simp [pipe]⟩
  | childStatus => exact (Pid1Entries.ModelFile.not_child_status inv src sel pc).elim

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
