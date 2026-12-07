import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.ForkCredentials
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Sub.KfFields.Pid1Credentials

/-- A child credential observation can change only on a reply. An arbitrary
scheduler choice, network delivery or wait retry keeps this particular TID's row. -/
theorem credentialFrame_of_reply {q : Tid} {h s w e} (inv : Invariant installed h s w)
    (member : e ∈ h)
    (reply : ∀ a, e.decision = .reply a → KeptAt q e.before.external e.after.external) :
    KeptAt q e.before.external e.after.external := by
  obtain ⟨idx,atIdx⟩ := List.getElem?_of_mem member
  obtain ⟨_,prior⟩ := inv.prefix idx e atIdx
  have mi := prior.sourceFacts.machine
  have edge := reached_edge_step inv.reached member
  obtain ⟨k,d,u,es⟩ := e
  cases d with
  | run i => exact runAt q (KernelFrame.run mi edge).edits
  | resume tid answers => exact resumeAt q mi edge
  | schedule tid => exact scheduleAt q mi edge
  | network id ev => exact networkAt q mi edge
  | trigger id answers =>
    change Engine.step P k (.trigger id answers) = .next u es at edge
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at edge
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    change Engine.step P k (.reapExternal pid) = .next u es at edge
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at edge
    contradiction
  | reply a => exact reply a rfl

end ProvableZdr.Gate.Proof.Sub.ChildExec
