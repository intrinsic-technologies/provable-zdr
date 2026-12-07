import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Machine.ChildReadProjection
import ProvableZdr.Gate.Proof.Machine.CallPolicyGateWrites
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ResumeSend
import ProvableZdr.Gate.Contracts.Launch.MarkerImage
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Contracts.Launch.ForkDispatchOrigin
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A PID-1 call observed on an outgoing edge has the measured syscall row saved in its context. -/
theorem MachineInv.callSites {h s w} (_inv : Invariant installed h s w) (mi : MachineInv s) :
    Coverage.Pid1CallSites s := by
  intro h' reached d u es c call tid
  exact Coverage.pid1CallSite_of_ctx reached mi.pid1Ctx call tid

namespace CallPolicy

/-- Engine prefix evidence for the descriptor used by an observed read or its retry.
The accepted reply uses the replay held at this source. -/
theorem engineReadSite_of_replay {h s w d u es c} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (child : c.tid ≠ pid1) (image : childExecutable s c.tid = some 4)
    (nr : c.nr = 0 ∨ c.nr = 19) : ReadSite ⟨s,d,u,es⟩ c := by
  obtain ⟨f, found, held⟩ := filesAtRead_of_replay inv replay mi step seen child image nr
  cases d <;> try trivial
  case reply answers => exact Option.isSome_of_eq_some found
  case resume tid answers =>
    have src := source inv mi (mi.callSites inv) seen
    have args : Llama2c.argsOk c.nr c.args = true := by
      cases src <;> first | assumption | contradiction
    exact ⟨f, found, engineReadTarget args nr held⟩

/-- Scalar writes through descriptor zero at a gate reply exclude the marker file. -/
def ReplyWriteAt (s : KernelState) : Prop :=
  ∀ {answers u es c f}, (Edge.mk s (.reply answers) u es).call = some c →
    c.nr = 1 → childExecutable s c.tid ≠ some 4 → (c.args.arg1.setWidth 32).toNat = 0 →
    (Edge.mk s (.reply answers) u es).callFile c = some f → f.target ≠ .file 6

/-- The measured write sites exclude marker writes and classify retained VSOCK descriptions. -/
theorem writeSite_of_sources {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (writes : ReplyWriteAt s)
    (valid : ∀ tid answers, d = .resume tid answers → s.external.socketWaitsValid = true)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (nr : c.nr = 1 ∨ c.nr = 20) : WriteSite ⟨s,d,u,es⟩ c := by
  have src := source inv mi (mi.callSites inv) seen
  cases d <;> try contradiction
  case reply answers =>
    apply replyMarker inv mi src seen nr
    exact fun gate scalar _ zero _ opened => writes seen scalar gate zero opened
  case resume tid answers =>
    apply resumeSite mi step src seen nr
    intro _ _ _ task entry it found _ blocked f opened
    exact Sub.KfProvenance.sendTarget_of_valid (valid tid answers rfl) found blocked opened

end CallPolicy

theorem permitted_of_sources {h s w d u es} (inv : Invariant installed h s w)
    (replay : Extra.EngineReplay h s)
    (mi : MachineInv s) (callSites : Coverage.Pid1CallSites s)
    (writes : CallPolicy.ReplyWriteAt s)
    (valid : ∀ tid answers, d = .resume tid answers → s.external.socketWaitsValid = true)
    (step : Engine.step P s d = .next u es) :
    ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c := by
  intro c seen
  exact CallPolicy.permitted_of_sites inv mi callSites seen (CallPolicy.engineReadSite_of_replay inv replay mi step seen)
    (CallPolicy.writeSite_of_sources inv mi writes valid step seen)


namespace MachineInv


end MachineInv



end ProvableZdr.Gate.Proof
