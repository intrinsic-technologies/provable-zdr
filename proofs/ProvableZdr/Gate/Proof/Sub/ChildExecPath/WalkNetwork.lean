import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- A network decision updates socket state and preserves the selected processor,
the child's stored context, and all bytes named by the pathname and return rows. -/
theorem network {s u : KernelState} {tid id event es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s (.network id event) = .next u es) : PathState u tid := by
  have peer := PeerView.network step tid
  have cpu := congrArg (fun x : EngineProjection.EngineSocketView => {x.machine with external := u.external})
    (EngineProjection.network_view step)
  change u = {s with external := u.external} at cpu
  refine ⟨old.storage.network mi other step,⟨?_,?_⟩,
    old.stack.transport (fun _ h => peer.saved ▸ h) (fun _ _ j => peer.byte _),old.regs.saved peer.saved,fun r h => old.limits r (peer.saved ▸ h),?_⟩
  · intro t found
    obtain ⟨ready,setup⟩ := old.cpu.cpu t (peer.task ▸ found)
    exact cpu ▸ ⟨ready.external _,setup.external _⟩
  · intro t found
    have before := old.cpu.thread t (peer.task ▸ found)
    cases ph : t.phase <;> rw [ph] at before <;> try exact before
    intro cur
    have sel := (network_child_tables step).2.2.2.1.symm.trans cur
    exact cpu ▸ EngineProjection.ready_replaceKernel s u.external _ _ (before sel)
  · intro r h
    have was := old.args _ (peer.saved ▸ h)
    exact ⟨was.slots.of_reads peer.byte,was.argv,was.env⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
