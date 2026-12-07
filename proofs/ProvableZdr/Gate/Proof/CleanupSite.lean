import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.MachineProcsSteps
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Cleanup.EmittingTurn
import ProvableZdr.Gate.Contracts.Cleanup.OpenObservation
import ProvableZdr.Gate.Contracts.Cleanup.ObserverFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The successor machine invariant supplies the PID-1 process, signal and
KVM projections used by every cleanup effect. -/
theorem EmissionFrame.of_machine {h w e} (target : MachineInv e.after) (edge : EdgeFacts installed e)
    (cuts : MachineCuts installed (h ++ [e]) e.after w)
    (refined : Refinement installed (h ++ [e]) e.after w) : EmissionFrame h w e :=
  ⟨edge,cuts,refined,target.pid1.pid1Process,target.pid1.pid1Quiet,target.pid1.noKvm⟩

theorem emitting_post {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (frame : EmissionFrame h w ⟨s,d,u,es⟩)
    (cut : EmissionCut h ⟨s,d,u,es⟩) : GatePost .cleanup h s w d := by
  have opens : OpenObservationAt h s w u es := by
    intro answers c accepted seen pid nr ptr flags mode present
    have req := truncate_arguments ptr flags mode
    exact ⟨truncate_reply_trace inv accepted seen pid nr req,
      truncate_reply_observation inv accepted seen pid nr ptr flags req (fun _ _ _ => present)⟩
  have post := emitting_effect inv step frame opens mi.file7.metadataContents cut
  unfold GatePost
  rw [step]
  exact ⟨w,post.1,Or.inl post.2.1,fun claimed => (claimed post.2.2).elim⟩

/-- All event-free parent instructions and completed cleanup calls that leave
the monitor alone go through skeleton C, including a retry sleep's EFAULT. -/
theorem not_emitting_of_parent_frame {h s d u es} (step : Engine.step P s d = .next u es)
    (parent : (Edge.mk s d u es).actor = some pid1) (empty : es = [])
    (nsm : installed.nsm.observe ⟨s,d,u,es⟩ = ([],[]))
    (allowed : (Edge.mk s d u es).call = none ∨ ∃ c, (Edge.mk s d u es).call = some c ∧
      c.nr ∈ [2,3,34,61,62,230])
    (mon : monAt installed (h ++ [⟨s,d,u,es⟩]) =
      {monAt installed h with pos := (monAt installed h).pos + 1}) : ¬ Emitting h s d := by
  rw [Emitting,step]
  intro bad
  obtain ⟨rx,sock⟩ := parent_observation_frame (h := h) parent empty nsm allowed
  exact bad ⟨by simp [empty],nsm,rx,sock,mon⟩

end ProvableZdr.Gate.Proof.Cleanup
