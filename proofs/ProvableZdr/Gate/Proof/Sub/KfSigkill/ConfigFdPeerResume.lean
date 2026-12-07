import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeer
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk

private theorem after_release {k m u : KernelData} (body : ConnectedSurvivors k m)
    (release : Files.SocketSurvivors m u) : ConnectedSurvivors k u := by
  intro id peer old present
  obtain ⟨sock, atU⟩ := Option.isSome_iff_exists.mp present
  have atM := release id sock atU
  obtain ⟨s, q, found, proto⟩ := body id peer old (Option.isSome_of_eq_some atM)
  cases Option.some.inj (found.symm.trans atM)
  exact ⟨_, q, atU, proto⟩

/-- Only the selected wait body can edit a connected peer. The recorded return, restoring
the selection and releasing the saved wait's references preserve all surviving socket rows. -/
def WaitPeerRows : Prop :=
  ∀ {tid t entry w op c l out}, GateWait w → Resume.ChosenBody tid t entry w op →
    Files.DeliveryReady c.kernel → OnlyVsockSockets c.kernel →
    op.run c = .ok (out,l) → ConnectedSurvivors c.kernel l.kernel

private theorem retry_connected {k u tid task entry wait} (bodyRows : WaitPeerRows)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (only : OnlyVsockSockets k)
    (found : k.task? tid = some task) (gate : GateWait wait) (trace : Resume.RetryTrace k u tid task entry wait) :
    ConnectedSurvivors k u := by
  obtain @⟨op,c,mid,out,committed,events,pick,start,ran,record,release⟩ := trace
  have ready' : Files.DeliveryReady c.kernel := start ▸
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) found ready
  have same : c.kernel.sockets = k.sockets := by rw [start]; rfl
  have only' : OnlyVsockSockets c.kernel := by simpa only [OnlyVsockSockets,KernelData.socket?,same] using only
  have free' : VM.NoKvm c.kernel := by rw [start]; exact ⟨free.files,free.vms⟩
  have kept := bodyRows gate pick ready' only' ran
  letI : Sub.KfFields.RetryWalk.BodyProperty (fun _ => True) := by constructor <;> intros <;> trivial
  have midOnly := (Sub.KfFields.RetryWalk.chosen (F := fun _ => True) gate pick
    ⟨True.intro, ready', free', only'⟩ ran).2.2.2
  let final := {committed with current := Resume.restoredSelection k committed out}
  have recorded : final.sockets = mid.kernel.sockets := by cases record <;> rfl
  have pre : ConnectedSurvivors k mid.kernel := by
    simpa only [ConnectedSurvivors, ReadParts.PeerAt, KernelData.socket?, same] using kept
  have finalOnly : OnlyVsockSockets final := by
    simpa only [OnlyVsockSockets, KernelData.socket?, recorded] using midOnly
  exact after_release (pre.finish recorded) (Files.release_many_survivors finalOnly release)

/-- All accepted resume paths include stack-growth retries, the selected operation and the
driver sweep. The sole semantic input concerns the operation before its wait is released. -/
theorem connected_resume {s u tid answers es} (mi : MachineInv s) (bodyRows : WaitPeerRows)
    (step : Engine.step P s (.resume tid answers) = .next u es) : ConnectedSurvivors s.external u.external := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  change ConnectedSurvivors s.external r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  let k := s.external
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ g.sockets = k.sockets ∧ VM.NoKvm g)
    (Q := ConnectedSurvivors k) _ _ ⟨.refl _,rfl,mi.pid1.noKvm⟩ body
  · rintro g id a n p kind ⟨quiet, sockets, free⟩
    refine ⟨quiet.trans (Quiet.grow ..), ?_, ?_⟩
    · unfold StackGrowth.grow; split <;> exact sockets
    · unfold StackGrowth.grow; split <;> exact ⟨free.files,free.vms⟩
  · rintro c l value ⟨quiet, sockets, free⟩ ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,act,tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by simp only [KernelData.task?,quiet.tasks]
    have live := (Handled.of_quiet quiet).ready ready
    have net : OnlyVsockSockets c.kernel := by
      simpa only [OnlyVsockSockets,KernelData.socket?,sockets] using mi.sockets
    obtain ⟨t,e,w,row,phase,_,_,trace⟩ := Resume.resumeStep_trace live net
      (fun a saved w hit => facts.waits tid a saved w (lookup ▸ hit)) act
    have rel := retry_connected bodyRows live free net row (facts.waits tid t e w (lookup ▸ row) phase) trace
    have rows : ConnectedSurvivors k mid.kernel := by
      simpa only [ConnectedSurvivors, ReadParts.PeerAt, KernelData.socket?, sockets] using rel
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,later,sweep,fin⟩ := run_bind_ok tail
      cases fin
      exact rows.finish (Files.driver_frame sweep).1
    · cases tail
      exact rows

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
