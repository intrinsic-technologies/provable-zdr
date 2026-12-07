import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketWaitRelease
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketWaitBody

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts.Wire

private def RetainedPresent (ch : SessionFd) (k : KernelData) : Prop :=
  DescriptorRetains k ch.ofd → (k.socket? ch.socket).isSome = true

private theorem traced {k u tid task entry w peer ch}
    (owner : SessionOwner ch k) (prior : ReadParts.PeerAt k ch.socket peer)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (net : OnlyVsockSockets k)
    (row : k.task? tid = some task) (gate : GateWait w) (trace : Resume.RetryTrace k u tid task entry w) :
    RetainedPresent ch u := by
  obtain @⟨op,c,mid,out,committed,events,pick,start,ran,record,release⟩ := trace
  have ready' : Files.DeliveryReady c.kernel := start ▸
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
  have same : c.kernel.sockets = k.sockets := by rw [start]; rfl
  have net' : OnlyVsockSockets c.kernel := by simpa only [OnlyVsockSockets,KernelData.socket?,same] using net
  have free' : VM.NoKvm c.kernel := by rw [start]; exact ⟨free.files,free.vms⟩
  have peer' : ReadParts.PeerAt c.kernel ch.socket peer := by simpa only [ReadParts.PeerAt,KernelData.socket?,same] using prior
  have owner' : SessionOwner ch c.kernel := by rw [start]; exact owner
  have during := waitBody gate pick ready' net' peer' ran
  have owned := owner'.backwards (waitHandled gate pick ready' ran).replied.files
  letI : Sub.KfFields.RetryWalk.BodyProperty (fun _ => True) := by constructor <;> intros <;> trivial
  have midNet := (Sub.KfFields.RetryWalk.chosen (F := fun _ => True) gate pick
    ⟨True.intro,ready',free',net'⟩ ran).2.2.2
  let final := {committed with current := Resume.restoredSelection k committed out}
  have sockets : final.sockets = mid.kernel.sockets := by cases record <;> rfl
  have files : final.openFiles = mid.kernel.openFiles := by cases record <;> rfl
  have owns : SessionOwner ch final := by simpa only [SessionOwner,files] using owned
  have only : OnlyVsockSockets final := by simpa only [OnlyVsockSockets,KernelData.socket?,sockets] using midNet
  obtain ⟨_,_,found,_⟩ := during
  exact fun hold => waitRelease (k := final) owns hold (by simpa only [KernelData.socket?,sockets] using Option.isSome_of_eq_some found)
    only release

theorem retry {h s u tid answers es} {ch : SessionFd} (src : SourceFacts h s)
    (step : Engine.step P s (.resume tid answers) = .next u es) (live : ch.live installed s) :
    (u.external.socket? ch.socket).isSome = true := by
  obtain ⟨owner,slot⟩ := live_owner src live
  obtain ⟨peer,prior⟩ := live_peer live
  have mi := src.machine
  have hold := slot.of_tables (KernelFrame.resume mi step).passive.tables
  suffices finish : RetainedPresent ch u.external from finish hold
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  change RetainedPresent ch r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  let k := s.external
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ g.sockets = k.sockets ∧ VM.NoKvm g)
    (Q := RetainedPresent ch) _ _ ⟨.refl _,rfl,mi.pid1.noKvm⟩ body
  · rintro g id a n p kind ⟨quiet,sockets,free⟩
    refine ⟨quiet.trans (Quiet.grow ..),?_,?_⟩
    · unfold StackGrowth.grow; split <;> exact sockets
    · unfold StackGrowth.grow; split <;> exact ⟨free.files,free.vms⟩
  · rintro c l value ⟨quiet,sockets,free⟩ ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,act,tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by simp only [KernelData.task?,quiet.tasks]
    have ready' := (Handled.of_quiet quiet).ready ready
    have net : OnlyVsockSockets c.kernel := by simpa only [OnlyVsockSockets,KernelData.socket?,sockets] using mi.sockets
    obtain ⟨t,e,w,row,phase,_,_,trace⟩ := Resume.resumeStep_trace ready' net
      (fun a saved w hit => facts.waits tid a saved w (lookup ▸ hit)) act
    have old : ReadParts.PeerAt c.kernel ch.socket peer := by simpa only [ReadParts.PeerAt,KernelData.socket?,sockets,k] using prior
    have keeps := traced (owner.backwards quiet.files) old ready' free net row (facts.waits tid t e w (lookup ▸ row) phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,later,sweep,fin⟩ := run_bind_ok tail
      cases fin
      intro kept
      have before := kept.of_tables (Resume.Quiets.driver _ sweep).tables.symm
      simpa only [KernelData.socket?,(Files.driver_frame sweep).1] using keeps before
    · cases tail; exact keeps

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
