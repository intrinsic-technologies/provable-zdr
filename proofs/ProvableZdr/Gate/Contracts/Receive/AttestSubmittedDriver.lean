import ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
import ProvableZdr.Gate.Contracts.Receive.AttestIoctlSpans

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire CallSetup

/-- An accepted raw ioctl that grew the NSM log must have run the measured
driver to submission. This includes every environment and copy-fault answer. -/
theorem attest_logged_driver {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (p : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some p) (number : Engine.syscallNumber p.entry.context = 16)
    (command : (Engine.syscallArguments p.entry.context).arg2.setWidth 32 = 0xc0200a00)
    (address : (Engine.syscallArguments p.entry.context).arg3 = 0x447a50)
    (step : Engine.step P s (.reply answers) = .next u es)
    (grows : s.external.drivers.nsmRequests.size < u.external.drivers.nsmRequests.size) : AttestSubmittedDriver s answers := by
  intro request header read
  let args := Engine.syscallArguments p.entry.context
  let inner := Ioctl.execute (Ioctl.Arguments.decode args)
  let packet : Context := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩
  obtain ⟨table,tab,fd,named,device,opened⟩ := attest_nsm_descriptor_projection mi.fds _ p number rfl
  have evaluated := attestation_dispatch_body (answers := answers) (cpu := Engine.cpuInfo P) fd tab named device opened command
  change inner.run packet = (Prod.map Outcome.returns id <$> (Nsm.ioctl Nsm.NSM_IOCTL_RAW args.arg3).run packet) at evaluated
  have a : args.arg3 = 0x447a50 := address
  rw [a] at evaluated
  have seen := attest_driver_answers inv p.selected request answers header read
  generalize run : (Nsm.ioctl Nsm.NSM_IOCTL_RAW 0x447a50).run packet = out at evaluated seen ⊢
  have allow := inv.endpoint.pid1Process.seccomp p
  have rejected (why : Stop) (bad : Syscalls.execute s.external 16 args answers (Engine.cpuInfo P) = .error why) : False := by
    have st := step
    simp only [Engine.step,p.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      pending,Engine.replySyscall,allow,number] at st
    change (match Syscalls.execute s.external 16 args answers (Engine.cpuInfo P) with
      | .error err => Step.Result.ofStop (.syscall 16) err
      | .ok r => Engine.completeSyscall P s pid1 r) = .next u es at st
    rw [bad] at st
    cases why <;> contradiction
  have present : s.external.currentTask?.isSome = true := by
    simpa only [KernelData.currentTask?,p.selected,Option.bind_some] using p.present
  have finish (value : BitVec 64) (k : KernelData) (leftover : List Answer)
      (finished : inner.run packet = .ok (.returns value,⟨k,leftover,[],some [],Engine.cpuInfo P⟩))
      (noKvm : VM.NoKvm k) (task : k.currentTask?.isSome = true) :
      leftover = [] ∧ Syscalls.execute s.external 16 args answers (Engine.cpuInfo P) =
        .ok {outcome := .returns value,kernel := k} := by
    have body := VM.growingStacks_run_ok inner ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ _ _ finished
    have end_ := VM.runOutcome_release_rest s.external k answers leftover _ value body noKvm.allKvmReferenced task
    change Syscalls.execute s.external 16 args answers (Engine.cpuInfo P) = _ at end_
    split at end_ <;> first | exact ⟨‹_›,end_⟩ | exact (rejected _ end_).elim
  cases seen with
  | refused e stable =>
    exact (rejected (.input e) (VM.runOutcome_release_error _ _ _ _
      (VM.growingStacks_run_refused inner ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ e stable evaluated))).elim
  | accepted v last valid =>
    rcases valid with ⟨rest,rfl⟩ | ⟨b,rest,rfl⟩
    · obtain ⟨_,ran⟩ := finish v s.external rest evaluated inv.endpoint.noKvm present
      have same := (ioctl_reply_refresh pending allow (number ▸ ran) rfl (fun _ found => inv.endpoint.pid1Quiet.not_pending found) step).1
      rw [same] at grows
      exact (Nat.lt_irrefl _ grows).elim
    · let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request, backing := b}
      have kvm : VM.NoKvm k := ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
      obtain ⟨rfl,_⟩ := finish v k rest evaluated kvm present
      exact ⟨v,b,rfl⟩

/-- Once the measured header history is known, the pending task itself
excludes a resume at this edge and supplies the NSM descriptor arguments. -/
theorem attest_history_submitted_driver {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (nr : c.nr = 16) (trace : AttestIoctlHistory h s) :
    ∃ answers, d = .reply answers ∧ AttestSubmittedDriver s answers := by
  obtain ⟨p,pending,num,cmd,addr,_⟩ := trace.pending
  have call := edge.call
  cases d with
  | reply answers =>
    exact ⟨answers,rfl,attest_logged_driver edge.inv edge.machine p pending num cmd addr edge.step
      (attest_ioctl_emission_grows_log edge nr)⟩
  | resume tid answers =>
    have step := edge.step
    obtain ⟨task,phase,_⟩ := Contracts.Attempt.ref_task p
    rw [VM.engine_resume_pending tid answers p.selected task phase] at step
    contradiction
  | _ => cases call

end ProvableZdr.Gate.Proof.Receive
