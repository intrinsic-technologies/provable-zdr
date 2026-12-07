import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DriverPacket
import ProvableZdr.Gate.Contracts.Receive.AttestSubmittedDriver
import ProvableZdr.Gate.Proof.ReplyResult
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire CallSetup

/-- A zero result at the machine boundary selects the successful driver packet.
The dispatcher consumes the full answer list, resumes the pending task and emits no events. -/
theorem accepted_zero {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (p : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some p) (number : Engine.syscallNumber p.entry.context = 16)
    (command : (Engine.syscallArguments p.entry.context).arg2.setWidth 32 = 0xc0200a00)
    (address : (Engine.syscallArguments p.entry.context).arg3 = 0x447a50)
    (step : Engine.step P s (.reply answers) = .next u es)
    (returned : (Contracts.Attempt.callValue u pid1).map BitVec.toInt = some 0)
    {sp : AddressSpace} (vm : s.external.space? ⟨0⟩ = some sp) (request : List UInt8)
    (header : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (read : ∀ rest, (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some request,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) :
    ∃ response b, response.length ≤ 12288 ∧ answers = ioctlSuccessAnswers response ∧
      ResponseCopies sp s.external.backing b response ∧ es = [] ∧
      let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request, backing := b}
      ∃ q : KernelData.PendingSyscall k pid1, u = Engine.resumeSyscall {s with external := k} q
        (Engine.returnFromSyscall q.entry 0) := by
  let args := Engine.syscallArguments p.entry.context
  let inner := Ioctl.execute (Ioctl.Arguments.decode args)
  let packet : Context := ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩
  obtain ⟨table,tab,fd,named,device,opened⟩ := attest_nsm_descriptor_projection mi.fds _ p number rfl
  have evaluated := attestation_dispatch_body (answers := answers) (cpu := Engine.cpuInfo P) fd tab named device opened command
  change inner.run packet = (Prod.map Outcome.returns id <$> (Nsm.ioctl Nsm.NSM_IOCTL_RAW args.arg3).run packet) at evaluated
  have a : args.arg3 = 0x447a50 := address
  rw [a] at evaluated
  have seen := attest_driver_answers inv p.selected request answers header read
  have success := driver_zero inv p.selected vm request answers header read
  generalize run : (Nsm.ioctl Nsm.NSM_IOCTL_RAW 0x447a50).run packet = out at evaluated seen success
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
    obtain ⟨k,rest,eq,tasks,noKvm,active⟩ : ∃ k rest, last = ⟨k,rest,[],some [],Engine.cpuInfo P⟩ ∧
        k.tasks = s.external.tasks ∧ VM.NoKvm k ∧ k.currentTask?.isSome = true := by
      rcases valid with ⟨rest,rfl⟩ | ⟨b,rest,rfl⟩
      · exact ⟨_,rest,rfl,rfl,inv.endpoint.noKvm,present⟩
      · exact ⟨_,rest,rfl,rfl,⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩,present⟩
    subst last
    obtain ⟨rfl,ran⟩ := finish v k rest evaluated noKvm active
    have quiet : ∀ t, k.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false := by
      intro t row
      have found : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using row
      exact ⟨inv.endpoint.pid1Quiet.not_pending found,(mi.pid1.settled _ found).notify⟩
    obtain ⟨q,resumed,events⟩ := returning_reply_state pending allow (number ▸ ran) rfl quiet step
    have value : v = 0 := by
      apply BitVec.eq_of_toInt_eq
      rw [resumed,Contracts.Attempt.callValue_resumed] at returned
      exact Option.some.inj returned
    cases value
    cases success with
    | accepted _ _ cert =>
      obtain ⟨response,b,size,packet,equal,copies⟩ := cert rfl
      change k = _ at equal
      subst k
      exact ⟨response,b,size,by simpa using packet,copies,events,q,resumed⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
